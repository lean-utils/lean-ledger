import Ledger.Verdict
import Ledger.Extension

/-!
# The guarantee ledger's check, its shell

What a consumer's `lake test`, its integration and the program `ledger` do
over git and Lake, for the pure verdict (`Ledger/Verdict.lean`) to judge: it
builds every module the ledger looks at (`modulesOf`), has the printer
(`Printer.lean`) print their statements, the definitions the roots reach,
their axioms, docstrings and the predicates and instances their statements
name, in one run, and reads the record modules in the work tree. With
`update` it records today's statements and definitions instead, each record
module written beside itself and renamed into place.

The printer is the text of `Printer.lean` held in this library
(`printerSource`), written to a temporary file and run by the checkout's
`lake env lean --run`: the printer is always the checker's own, whatever the
checkout's copy of this package or its `lake-manifest.json` says.

Git and Lake run as child processes with no input, from the checkout's top,
through a `Runner`: `run`, Lean's process start, unless the caller passes its
own (rr2's integration passes one that records each command as its child and
hands it its queue lock).

## Trust boundary

The check runs the checkout's Lake configuration, toolchain and Lean code:
it builds the candidate's modules with its `lakefile.lean`,
`lake-manifest.json` and `lean-toolchain`, and the printer imports them with
initializers enabled. Code in the candidate (`#eval`, macros, `initialize`,
the lakefile itself) can make the build pass and the printer print what the
records expect. The check guards against a mistaken change and ordinary
dependency substitution (an owned module read from elsewhere than the
checkout's build fails the printing), not against a candidate that means to
deceive it.
-/

namespace Ledger

/-- The printer's source, `Printer.lean`, as this build holds it. -/
def printerSource : String := include_str "../Printer.lean"

/-- A child's exit status and output. -/
structure Ran where
  code : UInt32
  out : String
  err : String

def run (cmd : String) (args : Array String) (cwd : System.FilePath) : IO Ran := do
  let o ← IO.Process.output { cmd, args, cwd, stdin := .null }
  return ⟨o.exitCode, o.stdout, o.stderr⟩

/-- How the check runs a command: `cmd` with `args` in `cwd`, no input, to
its end. -/
abbrev Runner := String → Array String → System.FilePath → IO Ran

/-- The module a `.lean` file of the checkout is, its path's components
joined by dots. -/
def moduleOfPath (f : String) : String := (String.ofList (f.toList.take (f.length - 5))).replace "/" "."

/-- The modules the ledger looks at, sorted: of every `.lean` file under the
source directories that git counts in the checkout at `root` (tracked, or
untracked but not ignored), except the ledger's three data files, whatever
characters its name holds. Fails
closed: on an unusable configuration (`Config.problems`), on any other
`.lean` file in the ledger's directory, on a module of no owned prefix and
on no module at all. -/
def modulesOf (c : Config) (root : System.FilePath) (runner : Runner := run) : IO (Except String (List String)) := do
  unless c.problems.isEmpty do return .error s!"the ledger's configuration: {"; ".intercalate c.problems}"
  -- NUL-separated, so that no name is quoted; the ledger's directory too,
  -- also where it lies outside every source directory.
  let r ← runner "git" (#["ls-files", "-z", "-co", "--exclude-standard", "--"] ++ c.sources.toArray ++ #[c.ledgerDir]) root
  if r.code != 0 then return .error s!"git ls-files: status {r.code}: {r.err.trimAscii}"
  let files := (r.out.splitOn "\x00").filter (·.endsWith ".lean")
  let (ledger, sources) := files.partition (within · c.ledgerDir)
  if let some f := ledger.find? (!c.dataPaths.contains ·) then
    return .error s!"{f} is in the ledger's directory {c.ledgerDir} but is none of its data files {c.dataPaths}"
  let ms := (sortedSet (sources.map moduleOfPath)).toList.eraseDups
  if let some m := ms.find? (fun m => !c.owned.any (underPrefix m ·)) then
    return .error s!"the module {m} has no owned prefix ({c.owned})"
  if ms.isEmpty then return .error s!"no module under {c.sources}"
  return .ok ms

/-- What the printer printed, by mode. -/
abbrev Printed := String → String

/-- The printer's arguments after its mode: the owned and guarded prefixes
and the checkout's build, which every owned module must be read from. -/
def printerArgs (c : Config) (lib : System.FilePath) : Array String :=
  (c.owned.toArray.flatMap (#["--own", ·])) ++ (c.guarded.toArray.flatMap (#["--guard", ·])) ++ #["--lib", lib.toString]

/-- Builds the modules and prints them, or the failed check that says why not. -/
def print (c : Config) (root : System.FilePath) (roots : List String) (mode : String := "--all")
    (runner : Runner := run) : IO (Except Check Printed) := do
  let ms ← match ← modulesOf c root runner with
    | .ok ms => pure ms
    | .error e => return .error { name := "the modules the ledger looks at are found", ok := false, detail := [e] }
  let build ← runner "lake" (#["build"] ++ ms.toArray) root
  if build.code != 0 then
    return .error { name := "the modules the ledger looks at build", ok := false, detail := linesOf (build.out ++ build.err) }
  let lib := (← IO.FS.realPath root) / ".lake" / "build" / "lib" / "lean"
  let r ← IO.FS.withTempDir fun tmp => do
    let printer := tmp / "Printer.lean"
    IO.FS.writeFile printer printerSource
    runner "lake" (#["env", "lean", "--run", printer.toString, mode] ++ printerArgs c lib ++ ms.toArray ++ #["--"]
      ++ roots.toArray) root
  if r.code != 0 then
    return .error { name := "the proofs print", ok := false, detail := linesOf (r.err ++ r.out) }
  if mode == "--inventory" then return .ok (fun _ => r.out)
  let printed := (linesOf r.out).toArray
  return .ok fun what =>
    String.join (printed.toList.filterMap fun l => (dropPrefix? (what ++ "\t") l).map (String.ofList · ++ "\n"))

/-- What the verdict reads, of the records and what the printer printed. -/
def inputOf (c : Config) (recorded : Kind → Option String) (printedAs : Printed) (data : RootData) : Input := {
  config := c
  recorded
  printed := fun k => printedAs k.name
  axioms := printedAs "axioms"
  docs := printedAs "docs"
  candidates := printedAs "roots"
  roots := data.roots
  granted := data.granted }

def readOpt (p : System.FilePath) : IO (Option String) := do
  if ← p.pathExists then some <$> IO.FS.readFile p else pure none

def readRoots (c : Config) (root : System.FilePath) : IO (Except Check RootData) := do
  let some src ← readOpt (root / c.rootsPath)
    | return .error { name := "the semantic roots read", ok := false, detail := [s!"no {c.rootsPath}"] }
  return (parseRoots c src).mapError fun e => { name := "the semantic roots read", ok := false, detail := [e] }

/-- The ledger's checks on the checkout at `root`, in the order printed. -/
def check (c : Config) (root : System.FilePath) (runner : Runner := run) : IO (List Check) := do
  let data ← match ← readRoots c root with
    | .ok d => pure d
    | .error e => return [e]
  match ← print c root data.roots (runner := runner) with
  | .error e => return [e]
  | .ok printedAs =>
    let tree ← Kind.all.mapM fun k => return (k, ← readOpt (root / k.path c))
    return verdict (inputOf c (fun k => (tree.lookup k).join) printedAs data)

/-- Records today's statements and definitions in the checkout at `root`;
what was recorded, a line each, or the failed checks that kept it from
recording: it records nothing while a rule other than the comparison fails
(`rules`: an unlisted root, an axiom not granted, `sorry`, a proof with no
docstring). Every record module is written whole beside itself first, under
a name of this run's own (its process and a clock reading), then each is
renamed into place, so an interrupted or concurrent update leaves each
record module whole, the old one or a new one; a temporary file a failure
leaves is removed before the error is thrown. -/
def update (c : Config) (root : System.FilePath) (runner : Runner := run) : IO (Except (List Check) (List String)) := do
  let data ← match ← readRoots c root with
    | .ok d => pure d
    | .error e => return .error [e]
  match ← print c root data.roots (runner := runner) with
  | .error e => return .error [e]
  | .ok printedAs =>
    let failed := (rules (inputOf c (fun _ => none) printedAs data)).filter (!·.ok)
    unless failed.isEmpty do return .error failed
    let tag := s!"{← IO.Process.getPID}-{← IO.monoNanosNow}"
    let staged := Kind.all.map fun k =>
      let path := root / k.path c
      (k, System.FilePath.mk s!"{path}.{tag}.tmp", path)
    try
      for (k, tmp, _) in staged do IO.FS.writeFile tmp (k.render c (printedAs k.name))
      for (_, tmp, path) in staged do IO.FS.rename tmp path
    catch e =>
      for (_, tmp, _) in staged do
        if ← tmp.pathExists then IO.FS.removeFile tmp
      throw e
    return .ok (Kind.all.map fun k => s!"recorded {countLines (printedAs k.name)} {k.name} in {k.path c}")

/-- Runs `k` with a new empty directory: under `scratch` when given (the
caller's directory, which it cleans after a kill of this process), removed
once `k` returns and kept when it throws, as a command that the runner could
not follow may still write there and the caller's cleanup waits for its end;
else in the system's temporary directory, removed afterwards in both
cases. -/
def withScratch (scratch : Option System.FilePath) (k : System.FilePath → IO α) : IO α := do
  match scratch with
  | none => IO.FS.withTempDir k
  | some s =>
    IO.FS.createDirAll s
    let dir := s / s!"ledger-base-{← IO.monoNanosNow}"
    IO.FS.createDir dir
    let r ← k dir
    IO.FS.removeDirAll dir
    return r

/-- Check the candidate's inert records against the exact integration base.
The exact ledger check must pass first, authenticating candidate fingerprints
and their module origins. Only new roots need a base build: the inventory
includes *all* declarations, not just definitions previously reached by a
root. A private clone gives the base its own build state without
registering a worktree; cleanup owns only this temporary directory, also
when an operation throws; it is made under `scratch` when given
(`withScratch`). `seed` may give the base's clone a build cache before it
builds (rr2 gives its snapshot of the base), or say why it did not. -/
def extension (c : Config) (root : System.FilePath) (base : String)
    (seed : System.FilePath → System.FilePath → IO (Option String) := fun _ _ => pure none)
    (runner : Runner := run) (scratch : Option System.FilePath := none) : IO (Except String Unit) := do
  let candidate ← match ← readRoots c root with
    | .ok d => pure d
    | .error e => return .error ("; ".intercalate e.detail)
  let atBase (path : String) : IO (Except String String) := do
    let r ← runner "git" #["show", s!"{base}:{path}"] root
    return if r.code == 0 then .ok r.out else .error s!"cannot read {path} at integration base {base}"
  let was ← match (← atBase c.rootsPath).bind (parseRoots c) with
    | .ok d => pure d
    | .error e => return .error e
  for k in Kind.all do
    let old ← atBase (k.path c)
    let now ← readOpt (root / k.path c)
    let result := do
      let old ← old
      let some now := now | throw s!"no {k.path c}"
      recordExtension c k old now
    if let .error e := result then return .error e
  -- Reject removals and changed grants before paying for a base inventory.
  if let .error e := rootExtension was candidate [] then return .error e
  if candidate.roots.all was.roots.contains then return .ok ()
  let modules ← modulesOf c root runner
  let some definitionSrc ← readOpt (root / Kind.definitions.path c)
    | return .error s!"no {Kind.definitions.path c}"
  let origins := do rootOrigins was candidate (← Kind.definitions.parse definitionSrc) (← modules)
  if let .error e := origins then return .error e
  withScratch scratch fun tmp => do
    let baseDir := tmp / "base"
    let abs ← IO.FS.realPath root
    let clone ← runner "git" #["clone", "--quiet", "--shared", "--no-checkout", "--", abs.toString, baseDir.toString] root
    if clone.code != 0 then return .error s!"cannot materialize integration base: {clone.err}"
    let checkout ← runner "git" #["checkout", "--quiet", "--detach", base] baseDir
    if checkout.code != 0 then return .error s!"cannot check out integration base: {checkout.err}"
    if let some why ← seed abs baseDir then
      IO.eprintln s!"ledger: the base builds without a cloned cache: {why}"
    match ← print c baseDir [] "--inventory" runner with
    | .error e => return .error s!"base inventory: {e.name}: {"; ".intercalate e.detail}"
    | .ok printed => return rootExtension was candidate (linesOf (printed "inventory"))

end Ledger
