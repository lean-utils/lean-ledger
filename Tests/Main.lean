import Ledger

/-!
# lean-ledger's tests

`lake test`: the pure rules on data made here, the printer on probe modules
compiled with the toolchain's `lean`, and the check, `update` and
`extension` on throwaway Lake packages with no other project in sight, in a
directory whose path has spaces, with two source directories.
-/

open Ledger

/-- A configuration shaped like a consumer's: the ledger inside a source
directory, a second source directory, a pinned library guarded. -/
def cfg : Config :=
  { project := "probe", sources := ["Probe", "Extra"], owned := ["Probe", "Extra"],
    guarded := ["Probe", "Extra", "Lib"], ledgerDir := "Probe/Guarantees" }

def has (ls : List String) (needle : String) : Bool := ls.any fun l => (l.splitOn needle).length > 1

def says (s needle : String) : Bool := (s.splitOn needle).length > 1

/-- The configuration's rules. -/
def configChecks : List (String × Bool) :=
  let bad (c : Config) (needle : String) := has c.problems needle
  [ ("config: a usable configuration has no problem", cfg.problems.isEmpty),
    ("config: no source, owned or guarded prefix is a problem",
      bad { cfg with sources := [] } "no sources" && bad { cfg with owned := [] } "no owned"
        && bad { cfg with guarded := [] } "no guarded"),
    ("config: a path with `..`, an absolute path, a space or an empty component is a problem",
      bad { cfg with sources := ["../Probe"] } "not a plain relative path"
        && bad { cfg with ledgerDir := "/Probe/Guarantees" } "not a plain relative path"
        && bad { cfg with sources := ["Pro be"] } "not a plain relative path"
        && bad { cfg with ledgerDir := "Probe//Guarantees" } "not a plain relative path"),
    ("config: an owned prefix that is not guarded is a problem",
      bad { cfg with guarded := ["Extra"] } "owned but not guarded: Probe"),
    ("config: a ledger directory that is a source directory or holds one is a problem",
      bad { cfg with ledgerDir := "Probe" } "holds the source directory Probe"
        && bad { cfg with sources := ["Probe/Guarantees/X"] } "holds the source directory"),
    ("config: the data paths lie in the ledger's directory, its namespace its components",
      cfg.dataPaths == ["Probe/Guarantees/Roots.lean", "Probe/Guarantees/Recorded/Statements.lean",
        "Probe/Guarantees/Recorded/Definitions.lean"] && cfg.namespace == "Probe.Guarantees"),
    ("config: the command line's defaults: owned from the sources, guarded from owned, the ledger under the first source",
      match configOf ["--source", "A", "--source", "B/C", "/x/proj", "--update"] with
      | .ok (c, rest) => c.owned == ["A", "B.C"] && c.guarded == c.owned && c.ledgerDir == "A/Guarantees"
          && c.project == "proj" && rest == ["/x/proj", "--update"]
      | .error _ => false),
    ("config: the command line refuses no source", (configOf ["/x"]) matches .error _) ]

/-- The ledger's rules on the pure verdict, on data made here. -/
def ledgerChecks : List (String × Bool) :=
  let was := "A.keep\tp\nA.change\tp → q\nA.old\tr\nA.gone\ts\n"
  let now := "A.keep\tp\nA.change\tp → q ∨ r\nA.renamed\tr\nA.added\tu\n"
  let diff := compareLines was now
  let odd := "A\t\"q\" \\ ∀ x, x\x01 \x7f\nprivate B\t\n"
  let defs := "D\t01\tProbe.M\nE\t\\\t\n"
  let src := Kind.statements.render cfg "A\tp\nB\tq\n"
  let unread (s : String) := Kind.statements.parse s matches .error _
  let faults := axiomFaults ("A\tClassical.choice, Quot.sound, propext\nB\t\nC\tLean.ofReduceBool, propext\nD\tsorryAx\n" ++
    "V\tV._native.native_decide.ax_1_1, propext\nW\tV._native.native_decide.ax_1_1\n") [("V", "V._native.native_decide.ax_1_1")]
  let missing := unlisted "Probe.Inv\nProbe.Kept\nProbe.Kept\n" ["Probe.Inv", "Probe.Extra"]
  let input : Input := {
    config := cfg
    recorded := fun
      | .statements => some (Kind.statements.render cfg "A\tp\n")
      | .definitions => some (Kind.definitions.render cfg "D\t01\tProbe.M\n")
    printed := fun | .statements => "A\tp\n" | .definitions => "D\t01\tProbe.M\n"
    axioms := "A\tpropext\n", docs := "A\tp holds.\n", candidates := "Probe.D\n", roots := ["Probe.D"], granted := [] }
  let fails (i : Input) (needle : String) :=
    let cs := verdict i
    cs.any (!·.ok) && has (cs.flatMap (·.detail)) needle
  [ ("ledger: a changed statement is named with what it was and is",
      has diff "changed A.change" && has diff "  was: p → q" && has diff "  now: p → q ∨ r"),
    ("ledger: a recorded name gone with a new one of its statement is a rename; a gone one missing, an unrecorded one new",
      has diff "renamed A.old -> A.renamed" && has diff "missing A.gone" && has diff "new A.added" && !has diff "A.keep"
        && has (compareLines was now (rename := false)) "missing A.old"),
    ("ledger: a definition moved to another module is a change",
      has (compareLines "D\t01\tProbe.M\n" "D\t01\tProbe.N\n") "changed D"),
    ("ledger: the records written as Lean read back as the lines written, none as none",
      (Kind.statements.parse (Kind.statements.render cfg odd)).toOption == some odd
        && (Kind.definitions.parse (Kind.definitions.render cfg defs)).toOption == some defs
        && (Kind.statements.parse (Kind.statements.render cfg "")).toOption == some ""),
    ("ledger: a record module is in the ledger's namespace and names the project",
      says src "namespace Probe.Guarantees.Recorded" && says src "end Probe.Guarantees.Recorded"
        && says src "of probe's proofs"),
    ("ledger: a record module spaced otherwise, short of a field, without its closing line or of the other kind does not read",
      unread (src.replace "(\"A\", \"p\")" "(\"A\",\"p\")") && unread (src.replace ", \"p\")" ")")
        && unread (src.replace "\n]\n" "\n") && unread (src.replace "\"q\")" "\"q\"),")
        && unread (Kind.definitions.render cfg "D\t01\tProbe.M\n")),
    ("ledger: a proof on Lean's axioms or none passes; another axiom or sorryAx fails, a granted one only for its proof",
      faults == ["C: Lean.ofReduceBool", "D: sorryAx", "W: V._native.native_decide.ax_1_1"]
        && axiomFaults "D\tsorryAx\n" [("D", "sorryAx")] == ["D: sorryAx"]),
    ("ledger: a predicate a statement names that no root lists is named once; an extra root is no fault",
      missing == ["Probe.Kept"]),
    ("ledger: a recorded proof with no docstring, or a blank one, is named",
      undocumented "A\tp\nB\tq\nC\tr\n" "A\tholds.\nB\t \n" == ["B", "C"]),
    ("ledger: the verdict passes the records as they are, with their counts",
      (verdict input).all (·.ok)
        && (verdict input).any (·.name == s!"every proof's statement is the one recorded in {Kind.statements.path cfg} (1)")),
    ("ledger: the verdict fails a changed fingerprint, saying it is the owner's decision",
      fails { input with printed := fun | .statements => "A\tp\n" | .definitions => "D\t02\tProbe.M\n" }
        "A definition a semantic root reaches is the owner's decision"),
    ("ledger: the verdict fails an unrecorded proof, sorryAx, an unlisted predicate and a proof with no docstring",
      fails { input with printed := fun | .statements => "A\tp\nB\tq\n" | .definitions => "D\t01\tProbe.M\n" } "new B"
        && fails { input with axioms := "A\tsorryAx\n" } "A: sorryAx"
        && fails { input with candidates := "Probe.D\nProbe.E\n" } "not a root: Probe.E"
        && fails { input with docs := "A\t\n" } "no docstring on A"),
    ("ledger: a new proof with no docstring breaks a rule before it is recorded, which `update` requires to pass",
      (rules { input with printed := fun | .statements => "A\tp\nB\tq\n" | .definitions => "" }).any fun c =>
        !c.ok && c.detail == ["no docstring on B"]),
    ("ledger: the verdict fails a record module missing or not read",
      fails { input with recorded := fun k => if k == .definitions then none else input.recorded k } s!"no {Kind.definitions.path cfg}"
        && fails { input with recorded := fun k => if k == .definitions then some "x\n" else input.recorded k } "does not read: no line") ]

/-- The additive rule: strict inert data parsing, duplicate rejection, and new
roots that may not reclassify old definitions. -/
def extensionChecks : List (String × Bool) :=
  let roots (rs : String) (gs : String := "") :=
    s!"namespace Probe.Guarantees.Roots\ndef roots : List String := [{rs}]\ndef granted : List (String × String) := [{gs}]\nend Probe.Guarantees.Roots\n"
  let base : RootData := { roots := ["Old"], granted := [] }
  let added := { base with roots := ["New", "Old"] }
  let fails (r : Except String Unit) := r matches .error _
  let recs := Kind.statements.render cfg
  let defs := Kind.definitions.render cfg
  let parseFails (s : String) := parseRoots cfg s matches .error _
  [ ("extension: statements and newly reached definitions may be added, not changed, removed or renamed",
      (recordExtension cfg .statements (recs "A\tp\n") (recs "B\tq\nA\tp\n")).isOk
        && (recordExtension cfg .definitions (defs "D\t01\tProbe.M\n") (defs "D\t01\tProbe.M\nE\t02\tProbe.M\n")).isOk
        && fails (recordExtension cfg .statements (recs "A\tp\n") (recs "A\tq\n"))
        && fails (recordExtension cfg .statements (recs "A\tp\n") (recs "B\tp\n"))
        && fails (recordExtension cfg .statements (recs "A\tp\n") (recs ""))
        && fails (recordExtension cfg .definitions (defs "D\t01\tProbe.M\n") (defs "D\t02\tProbe.M\n"))
        && fails (recordExtension cfg .definitions (defs "D\t01\tProbe.M\n") (defs "D\t01\tProbe.N\n"))),
    ("extension: duplicate keys and executable record additions are rejected",
      (Kind.statements.parse (recs "A\tp\nA\tp\n") matches .error _)
        && fails (recordExtension cfg .statements (recs "A\tp\n") (recs "A\tp\n" ++ "#eval IO.println 1\n"))),
    ("extension: roots parse as complete literal data, comments and formatting irrelevant",
      (parseRoots cfg ("/- outer /- nested -/ comment -/\n" ++ roots "\"Old\", -- root\n\"New\"" )).toOption
        == some { base with roots := ["Old", "New"] }
        && (parseRoots cfg (roots "\"Old\"" "(\"proof\", \"axiom\")")).toOption
          == some { base with granted := [("proof", "axiom")] }),
    ("extension: commands, computed roots, duplicates, missing delimiters, unclosed comments and another namespace fail closed",
      [roots "\"Old\"" ++ "#eval IO.println 1", (roots "\"Old\"").replace "[\"Old\"]" "([\"Old\"] ++ [])",
        roots "\"Old\", \"Old\"", roots "\"Old\"" "(\"p\", \"a\"), (\"p\", \"a\")",
        (roots "\"Old\"").replace "]" "", "/-" ++ roots "\"Old\"",
        (roots "\"Old\"").replace "Probe.Guarantees.Roots" "Other.Roots"].all parseFails),
    ("extension: existing roots and grants preserved; new roots name only new definitions",
      (rootExtension base added ["Old", "Other"]).isOk
        && fails (rootExtension base added ["New"])
        && fails (rootExtension base { base with roots := [] } [])
        && fails (rootExtension base { base with granted := [("p", "a")] } [])
        && fails (rootExtension { base with granted := [("p", "a")] } base [])),
    ("extension: changing visibility cannot make a pre-existing definition a new root",
      fails (rootExtension base added ["private New"])
        && fails (rootExtension base { base with roots := ["Old", "private New"] } ["New"])),
    ("extension: new roots must originate in scanned checkout modules, not newly imported library definitions",
      (rootOrigins base added "New\t01\tProbe.New\n" ["Probe.New"]).isOk
        && fails (rootOrigins base added "New\t01\tExternal\n" ["Probe.New"])
        && fails (rootOrigins base added "" ["Probe.New"])
        && (rootOrigins base base "" []).isOk),
    ("extension: only the three data paths are extensible, never another file in the ledger's directory",
      cfg.dataPaths.all (extensiblePath cfg)
        && ["Probe/Guarantees/Print.lean", "Probe/Guarantees/Extra.lean", "Probe/Other.lean"].all (!extensiblePath cfg ·)) ]

/-- A child's exit status and output, or a thrown error naming it. -/
def sh (cmd : String) (args : Array String) (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) : IO Ran := do
  let o ← IO.Process.output { cmd, args, cwd, env, stdin := .null }
  return ⟨o.exitCode, o.stdout, o.stderr⟩

def shOk (cmd : String) (args : Array String) (cwd : Option System.FilePath := none) : IO String := do
  let r ← sh cmd args cwd
  unless r.code == 0 do throw (IO.userError s!"{cmd} {args}: {r.code}: {r.err}")
  return r.out

/-- The printer the library holds is `Printer.lean` as it is in this
checkout: the library's build is not stale. -/
def printerCurrent : IO (List (String × Bool)) := do
  return [("printer: the library holds Printer.lean as it is", printerSource == (← IO.FS.readFile "Printer.lean"))]

/-- The printer on probe modules compiled here, in two versions: the second
makes the root `Good` trivially true and changes the proof inside the root
`h`. A library module `Lib.Dep`, which a root reaches, is guarded only when
its prefix is given. -/
def printerChecks : IO (List (String × Bool)) := IO.FS.withTempDir fun tmp => do
  try
    let lean := (← IO.getEnv "LEAN").getD "lean"
    let printer := tmp / "Printer.lean"
    IO.FS.writeFile printer printerSource
    let dep := "namespace Lib\ndef Base (n : Nat) : Prop := n > 0\nend Lib\n"
    let v1 := "import Lib.Dep
namespace Probe
private def Hidden : Prop := True
def Good (n : Nat) : Prop := n > 2
def f (n : Nat) : Nat := n + 1
/-- Good holds on. -/
theorem good_f : ∀ n, Good n → Good (f n) := by intro n h; unfold Good f at *; omega
def h (n : Nat) : Fin (n + 1) := ⟨n, by omega⟩
theorem h_val : ∀ n, (h n).val = n := fun _ => rfl
theorem unfinished : ∀ n : Nat, n = n + 0 := sorry
theorem plain : 1 = 1 := rfl
def Small (n : Nat) : Bool := n < 10
theorem small_3 : Small 3 = true := rfl
def UsesLib (n : Nat) : Prop := Lib.Base n
end Probe
"
    let v2 := (v1.replace "def Good (n : Nat) : Prop := n > 2" "def Good (_ : Nat) : Prop := True")
      |>.replace "by intro n h; unfold Good f at *; omega" "fun _ _ => trivial" |>.replace "⟨n, by omega⟩" "⟨n, Nat.lt_succ_self n⟩"
    let compile (dir : System.FilePath) (src : String) : IO Unit := do
      IO.FS.createDirAll (dir / "Lib")
      IO.FS.writeFile (dir / "Lib" / "Dep.lean") dep
      IO.FS.writeFile (dir / "Probe.lean") src
      let env := #[("LEAN_PATH", some dir.toString)]
      for m in ["Lib/Dep", "Probe"] do
        let c ← sh lean #["-R", dir.toString, "-o", (dir / s!"{m}.olean").toString, (dir / s!"{m}.lean").toString] (env := env)
        if c.code != 0 then throw (IO.userError s!"lean probe {dir}: {c.out}{c.err}")
    let printOf (path : String) (lib : System.FilePath) (guards : List String) (roots : Array String) : IO Ran :=
      sh lean (#["--run", printer.toString, "--all", "--own", "Probe"] ++ (guards.toArray.flatMap (#["--guard", ·]))
        ++ #["--lib", lib.toString, "Probe", "--"] ++ roots) (env := #[("LEAN_PATH", some path)])
    let d1 := tmp / "v1"
    let d2 := tmp / "v2"
    compile d1 v1
    compile d2 v2
    let roots := #["Probe.Good", "Probe.h", "Probe.UsesLib"]
    let r1 ← printOf d1.toString d1 ["Probe"] roots
    let r2 ← printOf d2.toString d2 ["Probe"] roots
    let rl ← printOf d1.toString d1 ["Probe", "Lib"] roots
    let rg ← printOf d1.toString d1 ["Probe"] #["Probe.Gone"]
    let ra ← printOf d1.toString d1 ["Probe"] #["_private.Probe.0.Probe.Hidden"]
    -- The second version first on the search path: Probe is read from
    -- outside the build named by `--lib`.
    let rs ← printOf s!"{d2}:{d1}" d1 ["Probe"] roots
    if r1.code != 0 then IO.eprintln s!"printer: {r1.err}"
    let ls (p : String) := (p.splitOn "\n").filter (!·.isEmpty)
    let line (p mode name : String) := (ls p).find? (·.startsWith s!"{mode}\t{name}\t")
    let hasLine (p l : String) := (ls p).contains l
    let p1 := r1.out
    let p2 := r2.out
    return [
      ("printer: each proof's statement is printed, a sorry's among them",
        r1.code == 0 && (line p1 "statements" "Probe.good_f").isSome && (line p1 "statements" "Probe.h_val").isSome
          && (line p1 "statements" "Probe.unfinished").isSome),
      ("printer: a sorry is printed as the axiom sorryAx, a proof on none with an empty field",
        ((line p1 "axioms" "Probe.unfinished").map (·.endsWith "sorryAx")).getD false
          && hasLine p1 "axioms\tProbe.plain\t"),
      ("printer: a docstring is printed on its proof's line, none as an empty field",
        hasLine p1 "docs\tProbe.good_f\tGood holds on." && hasLine p1 "docs\tProbe.unfinished\t"),
      ("printer: the owned predicate a statement names, Prop- or Bool-valued, is a root it needs, the function it names is not",
        hasLine p1 "roots\tProbe.Good" && hasLine p1 "roots\tProbe.Small" && !(ls p1).any (·.startsWith "roots\tProbe.f")),
      ("printer: the roots are fingerprinted, a function only a statement names is not",
        (line p1 "definitions" "Probe.Good").isSome && (line p1 "definitions" "Probe.h").isSome
          && (line p1 "definitions" "Probe.f").isNone),
      ("printer: a root made trivially true changes its fingerprint, a proof changed inside a root does not",
        line p1 "definitions" "Probe.Good" != line p2 "definitions" "Probe.Good"
          && line p1 "definitions" "Probe.h" == line p2 "definitions" "Probe.h"
          && line p1 "statements" "Probe.good_f" == line p2 "statements" "Probe.good_f"),
      ("printer: a library definition a root reaches is fingerprinted only when its prefix is guarded",
        (line p1 "definitions" "Lib.Base").isNone
          && ((line rl.out "definitions" "Lib.Base").map (·.endsWith "\tLib.Dep")).getD false),
      ("printer: a root the modules lack fails the printing, naming it",
        rg.code != 0 && says rg.err "no root Probe.Gone"),
      ("printer: a raw private internal name cannot alias the canonical base-inventory key",
        ra.code != 0 && says ra.err "is not its canonical name private Probe.Hidden"),
      ("printer: an owned module found first on another search path fails the printing",
        rs.code != 0 && says rs.err "the owned module Probe is read from") ]
  catch e =>
    IO.eprintln s!"printer: {e}"
    return [("printer: the probes ran", false)]

/-- The roots module of the probe package. -/
def rootsSrc (rs : String) : String :=
  s!"namespace Probe.Guarantees.Roots\ndef roots : List String := [{rs}]\ndef granted : List (String × String) := []\nend Probe.Guarantees.Roots\n"

/-- The probe package's main module at the base. -/
def probeSrc : String :=
  "namespace Probe\nprivate def Secret : Bool := false\ndef Old : Prop := True\ndef Kept (n : Nat) : Prop := n = n\n/-- Kept holds. -/\ntheorem kept : Kept 1 := by simp [Kept]\nend Probe\n"

/-- The second source directory's module. -/
def extraSrc : String :=
  "namespace Extra\n/-- Two is two. -/\ntheorem two : 2 = 2 := rfl\nend Extra\n"

/-- A fresh Lake package and git repository at `dir`, with the probe's two
source directories and its roots, nothing recorded or committed. -/
def probePackage (dir : System.FilePath) (lakefile : String := "") : IO Unit := do
  IO.FS.createDirAll (dir / "Probe" / "Guarantees" / "Recorded")
  IO.FS.createDirAll (dir / "Extra")
  discard <| shOk "git" #["init", "-q", dir.toString]
  discard <| shOk "git" #["config", "user.email", "test@example.invalid"] dir
  discard <| shOk "git" #["config", "user.name", "Test"] dir
  IO.FS.writeFile (dir / "lakefile.lean")
    ("import Lake\nopen Lake DSL\npackage probe\n" ++ lakefile ++ "lean_lib Probe\nlean_lib Extra\n")
  IO.FS.writeFile (dir / "lean-toolchain") (← IO.FS.readFile "lean-toolchain")
  IO.FS.writeFile (dir / ".gitignore") ".lake/\n"
  IO.FS.writeFile (dir / "Probe" / "Main.lean") probeSrc
  IO.FS.writeFile (dir / "Extra" / "Two.lean") extraSrc
  IO.FS.writeFile (dir / cfg.rootsPath) (rootsSrc "\"Probe.Kept\"")

def commitAll (dir : System.FilePath) (msg : String) : IO String := do
  discard <| shOk "git" #["add", "-A"] dir
  discard <| shOk "git" #["commit", "-q", "-m", msg] dir
  return (← shOk "git" #["rev-parse", "HEAD"] dir).trimAscii.toString

def failsWith (cs : List Check) (needle : String) : Bool :=
  cs.any fun c => !c.ok && (says c.name needle || has c.detail needle)

/-- The check, `update` and `extension` on throwaway Lake packages, each a
linked worktree of one base commit. -/
def packageChecks : IO (List (String × Bool)) := IO.FS.withTempDir fun tmp => do
  try
    let top := tmp / "a dir with spaces"
    let repo := top / "repo"
    probePackage repo
    let recorded ← update cfg repo
    let exact ← check cfg repo
    let base ← commitAll repo "base"
    let worktree (name : String) : IO System.FilePath := do
      let dir := top / name
      discard <| shOk "git" #["worktree", "add", "-q", "-b", name, dir.toString, base] repo
      return dir
    let write (dir : System.FilePath) (src rs : String) : IO Unit := do
      IO.FS.writeFile (dir / "Probe" / "Main.lean") src
      IO.FS.writeFile (dir / cfg.rootsPath) rs
    let freshSrc := probeSrc.replace "end Probe" "def Fresh : Prop := True\n/-- Fresh holds. -/\ntheorem fresh : Fresh := trivial\nend Probe"
    let freshRoots := rootsSrc "\"Probe.Kept\", \"Probe.Fresh\""
    -- Drift: a root's body and a statement changed, records kept.
    let drift ← worktree "drift"
    write drift (probeSrc.replace "n = n" "True") (rootsSrc "\"Probe.Kept\"")
    let drifted ← check cfg drift
    write drift (probeSrc.replace "theorem kept : Kept 1" "theorem kept : Kept 2") (rootsSrc "\"Probe.Kept\"")
    let restated ← check cfg drift
    -- Extension: a new theorem and a new root.
    let fresh ← worktree "fresh"
    let noRoots ← extension cfg fresh base
    write fresh freshSrc freshRoots
    let freshUpdated ← update cfg fresh
    let freshExact ← check cfg fresh
    let scratch := top / "scratch"
    let cwds ← IO.mkRef (#[] : Array System.FilePath)
    let recording : Runner := fun cmd args cwd => do
      cwds.modify (·.push cwd)
      run cmd args cwd
    let freshExt ← extension cfg fresh base (runner := recording) (scratch := some scratch)
    if let .error e := freshExt then IO.eprintln s!"package: fresh extension: {e}"
    let scratched := (← cwds.get).any (·.toString.startsWith scratch.toString)
      && (← scratch.pathExists) && (← scratch.readDir).isEmpty
    -- Replacement: an old statement rewritten and recorded again.
    let rewritten ← worktree "rewritten"
    write rewritten (freshSrc.replace "theorem kept : Kept 1 := by simp [Kept]" "theorem kept : True := trivial") freshRoots
    let rewrittenUpdated ← update cfg rewritten
    let rewrittenExact ← check cfg rewritten
    let rewrittenExt ← extension cfg rewritten base
    -- Deletion: a theorem removed and the records made again.
    let deleted ← worktree "deleted"
    write deleted (probeSrc.replace "/-- Kept holds. -/\ntheorem kept : Kept 1 := by simp [Kept]\n" "") (rootsSrc "\"Probe.Kept\"")
    let deletedUpdated ← update cfg deleted
    let deletedExt ← extension cfg deleted base
    -- An old definition made a new root.
    let old ← worktree "old"
    write old freshSrc (rootsSrc "\"Probe.Kept\", \"Probe.Fresh\", \"Probe.Old\"")
    discard <| update cfg old
    let oldExt ← extension cfg old base
    -- A stray module in the ledger's directory, no module, no roots.
    let stray ← worktree "stray"
    IO.FS.writeFile (stray / "Probe" / "Guarantees" / "Hidden.lean") "/-- hidden -/\ntheorem hidden : True := trivial\n"
    let strayed ← check cfg stray
    let none_ ← check { cfg with sources := ["Nothing"], owned := ["Nothing"], guarded := ["Nothing"] } repo
    let rootless ← worktree "rootless"
    IO.FS.removeFile (rootless / cfg.rootsPath)
    let unrooted ← check cfg rootless
    -- An interrupted update: the definitions' record is a directory, so its
    -- rename fails after the statements' succeeded.
    let cut ← worktree "cut"
    write cut freshSrc freshRoots
    IO.FS.removeFile (cut / Kind.definitions.path cfg)
    IO.FS.createDirAll (cut / Kind.definitions.path cfg / "x")
    let interrupted ← try discard <| update cfg cut; pure false catch _ => pure true
    let statementsAfter ← IO.FS.readFile (cut / Kind.statements.path cfg)
    let leftovers := (← (cut / cfg.ledgerDir / "Recorded").readDir).filter (·.fileName.endsWith ".tmp")
    -- A module whose name git would quote, and a stray module in a ledger
    -- directory outside every source directory.
    let quoted ← worktree "quoted"
    IO.FS.writeFile (quoted / "Extra" / "Été.lean") "namespace Extra\ntheorem undocumented : 3 = 3 := rfl\nend Extra\n"
    let quotedChecked ← check cfg quoted
    let outside ← worktree "outside"
    IO.FS.createDirAll (outside / "Ledger" / "Recorded")
    for p in cfg.dataPaths do
      IO.FS.rename (outside / p) (outside / (p.replace "Probe/Guarantees/" "Ledger/"))
    IO.FS.writeFile (outside / "Ledger" / "Hidden.lean") "/-- hidden -/\ntheorem hidden : True := trivial\n"
    let outsideCfg := { cfg with ledgerDir := "Ledger" }
    IO.FS.writeFile (outside / outsideCfg.rootsPath)
      ((← IO.FS.readFile (outside / outsideCfg.rootsPath)).replace "Probe.Guarantees.Roots" "Ledger.Roots")
    let outsideChecked ← check outsideCfg outside
    -- Package substitution: a dependency package ships a module under an
    -- owned prefix, which the probe imports.
    let sub := top / "sub"
    IO.FS.createDirAll (sub / "Probe")
    IO.FS.writeFile (sub / "lakefile.lean") "import Lake\nopen Lake DSL\npackage sub\nlean_lib Probe.Sub where\n  roots := #[`Probe.Sub]\n"
    IO.FS.writeFile (sub / "lean-toolchain") (← IO.FS.readFile "lean-toolchain")
    IO.FS.writeFile (sub / "Probe" / "Sub.lean") "namespace Probe\ndef Sub : Nat := 1\nend Probe\n"
    let substituted ← worktree "substituted"
    -- Its library claims only Probe.Main, so that Lake takes Probe.Sub from
    -- the dependency rather than as a missing file of its own.
    IO.FS.writeFile (substituted / "lakefile.lean")
      ("import Lake\nopen Lake DSL\npackage probe\nrequire sub from \"" ++ sub.toString ++ "\"\n" ++
        "lean_lib Probe where\n  roots := #[`Probe.Main]\nlean_lib Extra\n")
    IO.FS.writeFile (substituted / "Probe" / "Main.lean") ("import Probe.Sub\n" ++ probeSrc)
    -- The manifest a real candidate would carry for its new dependency.
    discard <| shOk "lake" #["update"] substituted
    let subbed ← check cfg substituted
    unless failsWith subbed "the proofs print" do
      for c in subbed do IO.eprintln s!"package: substituted: {c.name}: {c.detail.take 8}"
    return [
      ("package: a fresh package with two source directories, under a path with spaces, records and passes",
        recorded.isOk && exact.all (·.ok) && exact.length == 5),
      ("package: a root's body changed fails the definitions' comparison",
        failsWith drifted "changed Probe.Kept"),
      ("package: a statement changed fails the statements' comparison",
        failsWith restated "changed Probe.kept"),
      ("package: no roots added needs no base build; a new theorem and a new root record, pass and extend",
        noRoots.isOk && freshUpdated.isOk && freshExact.all (·.ok) && freshExt.isOk),
      ("package: with a scratch root the base is cloned and built under it, and its directory is removed after",
        scratched),
      ("package: records made again over a replaced statement pass the exact check but do not extend the base",
        rewrittenUpdated.isOk && rewrittenExact.all (·.ok)
          && (match rewrittenExt with | .error e => says e "changed or removed statements record Probe.kept" | .ok _ => false)),
      ("package: a deleted theorem does not extend the base",
        deletedUpdated.isOk && (match deletedExt with | .error e => says e "changed or removed statements record Probe.kept" | .ok _ => false)),
      ("package: a definition present at the base cannot become a new root",
        match oldExt with | .error e => says e "already present at the integration base" | .ok _ => false),
      ("package: another .lean file in the ledger's directory fails closed",
        failsWith strayed "Probe/Guarantees/Hidden.lean is in the ledger's directory"),
      ("package: no module under the sources fails closed", failsWith none_ "no module under"),
      ("package: no roots module fails closed", failsWith unrooted s!"no {cfg.rootsPath}"),
      ("package: an interrupted update leaves each record whole and no temporary file",
        interrupted && (Kind.statements.parse statementsAfter).isOk && leftovers.isEmpty),
      ("package: a module whose name git quotes is looked at",
        failsWith quotedChecked "new Extra.undocumented" && failsWith quotedChecked "no docstring on Extra.undocumented"),
      ("package: another .lean file in a ledger directory outside the sources fails closed",
        failsWith outsideChecked "Ledger/Hidden.lean is in the ledger's directory"),
      ("package: an owned module shipped by a dependency package fails the printing",
        -- Lean resolves a module prefix in the first search root that holds
        -- it, so the checkout's own Probe.Main is then looked for in the
        -- dependency and not found; either way, the printing fails.
        failsWith subbed "the proofs print") ]
  catch e =>
    IO.eprintln s!"package: {e}"
    return [("package: the fixtures ran", false)]

def main : IO UInt32 := do
  let results := configChecks ++ ledgerChecks ++ extensionChecks ++ (← printerCurrent) ++ (← printerChecks) ++ (← packageChecks)
  for (name, ok) in results do
    IO.println s!"{if ok then "ok  " else "FAIL"} {name}"
  let failed := results.filter (!·.2)
  IO.println s!"{results.length - failed.length}/{results.length} passed"
  return if failed.isEmpty then 0 else 1
