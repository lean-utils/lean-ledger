/-!
# The guarantee ledger

What a Lean project's theorems guarantee and how the guarantees are kept:
every theorem of the project's modules says in its docstring what its
statement guarantees, in words. This module is the ledger's specification
and its rules, one pure function, `verdict`, from what the check reads to
what it finds. Taken from rr2's ledger (rr2's `Rr2/Guarantees/`, itself from
rr's), its paths and module names made a `Config` (rr2 item dykxv6).

## What a project configures

A `Config` names the project's source directories, the module prefixes it
owns, the module prefixes whose definitions the ledger fingerprints, and the
ledger's directory. Nothing is inferred: not ownership from a directory, nor
which libraries are guarded from where their artifacts lie.

The ledger's directory holds exactly three data files, which the project
keeps as its own (`Kind.path`, `Config.rootsPath`): `Roots.lean`,
`Recorded/Statements.lean` and `Recorded/Definitions.lean`. It may lie inside
a source directory, which the scan then skips; any other `.lean` file there
fails the check, so that no proof is hidden from it.

## How the ledger is kept

`Recorded/Statements.lean` records each proof's statement as Lean prints it
(the printer, `Printer.lean`), one tuple per proof: its name and its type. A
statement says what it says through the definitions it names, so a weakened
definition could hide behind an unchanged statement. The ones a statement's
meaning rests on are its semantic roots, listed by hand in `Roots.lean`: the
predicates (Prop- or Bool-valued) and instances of the owned modules the
statements name, and any other definition review adds.
`Recorded/Definitions.lean` records what the roots reach, transitively, as
the check computes it, never by hand: one tuple per constant of a guarded
module (`Config.guarded`) reached from a root through types, definitions'
values, instances, inductive types' constructors and the code the compiler
runs instead (`implemented_by`, `extern`), never through a proof; its name, a
fingerprint of its meaning and its module. The fingerprint is a 64-bit hash
of its type and value with every proof in them made one constant, its
universe parameters, binder annotations, a definition's safety and an
inductive type's shape, not of binder names; so a changed proof changes no
line, a changed body does. A function a statement names that no root
reaches is not recorded: the theorem is about whatever it computes and is
proved again of the new code, so refactoring it needs no approval.

The walk stops at a module outside `Config.guarded`: its definitions are not
fingerprinted, and a guarded definition reached only through one of them is
not seen. A project lists every library whose bodies its statements rest on
(the libraries it pins by commit) and leaves Lean's own (Init, Std, Lean) to
its toolchain pin: a toolchain bump is no mass approval.

The proofs looked at are those of every module under a source directory that
git counts (tracked, or untracked but not ignored, also one no executable
imports), except the ledger's own data files. A proof is a theorem, a field
of a structure in `Prop`, a definition whose value is a proof, or an axiom; a
private one is recorded as `private NAME`, an axiom as `axiom NAME`.

Each record is read as the line `NAME<TAB>…` of its fields (`Kind.parse`),
and the check (`verdict`) fails when

- a statement differs from the recorded one, is missing, or a proof is not
  recorded; a recorded name gone with a new name of the same statement is
  listed as a rename;
- the same of a recorded definition's fingerprint or module;
- a statement names a predicate (a definition whose type ends in `Prop` or
  `Bool`) or an instance of the owned modules that `Roots.lean` does not
  list, so that the list cannot go stale; a listed root that is gone fails
  the printing;
- a proof rests on an axiom other than Lean's `propext`, `Quot.sound` and
  `Classical.choice`, and the ones `Roots.lean` grants a named proof (a
  `native_decide`'s, which trusts the compiler); `sorryAx`, a `sorry`, always
  fails;
- a proof has no docstring, the guarantee in words; this rule, the roots'
  and the axioms' are also kept by `update`, which records nothing while one
  fails.

## Who changes the records

A refactor keeps every statement and every recorded definition. Changes or
removals are the owner's decision, never an agent's to weaken a theorem or
what it rests on so that a step compiles. A consumer may let an agent record
additions with `--update` when its trusted integration compares the
candidate's records and roots with its base (`Ledger.extension`): every
existing statement, fingerprint and root kept, new roots naming only
definitions absent from the base, grants unchanged. Additivity preserves
existing guarantees, not the worth of new ones.

What the check does not see: a definition of a module outside
`Config.guarded` (above). A function a statement names whose result is
neither `Prop` nor `Bool` is no root unless review lists it: the theorem is
proved again of whatever it computes, so a change that makes a theorem
vacuous is for the project's tests to catch. A fingerprint changes with any
change of the term, also one that keeps its meaning (`x + 0` for `x`). A
theorem's proof is read only for the axioms it rests on. Nor does the check
prove that a docstring says what its statement does: review checks that.

## Reading

A recorded line is split at its tabs into fields, `NAME<TAB>…`, a proof or a
definition keyed by its name, the last line of a key counting.
-/

namespace Ledger

/-! ## Reading lines and fields -/

/-- The lines of a text: split at each line break, the empty piece after a
final one dropped. -/
def linesOf (s : String) : List String :=
  let ls := s.splitOn "\n"
  if ls.getLast? == some "" then ls.dropLast else ls

/-- `s` with the prefix `p` taken off, if it starts with it. -/
def dropPrefix? (p s : String) : Option (List Char) :=
  let (pc, sc) := (p.toList, s.toList)
  if pc.isPrefixOf sc then some (sc.drop pc.length) else none

def startsWith (s p : String) : Bool := (dropPrefix? p s).isSome

/-! ## The configuration -/

/-- What a project tells the ledger. Paths are relative to the checkout's
top, `/`-separated, with no `.` or `..` component; the checkout's top is the
package's source directory, so a file `A/B.lean` is the module `A.B`. -/
structure Config where
  /-- The project's name, in the record modules' headings. -/
  project : String
  /-- The directories whose `.lean` files are the modules looked at. -/
  sources : List String
  /-- The module prefixes the project owns: every module looked at has one,
  and a predicate or instance a statement names is a candidate root only in
  one of them. -/
  owned : List String
  /-- The module prefixes whose definitions the roots' walk fingerprints:
  the owned ones and the libraries the project pins by commit. -/
  guarded : List String
  /-- The ledger's directory, holding its three data files. -/
  ledgerDir : String
  deriving Repr, Inhabited

/-- The two recorded files. -/
inductive Kind where
  | statements | definitions
  deriving DecidableEq, Repr, Inhabited

def Kind.all : List Kind := [.statements, .definitions]

def Kind.name : Kind → String
  | .statements => "statements" | .definitions => "definitions"

/-- The Lean module that records the kind, from the checkout's top. -/
def Kind.path (c : Config) : Kind → String
  | .statements => s!"{c.ledgerDir}/Recorded/Statements.lean"
  | .definitions => s!"{c.ledgerDir}/Recorded/Definitions.lean"

/-- The fields of a recorded line of the kind. -/
def Kind.fields : Kind → Nat
  | .definitions => 3
  | .statements => 2

/-- The roots module, from the checkout's top. -/
def Config.rootsPath (c : Config) : String := s!"{c.ledgerDir}/Roots.lean"

/-- The ledger's three data files: the only files of its directory. -/
def Config.dataPaths (c : Config) : List String := c.rootsPath :: Kind.all.map (Kind.path c)

/-- The namespace of the ledger's data modules: its directory's components
joined by dots. -/
def Config.namespace (c : Config) : String := c.ledgerDir.replace "/" "."

/-- Whether `p` is the directory `d` or a path below it. -/
def within (p d : String) : Bool := p == d || startsWith p (d ++ "/")

/-- Whether the module `m` is `p` or below it. -/
def underPrefix (m p : String) : Bool := m == p || startsWith m (p ++ ".")

/-- A path's components are names a module may have: non-empty, letters,
digits and `_`, not starting with a digit. -/
def moduleLike (p : String) : Bool :=
  !p.isEmpty && (p.splitOn "/").all fun s =>
    !s.isEmpty && s.all (fun ch => ch.isAlphanum || ch == '_') && !s.front.isDigit

/-- What makes the configuration unusable, or nothing: no source, owned or
guarded prefix; a path that is not relative and plain; a prefix that is not
a module name; an owned prefix not guarded; a ledger directory that is a
source directory or holds one, so that it would hide its proofs. -/
def Config.problems (c : Config) : List String :=
  let empty := [("sources", c.sources), ("owned", c.owned), ("guarded", c.guarded)].filterMap
    fun (n, xs) => if xs.isEmpty then some s!"no {n} given" else none
  let paths := (c.ledgerDir :: c.sources).filter (!moduleLike ·) |>.map (s!"not a plain relative path of module names: {·}")
  let prefixes := (c.owned ++ c.guarded).filter (fun p => !moduleLike (p.replace "." "/")) |>.map (s!"not a module prefix: {·}")
  let unguarded := c.owned.filter (fun o => !c.guarded.any (underPrefix o ·)) |>.map (s!"owned but not guarded: {·}")
  let hides := c.sources.filter (within · c.ledgerDir) |>.map (s!"the ledger's directory {c.ledgerDir} holds the source directory {·}")
  empty ++ paths ++ prefixes ++ unguarded ++ hides

/-- The `i`-th tab-separated field of a line, from 1, empty when there is none. -/
def field (l : String) (i : Nat) : String := (l.splitOn "\t").getD (i - 1) ""

/-- The key of a line, its name. -/
def keyOf (l : String) : String := field l 1

/-- What a line records for its key: its second field, and a definition's
module after a space, so that a definition moved to another module is a
change. -/
def valueOf (l : String) : String :=
  let fs := l.splitOn "\t"
  fs.getD 1 "" ++ (if fs.length > 2 then " " ++ fs.getD 2 "" else "")

/-- A list of strings as a sorted array, for `mem`. -/
def sortedSet (xs : List String) : Array String := xs.toArray.qsort (· < ·)

/-- Binary search for a key in an array sorted by it. -/
def search (size : Nat) (at_ : Nat → String) (k : String) : Option Nat := Id.run do
  let mut lo := 0
  let mut hi := size
  while lo < hi do
    let mid := (lo + hi) / 2
    let k' := at_ mid
    if k' < k then lo := mid + 1
    else if k < k' then hi := mid
    else return some mid
  return none

def mem (s : Array String) (k : String) : Bool := (search s.size (s.getD · "") k).isSome

/-- Lines as a table from their key to their value, sorted by key; of a key
given twice, the last line counts. -/
def tableBy (key value : String → String) (ls : List String) : Array (String × String) :=
  let tagged := (ls.zipIdx.map fun (l, i) => (key l, value l, i)).toArray
  let sorted := tagged.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.2 < b.2.2)
  sorted.foldl (init := #[]) fun acc (k, v, _) =>
    match acc.back? with
    | some (k', _) => if k' == k then acc.pop.push (k, v) else acc.push (k, v)
    | none => acc.push (k, v)

def table (text : String) : Array (String × String) := tableBy keyOf valueOf (linesOf text)

def lookup (t : Array (String × String)) (k : String) : Option String :=
  (search t.size (fun i => (t.getD i ("", "")).1) k).map fun i => (t.getD i ("", "")).2

/-! ## The records as Lean data -/

/-- The line of the record module that opens its array: the module's one
definition, of the kind's name, an array of one tuple of strings per line. -/
def Kind.header (k : Kind) : String :=
  s!"def {k.name} : Array ({" × ".intercalate (List.replicate k.fields "String")}) := #["

/-- A recorded line as the record module writes it: its fields, each a string
literal as `String.quote` writes it, in a tuple on a line of its own. -/
def entryOf (l : String) : String := "  (" ++ ", ".intercalate ((l.splitOn "\t").map String.quote) ++ ")"

/-- The hex digit's value. -/
def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- A string literal at the start of the characters, as Lean reads one of the
escapes `String.quote` writes (`\n`, `\t`, `\\`, `\"`, `\xHH`, and `\'`,
`\r`, `\uHHHH`), and the characters after it. -/
-- Partial: `go` consumes at least one character a call, so it ends within the
-- length of `cs`.
partial def unquote (cs : List Char) : Option (String × List Char) :=
  match cs with
  | '"' :: rest => go rest ""
  | _ => none
where
  go : List Char → String → Option (String × List Char)
    | '"' :: rest, acc => some (acc, rest)
    | '\\' :: c :: rest, acc => match c with
      | 'n' => go rest (acc.push '\n')
      | 't' => go rest (acc.push '\t')
      | 'r' => go rest (acc.push '\r')
      | '\\' => go rest (acc.push '\\')
      | '"' => go rest (acc.push '"')
      | '\'' => go rest (acc.push '\'')
      | 'x' => match rest with
        | a :: b :: more => do go more (acc.push (Char.ofNat ((← hexVal a) * 16 + (← hexVal b))))
        | _ => none
      | 'u' => match rest with
        | a :: b :: c :: d :: more => do
          go more (acc.push (Char.ofNat ((((← hexVal a) * 16 + (← hexVal b)) * 16 + (← hexVal c)) * 16 + (← hexVal d))))
        | _ => none
      | _ => none
    | c :: rest, acc => if c == '\\' then none else go rest (acc.push c)
    | [], _ => none

/-- The recorded line an entry line of the record module holds, if it is one as
`entryOf` writes it, of the kind's number of fields. -/
def lineOfEntry (k : Kind) (e : String) : Option String := do
  let rest ← dropPrefix? "  (" e
  let rec fields (cs : List Char) (fuel : Nat) : Option (List String) :=
    match fuel with
    | 0 => none
    | fuel + 1 => do
      let (s, after) ← unquote cs
      match after with
      | [')'] => some [s]
      | ',' :: ' ' :: more => (s :: ·) <$> fields more fuel
      | _ => none
  let fs ← fields rest (k.fields + 1)
  guard (fs.length == k.fields)
  let line := "\t".intercalate fs
  guard (entryOf line == e)
  return line

/-- The recorded lines a record module holds, as text, a line each, or what
keeps it from being read: the lines from its `Kind.header` to the line `]`, each
an entry as `entryOf` writes it, the last with no comma after it. The rest of
the module, its doc comments, is not read. -/
def Kind.parse (k : Kind) (src : String) : Except String String := do
  let ls := linesOf src
  let some i := ls.findIdx? (· == k.header) | throw s!"no line '{k.header}'"
  let body := ls.drop (i + 1)
  let entries := body.takeWhile (· != "]")
  if entries.length == body.length then throw s!"no line ']' after '{k.header}'"
  let mut out := ""
  for (e, j) in entries.zipIdx do
    let last := j + 1 == entries.length
    let core := if last then some e else if e.endsWith "," then some (String.ofList e.toList.dropLast) else none
    match core.bind (lineOfEntry k) with
    | some l => out := out ++ l ++ "\n"
    | none => throw s!"line {i + j + 2} is no record as the check writes one: {e}"
  let keys := (linesOf out).map keyOf
  if keys.eraseDups.length != keys.length then throw "duplicate record name"
  return out

/-- What each record module says of its lines. -/
def Kind.says (c : Config) : Kind → String
  | .statements => "each proof's statement as Lean prints it: its name,\nprivate ones as `private NAME` and axioms as `axiom NAME`, and its type, on\none line"
  | .definitions => s!"each definition the semantic roots\n(`{c.rootsPath}`) reach, transitively: its name, the\nfingerprint of its meaning and its module"

/-- The record module of the kind holding the recorded lines `text`, as the
check writes it with `update`. -/
def Kind.render (c : Config) (k : Kind) (text : String) : String :=
  let entries := (linesOf text).map entryOf
  s!"/-!\n# The recorded {k.name} of {c.project}'s proofs\n\nOne tuple per line: {k.says c}.\n\n" ++
  "Written by the guarantee ledger's check (lean-ledger) with `--update`, from\n" ++
  "what the proofs are today, never by hand: a change of a line is the owner's\n" ++
  "decision, in a commit of their own. The check reads this module as text\n" ++
  "(`Ledger.Kind.parse`): the lines from the definition to `]`, each in the\n" ++
  s!"form written here.\n-/\n\nnamespace {c.namespace}.Recorded\n\n" ++
  -- An array literal is elaborated as nested terms, one level per line or so.
  "set_option maxRecDepth 100000 in\n" ++
  s!"/-- The recorded {k.name}, sorted. -/\n{k.header}\n" ++
  String.join (entries.zipIdx.map fun (e, j) => e ++ (if j + 1 == entries.length then "\n" else ",\n")) ++
  s!"]\n\nend {c.namespace}.Recorded\n"

/-! ## Comparing the recorded lines with today's -/

/-- Each difference between the recorded lines and today's, both
`NAME<TAB>STATEMENT` (definitions `NAME<TAB>FINGERPRINT<TAB>MODULE`, the
module compared with it): `changed`, with what it was and is, in order of keys;
`renamed`, a recorded name gone and a new one with the same statement, the
gone names in order each paired with the first such new one unpaired, unless
`rename` is false; `missing`; `new`. -/
def compareLines (recorded now : String) (rename : Bool := true) : List String := Id.run do
  let was := table recorded
  let nw := table now
  let mut out := #[]
  for (k, v) in was do
    if let some v' := lookup nw k then
      if v != v' then out := out ++ #[s!"changed {k}", s!"  was: {v}", s!"  now: {v'}"]
  let gone := was.filter fun (k, _) => (lookup nw k).isNone
  let mut added := nw.filter fun (k, _) => (lookup was k).isNone
  let mut missing := #[]
  for (g, v) in gone do
    let pairing := if rename then added.findIdx? fun (_, v') => v' == v else none
    match pairing with
    | some j =>
      out := out.push s!"renamed {g} -> {(added.getD j ("", "")).1}"
      added := added.eraseIdx! j
    | none => missing := missing.push s!"missing {g}"
  return (out ++ missing ++ added.map fun p => s!"new {p.1}").toList

/-! ## The proofs' words -/

/-- Each recorded proof with no docstring today, by name, sorted: `docs` is
what the printer prints with `--docs`, `NAME<TAB>DOC`, the docstring on one
line, an empty or blank field for none. -/
def undocumented (statements docs : String) : List String :=
  let documented := sortedSet ((linesOf docs).filter (fun l =>
    !(((l.splitOn "\t").drop 1).all fun f => f.all Char.isWhitespace)) |>.map keyOf)
  (sortedSet ((linesOf statements).map keyOf)).toList.eraseDups.filter (!mem documented ·)

/-! ## The axioms -/

/-- The axioms of an axioms line's second field. -/
def axiomsOf (field2 : String) : List String := if field2.isEmpty then [] else field2.splitOn ", "

/-- The axioms every proof may rest on: Lean's own, which its core library uses. -/
def standardAxioms : List String := ["propext", "Quot.sound", "Classical.choice"]

/-- Each axiom a proof rests on that it may not, as `NAME: AXIOM`: `axioms` is
what the printer prints with `--axioms`, `NAME<TAB>AXIOMS`; `granted` the
further axioms named proofs may rest on, (proof, axiom). `sorryAx` is never
granted. -/
def axiomFaults (axioms : String) (granted : List (String × String)) : List String :=
  (linesOf axioms).flatMap fun l =>
    let name := field l 1
    (axiomsOf (field l 2)).filterMap fun a =>
      if a != "sorryAx" && (standardAxioms.contains a || granted.contains (name, a)) then none
      else some s!"{name}: {a}"

/-! ## The roots -/

/-- Each predicate or instance a statement names that the roots do not list,
sorted, once: `candidates` is what the printer prints with `--roots`, a name a
line. -/
def unlisted (candidates : String) (roots : List String) : List String :=
  (sortedSet ((linesOf candidates).filter (!roots.contains ·))).toList.eraseDups

/-! ## The verdict -/

/-- One check's result: its name, and on a failure what it found, a line each. -/
structure Check where
  name : String
  ok : Bool
  detail : List String := []
  deriving Repr

/-- What the check reads. -/
structure Input where
  /-- The project's configuration, for the paths the checks name. -/
  config : Config
  /-- Each record module in the work tree, none where there is none. -/
  recorded : Kind → Option String
  /-- What the printer prints today, by kind. -/
  printed : Kind → String
  /-- What the printer prints with `--axioms` today. -/
  axioms : String
  /-- What the printer prints with `--docs` today. -/
  docs : String
  /-- What the printer prints with `--roots` today. -/
  candidates : String
  /-- The roots (`Roots.lean`). -/
  roots : List String
  /-- The axioms granted to named proofs (`Roots.lean`). -/
  granted : List (String × String)

def countLines (s : String) : Nat := (linesOf s).length

/-- How a recorded line is changed once the owner decided it. -/
def updateHow : String :=
  "record additions with `--update`; an integration that checks them against its base may accept them; changes or removals need the owner"

/-- Why a recorded line needs the owner, said after a failed comparison. -/
def Kind.decision : Kind → String
  | .statements => s!"     A statement is the owner's decision: {updateHow}."
  | .definitions => s!"     A definition a semantic root reaches is the owner's decision as a statement is: {updateHow}."

def Kind.checkName (c : Config) (k : Kind) : String := match k with
  | .statements => s!"every proof's statement is the one recorded in {k.path c}"
  | .definitions => s!"every definition the roots reach means what {k.path c} records"

/-- The comparison of a record module with today's lines. -/
def compareCheck (i : Input) (k : Kind) : Check :=
  let now := i.printed k
  let path := k.path i.config
  let diff := match (i.recorded k).map k.parse with
    | some (.ok r) => compareLines r now
    | some (.error e) => [s!"{path} does not read: {e}"]
    | none => [s!"no {path}"]
  if diff.isEmpty then { name := s!"{k.checkName i.config} ({countLines now})", ok := true }
  else { name := k.checkName i.config, ok := false, detail := diff ++ [k.decision] }

/-- The checks of today's proofs that need no record, which `update` also
requires to pass before it records anything. Each fails when

- a statement names a predicate or instance the roots do not list (`unlisted`);
- a proof rests on an axiom it may not, `sorryAx` among them (`axiomFaults`);
- a proof has no docstring (`undocumented`), today's proofs, so that a new
  one is named before it is recorded. -/
def rules (i : Input) : List Check :=
  let missing := unlisted i.candidates i.roots
  let rootsCheck : Check := { name := s!"every predicate and instance a statement names is a root in {i.config.rootsPath}",
                              ok := missing.isEmpty, detail := missing.map (s!"not a root: {·}") }
  let faults := axiomFaults i.axioms i.granted
  let axiomsCheck : Check := { name := s!"every proof rests only on {", ".intercalate standardAxioms} and the axioms granted it, never sorryAx",
                               ok := faults.isEmpty, detail := faults }
  let bare := undocumented (i.printed .statements) i.docs
  let docsCheck : Check := { name := "every proof says in its docstring what it guarantees", ok := bare.isEmpty,
                             detail := bare.map fun k => s!"no docstring on {k}" }
  [rootsCheck, axiomsCheck, docsCheck]

/-- Every check of the ledger, in the order printed (the rules of `How the
ledger is kept`, above): each statement, and each recorded definition's
fingerprint and module, is the recorded one, none missing and none
unrecorded (`compareCheck`; a record module missing or not in the form
`update` writes fails too), and the `rules`. -/
def verdict (i : Input) : List Check :=
  Kind.all.map (compareCheck i) ++ rules i

end Ledger
