import Lean
open Lean Meta

/-!
The guarantee ledger's printer (lean-ledger, `Ledger/Verdict.lean`): prints
the statement of every proof of the modules named, one line per proof,
`NAME<TAB>STATEMENT`, sorted, where STATEMENT is its type as Lean prints it
with the options below, its line breaks made spaces. Run by the interpreter
in the consumer's Lake environment, never built into a program; the library
holds this file's text (`Ledger.printerSource`) and writes it out to run it,
so the printer a check runs is the one of the checker's own build, never a
copy in the checkout it checks:

    lake env lean --run Printer.lean MODE [--own P]... [--guard P]... [--lib DIR] MODULE... [-- ROOT...]

MODULE... are the modules looked at, every one of them, so that a module no
executable imports is read too. `--own P` names a module prefix the project
owns, `--guard P` one whose definitions `--definitions` fingerprints (each
repeated as needed). With `--lib DIR`, every module of an owned prefix that
the environment holds must be read from an `.olean` under DIR, the checkout's
own build, so that a module found first on another search path or shipped by
a dependency package under an owned name fails the printing.

A proof is a declaration of those modules whose type is a proposition,
written in its sources (it has a declaration range, and its name, a private
one's as written, is no internal detail): a theorem, a field of a structure
in `Prop`, or a definition whose value is a proof. A private proof is printed
with `private ` before its name, an axiom with `axiom `, so that making a
proof private or adding an axiom fails the check. MODE is one of
`--statements`, `--roots` (a name a line, each predicate, a definition whose
type ends in `Prop` or `Bool`, and instance of the owned modules a proof's
statement names), `--definitions` (as `NAME<TAB>FINGERPRINT<TAB>MODULE`,
every constant of the guarded modules the roots after `--` reach,
transitively, the roots too; a root the modules do not hold fails it),
`--axioms` (as `NAME<TAB>AXIOMS`, the axioms each proof rests on, as `#print
axioms` finds them, sorted and joined by `, `), `--docs` (as `NAME<TAB>DOC`,
each proof's docstring on one line), `--all` (all five, each line after its
mode and a tab) and `--inventory` (the name of every constant of the
environment). Taken from rr2's `Rr2/Guarantees/Print.lean`, its module names
made arguments.
-/

/-- Fixed here, not left to defaults, so that a statement prints the same in
every run and hides no change of names. Universes are not printed in the
statement (`Eq.{1} a b` would lose its `=`): a proof's own universe parameters
follow its name, as `#check` prints them, and the levels inside follow from the
types the statement shows. Nothing is cut short: no step limit, deep terms and
a structure instance's default fields shown. What no option shows is an argument
left out because it has its default value (`f x` for `f x none` where the
last argument defaults to `none`): the default is part of the definition's type, which
`--definitions` guards when a root reaches it. -/
def ppOptions : Options :=
  ({} : Options) |>.setBool `pp.fullNames true |>.insert `pp.maxSteps (.ofNat 100000000)
    |>.setBool `pp.deepTerms true |>.setBool `pp.structureInstances.defaults true

/-- The text on one line: each line break and the indentation after it become
one space. A string literal prints its line breaks escaped, so none is touched. -/
def oneLine (s : String) : String :=
  " ".intercalate (s.splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty))

/-- Whether the module `m` is one of the prefixes `ps` or below one. -/
def under (ps : List Name) (m : Name) : Bool := ps.any (·.isPrefixOf m)

/-- The expression with every proof in it made one constant, so that any proof of
the same proposition hashes the same: a proof changes no meaning. -/
def eraseProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    if !e.hasLooseBVars && (← Meta.isProof e) then return .done (.const `proof []) else return .continue)

/-- A 64-bit hash of the expression's structure: its constants and literals,
universe levels and binder annotations, not its binder names or metadata. Lean's
own `Expr.hash` keeps 32 bits; this one is kept per subterm, as terms share. -/
partial def hashExpr (e : Expr) : StateM (Std.HashMap ExprStructEq UInt64) UInt64 := do
  if let some h := (← get)[(⟨e⟩ : ExprStructEq)]? then return h
  let level (l : Level) : UInt64 := hash (toString l)
  let binder : BinderInfo → UInt64
    | .default => 1 | .implicit => 2 | .strictImplicit => 3 | .instImplicit => 4
  let h ← match e with
    | .bvar i => pure (mixHash 7 (hash i))
    | .fvar _ | .mvar _ => pure 13 -- not in a declaration's type or value
    | .sort l => pure (mixHash 11 (level l))
    | .const n ls => pure (mixHash 5 (mixHash (hash n) (hash (ls.map level))))
    | .app f a => pure (mixHash 17 (mixHash (← hashExpr f) (← hashExpr a)))
    | .lam _ t b bi => pure (mixHash 19 (mixHash (binder bi) (mixHash (← hashExpr t) (← hashExpr b))))
    | .forallE _ t b bi => pure (mixHash 23 (mixHash (binder bi) (mixHash (← hashExpr t) (← hashExpr b))))
    | .letE _ t v b nd => pure (mixHash 29 (mixHash (hash nd) (mixHash (← hashExpr t) (mixHash (← hashExpr v) (← hashExpr b)))))
    | .lit (.natVal n) => pure (mixHash 31 (hash n))
    | .lit (.strVal s) => pure (mixHash 37 (hash s))
    | .mdata _ b => hashExpr b
    | .proj s i b => pure (mixHash 41 (mixHash (hash s) (mixHash (hash i) (← hashExpr b))))
  modify (·.insert ⟨e⟩ h)
  return h

/-- What the constant `n` means, as a hash, and the constants that meaning names:
its kind and universe parameters, in order, its type, a definition's value and safety, an
inductive type's parameters, indices and constructors, a constructor's place in
its type, and the code the compiler runs instead (`implemented_by`, `extern`),
never a theorem's proof. -/
def meaning (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM (UInt64 × Array Name) := do
  let ty ← eraseProofs ci.type
  let safety : DefinitionSafety → UInt64 | .safe => 1 | .unsafe => 2 | .partial => 3
  let (val, shape, more) ← match ci with
    | .defnInfo d => pure (some (← eraseProofs d.value), [1, safety d.safety], #[])
    | .opaqueInfo d => pure (some (← eraseProofs d.value), [2, hash d.isUnsafe], #[])
    | .inductInfo d => pure (none, [3, hash d.numParams, hash d.numIndices, hash d.isUnsafe, hash d.ctors], d.ctors.toArray)
    | .ctorInfo d => pure (none, [4, hash d.induct, hash d.cidx, hash d.numParams, hash d.numFields], #[d.induct])
    | .recInfo d => pure (none, [5, hash d.numParams, hash d.numIndices, hash d.numMotives, hash d.numMinors, hash d.k], #[])
    | .thmInfo _ => pure (none, [6], #[])
    | .axiomInfo d => pure (none, [7, hash d.isUnsafe], #[])
    | .quotInfo _ => pure (none, [8], #[])
  let impl := Compiler.implementedByAttr.getParam? env n
  let run : List UInt64 := [hash impl, hash (getExternAttrData? env n)]
  let hashes := (do
    let t ← hashExpr ty
    let v ← match val with | some v => hashExpr v | none => pure 0
    return [t, v]).run' {}
  let h := (shape ++ [hash ci.levelParams] ++ hashes ++ run).foldl mixHash 0
  let names := ty.getUsedConstants ++ (val.map (·.getUsedConstants) |>.getD #[]) ++ more ++ impl.toArray
  return (h, names)

/-- How a constant is printed: its name, a private one's as `private NAME`. -/
def printedName (n : Name) : String := (if isPrivateName n then "private " else "") ++ toString (privateToUserName n)

/-- The hash as 16 hex digits. -/
def hexOf (x : UInt64) : String :=
  let d := Nat.toDigits 16 x.toNat
  String.ofList (List.replicate (16 - d.length) '0' ++ d)

/-- What each mode prints. -/
def modes : List String := ["statements", "definitions", "axioms", "docs", "roots"]

unsafe def main (args : List String) : IO UInt32 := do
  let usage := "usage: lake env lean --run Printer.lean MODE [--own P]... [--guard P]... [--lib DIR] MODULE... [-- ROOT...]"
  let (wanted, args) ← match args with
    | "--all" :: rest => pure (modes, rest)
    | "--statements" :: rest => pure (["statements"], rest)
    | "--definitions" :: rest => pure (["definitions"], rest)
    | "--axioms" :: rest => pure (["axioms"], rest)
    | "--docs" :: rest => pure (["docs"], rest)
    | "--roots" :: rest => pure (["roots"], rest)
    | "--inventory" :: rest => pure (["inventory"], rest)
    | _ => IO.eprintln usage; return 2
  let mut rest := args
  let mut owns : List Name := []
  let mut guards : List Name := []
  let mut lib : Option System.FilePath := none
  for _ in [:args.length] do
    match rest with
    | "--own" :: p :: more => owns := owns ++ [p.toName]; rest := more
    | "--guard" :: p :: more => guards := guards ++ [p.toName]; rest := more
    | "--lib" :: d :: more => lib := some d; rest := more
    | _ => break
  let (args, rootNames) := (rest.takeWhile (· != "--"), (rest.dropWhile (· != "--")).drop 1)
  let modules@(_ :: _) := args
    | IO.eprintln usage; return 2
  let sysroot ← findSysroot
  initSearchPath sysroot
  -- Notation (`∀`, `=`, `<`) is registered by initializers, which run only so.
  enableInitializersExecution
  let mods := modules.map String.toName
  let env ← importModules (mods.map ({ module := · })).toArray {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<guarantees>", fileMap := default, options := ppOptions, maxHeartbeats := 0 }
  let mut out : Std.HashMap String (Array String) := {}
  -- The map's reference to the array is removed before the push, allowing
  -- `push` to extend it in place when the accumulator and the array are
  -- unshared, as here, instead of copying it once per line (item spd6ox).
  let add (out : Std.HashMap String (Array String)) (mode line : String) :=
    let lines := out.getD mode #[]
    (out.erase mode).insert mode (lines.push line)
  let moduleOf (m : Name) : Option Name := (env.getModuleIdxFor? m).map (env.header.moduleNames[·.toNat]!)
  -- Every module of an owned prefix is read from the checkout's own build.
  if let some dir := lib then
    let built ← IO.FS.realPath dir
    for m in env.header.moduleNames do
      unless under owns m do continue
      let olean ← IO.FS.realPath (← findOLean m)
      unless olean.toString.startsWith (built.toString ++ "/") do
        IO.eprintln s!"the owned module {m} is read from {olean}, not from the checkout's build {built}"; return 1
  for (n, ci) in env.constants.toList do
    if wanted.contains "inventory" then out := add out "inventory" (printedName n)
    let some idx := env.getModuleIdxFor? n | continue
    unless mods.contains env.header.moduleNames[idx.toNat]! do continue
    let user := privateToUserName n
    if (declRangeExt.find? env n).isNone || user.isInternalDetail then continue
    let isAxiom := ci matches .axiomInfo _
    let isProof ← match ci with
      | .thmInfo _ | .axiomInfo _ => pure true
      | .defnInfo _ | .opaqueInfo _ =>
        Prod.fst <$> (MetaM.run' (isProp ci.type)).toIO ctx { env }
      | _ => pure false
    unless isProof do continue
    if wanted.contains "roots" then
      for c in ci.type.getUsedConstants do
        unless (moduleOf c).any (under owns) do continue
        let some cc := env.find? c | continue
        if cc matches .ctorInfo _ then continue
        -- Through reducible aliases too (`abbrev Pred α := α → Prop`); a
        -- Bool-valued function is a predicate too (`Phase.afterExit`).
        let pred ← Prod.fst <$> (MetaM.run' (forallTelescopeReducing cc.type fun _ b => do
          let b ← whnf b
          return b.isProp || b.isConstOf ``Bool)).toIO ctx { env }
        if pred || isInstanceCore env c then out := add out "roots" (printedName c)
    let levels := if ci.levelParams.isEmpty then "" else s!".\{{", ".intercalate (ci.levelParams.map toString)}}"
    let kind := (if isPrivateName n then "private " else "") ++ (if isAxiom then "axiom " else "")
    let name := kind ++ toString user ++ levels
    if wanted.contains "axioms" then
      let (axioms, _) ← (collectAxioms n : CoreM _).toIO ctx { env }
      let axioms := axioms.map toString |>.qsort (· < ·)
      out := add out "axioms" s!"{name}\t{", ".intercalate axioms.toList}"
    if wanted.contains "docs" then
      out := add out "docs" s!"{name}\t{oneLine ((← findDocString? env n).getD "")}"
    if wanted.contains "statements" then
      let (fmt, _) ← (ppExpr ci.type).toIO ctx { env }
      out := add out "statements" s!"{name}\t{oneLine (fmt.pretty 1000000)}"
  if wanted.contains "definitions" then
    -- Each root by the name it is printed by; a private one among the
    -- constants of the owned modules, where two may hold one of that name: a
    -- root that names two fails, as it would guard only one.
    let mut privates : Std.HashMap String (List Name) := {}
    if rootNames.any (·.startsWith "private ") then
      for (n, _) in env.constants.toList do
        if isPrivateName n && (moduleOf n).any (under owns) then
          privates := privates.insert (printedName n) (n :: privates.getD (printedName n) [])
    let mut roots : Array Name := #[]
    for r in rootNames do
      let found := if r.startsWith "private " then privates.getD r [] else
        let n := r.toName
        if env.contains n then [n] else []
      match found with
      | [n] =>
        -- Inventory keys use this spelling too. In particular, a private
        -- declaration's raw internal name must not alias its public key.
        if printedName n != r then
          IO.eprintln s!"root {r} is not its canonical name {printedName n}"; return 1
        match env.find? n with
        | some (.defnInfo _) | some (.opaqueInfo _) => roots := roots.push n
        | _ => IO.eprintln s!"root {r} is not a definition"; return 1
      | [] => IO.eprintln s!"no root {r} in the modules"; return 1
      | ns => IO.eprintln s!"the root {r} names {ns.length} constants, of the modules {ns.map moduleOf}"; return 1
    let mut guardedMods : NameSet := {}
    for m in env.header.moduleNames do
      if under guards m then guardedMods := guardedMods.insert m
    let mut seen : NameSet := {}
    let mut todo := roots
    while todo.size > 0 do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      let ((fp, names), _) ← (MetaM.run' (meaning env n ci)).toIO ctx { env }
      todo := todo ++ names.filter fun m => !seen.contains m && (moduleOf m).any guardedMods.contains
      let module := (moduleOf n).map toString |>.getD "?"
      out := add out "definitions" s!"{printedName n}\t{hexOf fp}\t{module}"
  -- With `--all`, each line after its mode and a tab, mode by mode.
  for m in wanted do
    -- Sorted, so a repeated line follows its first copy: skipping a line
    -- equal to the one before is the dedupe, in linear time (item spd6ox).
    let sorted := (out.getD m #[]).qsort (· < ·)
    for h : i in [:sorted.size] do
      let l := sorted[i]
      if i > 0 && sorted[i - 1]! == l then continue
      IO.println (if wanted.length > 1 then s!"{m}\t{l}" else l)
  return 0
