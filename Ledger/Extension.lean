import Ledger.Verdict

/-! Inert reading of the roots and the additive integration rule. No
candidate Lean code is evaluated to obtain roots or granted axioms. -/
namespace Ledger

/-- The only data a roots module may declare. -/
structure RootData where
  roots : List String
  granted : List (String × String)
  deriving BEq, Repr

/-- Tokens for the restricted roots module. Strings remain quoted, so a string
cannot supply punctuation or a command. Comments nest as in Lean. -/
partial def rootTokens (cs : List Char) : Except String (List String) := do
  match cs with
  | [] => return []
  | '-' :: '-' :: rest => rootTokens (rest.dropWhile (· != '\n'))
  | '/' :: '-' :: rest => rootTokens (← comment rest 1)
  | '"' :: _ =>
    let some (s, rest) := unquote cs | throw "invalid string in roots"
    return s.quote :: (← rootTokens rest)
  | c :: rest =>
    if c.isWhitespace then rootTokens rest
    else if c.isAlphanum || c == '_' || c == '.' then
      let word := cs.takeWhile fun c => c.isAlphanum || c == '_' || c == '.'
      return String.ofList word :: (← rootTokens (cs.drop word.length))
    else return String.singleton c :: (← rootTokens rest)
where
  comment : List Char → Nat → Except String (List Char)
    | [], _ => .error "unclosed roots comment"
    | '/' :: '-' :: rest, n => comment rest (n + 1)
    | '-' :: '/' :: rest, 1 => .ok rest
    | '-' :: '/' :: rest, n + 2 => comment rest (n + 1)
    | _ :: rest, n => comment rest n

def takeTokens (want : List String) (ts : List String) : Except String (List String) :=
  if want.isPrefixOf ts then .ok (ts.drop want.length) else .error s!"expected {want} in roots"

def rootString (s : String) : Except String String := do
  let some (v, []) := unquote s.toList | throw "expected a string literal in roots"
  if v.isEmpty || v.any (fun c => c == '\t' || c == '\n' || c == '\r') then
    throw "empty or multiline root name"
  return v

/-- Read literal list entries, returning the tokens after the closing bracket. -/
def rootList (ts : List String) (pair : Bool) : Except String (List (List String) × List String) := do
  let rec go (ts : List String) (fuel : Nat) : Except String (List (List String) × List String) := do
    match fuel, ts with
    | _, "]" :: rest => return ([], rest)
    | 0, _ => throw "unclosed roots list"
    | n + 1, _ =>
      let (entry, rest) ← if pair then do
        let ts ← takeTokens ["("] ts
        let a :: ts := ts | throw "missing proof"
        let ts ← takeTokens [","] ts
        let b :: ts := ts | throw "missing axiom"
        let ts ← takeTokens [")"] ts
        pure ([← rootString a, ← rootString b], ts)
      else do
        let a :: ts := ts | throw "missing root"
        pure ([← rootString a], ts)
      match rest with
      | "]" :: more => return ([entry], more)
      | "," :: more =>
        let (entries, more) ← go more n
        return (entry :: entries, more)
      | _ => throw "expected comma or closing bracket in roots"
  go ts ts.length

/-- Accept only the complete literal roots module, in the namespace
`NS.Roots` where `NS` is the ledger's (`Config.namespace`), with no imports,
commands, attributes or additional definitions. Formatting and comments
carry no authority. -/
def parseRoots (c : Config) (src : String) : Except String RootData := do
  let ns := s!"{c.namespace}.Roots"
  let ts ← rootTokens src.toList
  let ts ← takeTokens ["namespace", ns, "def", "roots", ":", "List", "String", ":", "=", "["] ts
  let (rs, ts) ← rootList ts false
  let ts ← takeTokens ["def", "granted", ":", "List", "(", "String", "×", "String", ")", ":", "=", "["] ts
  let (gs, ts) ← rootList ts true
  let ts ← takeTokens ["end", ns] ts
  unless ts.isEmpty do throw "extra commands in roots"
  let roots := rs.map (·.getD 0 "")
  let granted := gs.map fun g => (g.getD 0 "", g.getD 1 "")
  if roots.eraseDups.length != roots.length || granted.eraseDups.length != granted.length then
    throw "duplicate roots or grants"
  return { roots, granted }

/-- Preserve every base record by name and value. Parsing rejects duplicate
keys; comparison is semantic, not a comparison of source lines. -/
def recordExtension (c : Config) (k : Kind) (base candidate : String) : Except String Unit := do
  let was ← k.parse base
  let now ← k.parse candidate
  unless k.render c now == candidate do throw s!"{k.path c} is not a data-only record module as --update writes it"
  let nw := table now
  for (key, value) in table was do
    if lookup nw key != some value then throw s!"changed or removed {k.name} record {key}"

/-- Visibility is not new definition identity: making an old private helper
public (or the reverse) cannot authorize it as an agent-added root. -/
def rootIdentity (name : String) : String :=
  match dropPrefix? "private " name with
  | some cs => String.ofList cs
  | none => name

/-- An agent-added root must belong to a module scanned from this checkout.
An imported library definition may have existed outside the base environment;
absence from that environment alone cannot establish it is new on the branch.
`definitions` is the exact-check-validated candidate fingerprint output. -/
def rootOrigins (base candidate : RootData) (definitions : String) (modules : List String) : Except String Unit := do
  let origins := tableBy keyOf (fun l => field l 3) (linesOf definitions)
  for r in candidate.roots do
    unless base.roots.contains r do
      let some m := lookup origins r | throw s!"new root {r} has no recorded definition"
      unless modules.contains m do
        throw s!"new root {r} is from {m}, not a module scanned from this checkout"

/-- A new root may not reclassify a definition already present at the base,
including one whose visibility changes. `existing` inventories the entire
base environment; `rootOrigins` separately excludes newly imported libraries. -/
def rootExtension (base candidate : RootData) (existing : List String) : Except String Unit := do
  unless base.granted.all candidate.granted.contains && candidate.granted.all base.granted.contains do
    throw "changed granted axioms"
  unless base.roots.all candidate.roots.contains do throw "removed semantic root"
  let identities := sortedSet (existing.map rootIdentity)
  for r in candidate.roots do
    if !base.roots.contains r && mem identities (rootIdentity r) then
      throw s!"new root {r} names a definition already present at the integration base"

/-- Only the ledger's three inert data files may be extended by a run; any
other path in its directory, a new one included, is the owner's. -/
def extensiblePath (c : Config) (path : String) : Bool := c.dataPaths.contains path

end Ledger
