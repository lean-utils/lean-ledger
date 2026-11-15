import Ledger.Check

/-!
# The command line

    ledger ROOT [--update]

`cli` runs the ledger's check (`Ledger/Check.lean`) with the caller's
configuration on the checkout at ROOT and prints each check as `ok   NAME` or
`FAIL NAME`, with what a failure found below it, indented; it gives 1 when a
check failed. With `--update` it records today's statements and definitions
instead: the owner's step, in a commit of their own, once they decided a
change of the records. A consumer's own program calls `cli` with its fixed
configuration; the program `ledger` (`Main.lean`) takes it from options.
-/

namespace Ledger

def cli (c : Config) (args : List String) : IO UInt32 := do
  let (rootArg, update) ← match args with
    | [r] => pure (r, false)
    | [r, "--update"] => pure (r, true)
    | _ => IO.eprintln "usage: ROOT [--update]"; return 2
  let said (c : Check) : IO Unit := do
    IO.println s!"{if c.ok then "ok  " else "FAIL"} {c.name}"
    for l in c.detail do IO.println s!"     {l}"
  if update then
    match ← Ledger.update c rootArg with
    | .error cs => for c in cs do said c
                   return 1
    | .ok lines => for l in lines do IO.println l
    return 0
  let checks ← check c rootArg
  for c in checks do said c
  return if checks.all (·.ok) then 0 else 1

/-- The configuration the options give, and the arguments left: `--project
NAME` (default: the checkout's directory name), `--source DIR` (repeated, at
least one), `--own PREFIX` (repeated; default: each source directory as a
module name), `--guard PREFIX` (repeated; default: the owned prefixes),
`--ledger DIR` (default: `Guarantees` under the first source). -/
def configOf (args : List String) : Except String (Config × List String) := do
  let mut rest := args
  let mut project : Option String := none
  let mut sources : List String := []
  let mut owned : List String := []
  let mut guarded : List String := []
  let mut ledger : Option String := none
  for _ in [:args.length] do
    match rest with
    | "--project" :: v :: more => project := some v; rest := more
    | "--source" :: v :: more => sources := sources ++ [v]; rest := more
    | "--own" :: v :: more => owned := owned ++ [v]; rest := more
    | "--guard" :: v :: more => guarded := guarded ++ [v]; rest := more
    | "--ledger" :: v :: more => ledger := some v; rest := more
    | _ => break
  let some first := sources.head? | throw "no --source given"
  let owns := if owned.isEmpty then sources.map (·.replace "/" ".") else owned
  let rootName := (System.FilePath.mk (rest.headD ".")).fileName.getD "project"
  return ({ project := project.getD rootName, sources, owned := owns,
            guarded := if guarded.isEmpty then owns else guarded,
            ledgerDir := ledger.getD s!"{first}/Guarantees" }, rest)

end Ledger
