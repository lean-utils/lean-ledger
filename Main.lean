import Ledger

/-!
# The program `ledger`

    ledger [--project NAME] --source DIR... [--own PREFIX]... [--guard PREFIX]... [--ledger DIR] ROOT [--update]

The ledger's command line (`Ledger.cli`) with its configuration from options
(`Ledger.configOf`).
-/

def main (args : List String) : IO UInt32 := do
  match Ledger.configOf args with
  | .error e => IO.eprintln s!"ledger: {e}"; return 2
  | .ok (c, rest) => Ledger.cli c rest
