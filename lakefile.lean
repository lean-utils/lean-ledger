import Lake
open Lake DSL

-- A warning fails the build: fix the code it names, never turn a linter off.
package «lean-ledger» where
  testDriver := "tests"
  leanOptions := #[⟨`warningAsError, true⟩]

-- The library: the pure verdict and the additive rule (`Ledger.Verdict`,
-- `Ledger.Extension`), the check over git and Lake (`Ledger.Check`) and the
-- command line (`Ledger.Cli`). No dependency beyond Lean.
-- `Ledger.Check` holds `Printer.lean`'s text (`include_str`), which Lake
-- does not trace by itself: the library needs the file, so a change of it
-- rebuilds the library's modules.
input_file printerFile where
  path := "Printer.lean"
  text := true

@[default_target] lean_lib Ledger where
  globs := #[.andSubmodules `Ledger]
  needs := #[printerFile]

-- The printer, which the library holds as text and runs interpreted in the
-- checked checkout's Lake environment; built here only so that `lake build`
-- checks it.
@[default_target] lean_lib Printer where
  roots := #[`Printer]

@[default_target] lean_exe ledger where
  root := `Main

-- `lake test`: the pure rules on data, the printer on probe modules, and the
-- check, update and extension on throwaway Lake packages.
lean_exe tests where
  root := `Tests.Main
