import Density.Grid
open Density.Grid
def main : IO Unit := do
  for m in [5:12] do
    let r := check m (mesh m)
    IO.println s!"{m}, {mesh m}, {r}"
    unless r do throw (IO.userError "not excluded")
