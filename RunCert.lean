import Density.Certificate
open Density.Cert
def main : IO Unit := do
  for (d,xs) in table do
    let mut a : Rat := 1/2
    for (b,spec) in xs do
      unless cell d a b spec do throw (IO.userError s!"failure d={d}, [{a},{b}]")
      a := b
    unless a == 3 do throw (IO.userError "missing endpoint")
    IO.println s!"d={d}, {xs.length} cells OK"
  unless checkAll do throw (IO.userError "table check failed")
