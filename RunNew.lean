import Density.Checks
open Density.Exact
def main : IO Unit := do
  let mut count := 0
  for (d,xs) in Density.Cert.table do
    let mut a := (1/2:ℚ)
    for (b,w) in xs do
      unless cell d a b w do throw (IO.userError s!"failed cell d={d}, [{a},{b}]")
      a := b
      count := count + 1
    unless checked d && radiusCheck d do throw (IO.userError s!"failed column d={d}")
    IO.println s!"d={d}, {xs.length} cells and radius OK"
  unless count == 234 do throw (IO.userError "unexpected table length")
