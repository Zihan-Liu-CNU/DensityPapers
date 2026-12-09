import Density.Checked
import Lean.Util.CollectAxioms

/- The original array evaluator is still exercised by RunCert.lean.
This separate theorem checks the table layout and the actual geometric inputs. -/
open Density

theorem table_verified :
    Cert.table.map Prod.fst = List.range' 4 8 ∧
    Cert.table.map (fun t => t.2.length) = [39,46,32,28,25,22,21,21] ∧
    (List.range' 4 8).all (fun d => Exact.checked d && Exact.radiusCheck d) = true := by
  refine ⟨?_, ?_, Exact.verified⟩ <;> decide +kernel

#print axioms table_verified
open Lean in
run_cmd do
  for a in (← collectAxioms `table_verified) do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected dependency {a} in table_verified"

-- A proposed colouring cannot hide an edge, omit a vertex, or ignore a loop.
example : Grid.Bits.run [2,1] 2 (.leaf [[0,1]]) = false := by decide +kernel
example : Grid.Bits.run [0,0] 2 (.leaf [[0]]) = false := by decide +kernel
example : Grid.Bits.run [1] 2 (.leaf [[0]]) = false := by decide +kernel

-- A candidate with a positive constant but a false polynomial identity fails.
example : IntPoly.valid 4 0 0 0 100 ⟨[1],1,1,[]⟩ = false := by decide +kernel
