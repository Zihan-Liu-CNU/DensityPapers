import Density.Certificate
/- Optional compiled evaluation. This is deliberately separate from the
   mathematical library because native_decide trusts the Lean compiler. -/
theorem table_checked : Density.Cert.checkAll = true := by native_decide
#print axioms table_checked
