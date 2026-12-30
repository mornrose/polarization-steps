import Polarization.Geometry.Four
/- Check definitional equality of the two types in the environment containing both proofs.
   This command checks only their types. The proof in Four is also tested separately
   after removing the old theorem and all its twelve-step machinery. -/
open Lean Meta in
run_cmd do
  let x ← getConstInfo `Grand.HodgeSignConclusion.orthogonal_of_steps
  let y ← getConstInfo `Grand.HodgeSignConclusion.Four.original_interface
  Lean.Elab.Command.liftTermElabM do
    unless ← isDefEq x.type y.type do
      throwError "Original interface differs"
    logInfo "Upstream and Four.original_interface have definitionally equal types."
