import FrameFour
open Lean Meta
run_cmd do
  let old ← getConstInfo `Grand.HodgeSignConclusion.Frame.orthogonal
  let new ← getConstInfo `Grand.HodgeSignConclusion.Frame.orthogonal_four
  Lean.Elab.Command.liftTermElabM do
    unless ← isDefEq old.type new.type do
      throwError "Frame interface mismatch"
    logInfo "Frame interface matches by definitional equality."
