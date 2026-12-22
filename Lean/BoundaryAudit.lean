import MWZ.CommonOrderReadings
import Lean.Util.CollectAxioms
open Lean Elab Command

/- Check proof terms, independently of dependencies carried by statement types.
   A theorem invoked through another theorem is followed recursively. -/
private def project (n : Name) : Bool :=
  [`Clock,`MWZ,`Shared].any (·.isPrefixOf (privateToUserName n))

private def proofDeps (env : Environment) (root : Name) : CommandElabM NameSet := do
  let mut stack := [root]
  let mut seen : NameSet := {}
  repeat
    let n :: more := stack | break
    stack := more
    if seen.contains n || !project n then continue
    seen := seen.insert n
    let some info := env.checked.get.find? n | throwError "Unknown declaration {n}"
    if info.isUnsafe then throwError "Unsafe declaration {n}"
    if let some v := info.value? true then stack := v.getUsedConstants.toList ++ stack
  return seen

set_option maxHeartbeats 60000000 in
run_cmd do
  let env ← getEnv
  let root := `MWZ.CommonOrder.results
  let ds ← proofDeps env root
  let checks := [`MWZ.CommonOrder.verify,`MWZ.CommonOrder.signals,`MWZ.CommonOrder.fixed,
    `MWZ.CommonOrder.two,`MWZ.CommonOrder.three,`MWZ.CommonOrder.same,
    `MWZ.CommonOrder.collapsed_eq,`MWZ.CommonOrder.single_eq,`MWZ.CommonOrder.squeezed_eq,
    `MWZ.CommonOrder.dimensional,`MWZ.CommonOrder.anchorC,`MWZ.CommonEnd.results,
    `MWZ.CommonEnd.main,`MWZ.CommonEnd.margin,`MWZ.CommonA.match_at,
    `MWZ.CommonEnd.appendixA,`MWZ.CommonEnd.appendixB,`MWZ.CommonEnd.appendixC,
    `MWZ.CommonEnd.verify,`MWZ.CommonEnd.third,`MWZ.CommonEnd.single,
    `MWZ.CommonEnd.branchB,`MWZ.CommonEnd.branchC,`MWZ.CommonEnd.coincide,
    `MWZ.CommonRay.verified,`MWZ.CommonA.full,`MWZ.CommonA.mixed_line,`MWZ.CommonA.joint,
    `MWZ.CommonTransport.curveB,`MWZ.CommonTransport.curveC,`MWZ.CommonTransport.combine3,
    `MWZ.CommonTransport.combine4,`MWZ.CommonTransport.all_loss,`MWZ.CommonOuter.product,
    `MWZ.CommonBC.centered_eq,`MWZ.CommonBC.wickB,`MWZ.CommonBC.wickC,
    `MWZ.CommonOuter.offB,`MWZ.CommonOuter.offC,`MWZ.CommonSurface.verify,
    `MWZ.BoundaryFlat.reduce,`MWZ.BoundaryAgreement.physicalA,`MWZ.BoundaryAgreement.verify,
    `MWZ.Orders.complete,`MWZ.Orders.Proven.linked,`MWZ.General.verify,`MWZ.Central.asymptotic]
  for n in checks do
    unless ds.contains n do throwError "Missing proof dependency: {n}"
  for ax in ← collectAxioms root do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "{root} uses {ax}"
  logInfo m!"Proof-body traversal reached {ds.toList.length} project declarations. Checked {checks.length} mandatory dependencies."

#check MWZ.CommonOrder.results
#check MWZ.CommonOrder.Signals.a
#check MWZ.CommonOrder.Signals.b
#check MWZ.CommonOrder.Signals.dimensionalB
#check MWZ.CommonOrder.Signals.c
#check MWZ.CommonOrder.Signals.centralC
#print axioms MWZ.CommonOrder.results
#check MWZ.CommonEnd.results
#check MWZ.CommonEnd.Margin.physical
#check MWZ.CommonEnd.Predictions.a
#check MWZ.CommonEnd.Predictions.b
#check MWZ.CommonEnd.Predictions.c
#print axioms MWZ.CommonEnd.results
#check MWZ.CommonEnd.main
#check MWZ.CommonEnd.Verified.single
#check MWZ.CommonEnd.Verified.squeezed
#check MWZ.CommonEnd.Verified.collapsed
#check MWZ.CommonA.Common.atFixed
#check MWZ.CommonEnd.Fourth.fixed
#check MWZ.CommonEnd.Third.fixed
#check MWZ.CommonTransport.all_loss
#check MWZ.CommonOuter.product
#print axioms MWZ.CommonEnd.main
#print axioms MWZ.CommonEnd.single
#print axioms MWZ.CommonEnd.third
#print axioms MWZ.CommonA.full
#print axioms MWZ.CommonRay.verified
#print axioms MWZ.Orders.complete
