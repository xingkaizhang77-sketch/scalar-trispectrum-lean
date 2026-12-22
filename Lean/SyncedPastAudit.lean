import MWZ.SyncedPastBridge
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
  let root := `MWZ.ScalarExchange.clock_signals
  let ds ← proofDeps env root
  let checks := [`MWZ.BDOrderBC.order_driven,`MWZ.BDOrderBC.order_seam,`MWZ.BDOrderBC.node_jump,
    `MWZ.BoundaryFlat.raw_eq,`MWZ.BoundaryFlat.linked,`MWZ.BDOrderBC.charged_reduction,
    `MWZ.BDOrderBC.mixed_reduction,
    `MWZ.SyncedPast.results,
    `MWZ.SyncedPast.predictions,
    `MWZ.SyncedPast.combine,
    `MWZ.SyncedPast.matches_read,
    `MWZ.SyncedPast.windows,
    `MWZ.SyncedPast.drawn_eq,
    `MWZ.SyncedPast.leaf_eq,
    `MWZ.SyncedPast.drive_eq,
    `MWZ.SyncedPast.current_eq,
    `MWZ.SyncedPast.Same.add,
    `MWZ.SyncedPast.Same.mul,
    `MWZ.SyncedPast.transfer,
    `MWZ.SyncedPast.reading,
    `MWZ.SyncedPast.pass,
    `MWZ.SyncedPast.contour_same,
    `MWZ.SyncedPast.via_extension,
    `MWZ.SyncedPast.Rate.vanish,
    `MWZ.SyncedPast.trigger,
    `MWZ.SyncedPast.Err.running,
    `MWZ.SyncedPast.Err.later,
    `MWZ.SyncedPast.Tracks.running,
    `MWZ.SyncedPast.Tracks.outer,
    `MWZ.SyncedPast.ordered_limit,
    `MWZ.SyncedPast.leaf,
    `MWZ.SyncedPast.soft,
    `MWZ.SyncedPast.driving,
    `MWZ.SyncedPast.current_tracks,
    `MWZ.SyncedPast.direct_same,
    `MWZ.SyncedPast.paired_same,
    `MWZ.SyncedPast.e_same,
    `MWZ.SyncedPast.g_same,
    `MWZ.SyncedPast.u_same,
    `MWZ.SyncedPast.current_same,
    `MWZ.SyncedPast.single_same,
    `MWZ.SyncedPast.squeezed_same,
    `MWZ.SyncedPast.Exact.cutAll,
    `MWZ.SyncedPast.Exact.endpoints_exact,
    `MWZ.SyncedPast.Exact.two,
    `MWZ.SyncedPast.Exact.three,
    `MWZ.SyncedPast.Exact.four,
    `MWZ.SyncedPast.exact_open,
    `MWZ.SyncedPast.exact_same_A,
    `MWZ.SyncedPast.side_same,
    `MWZ.SyncedPast.restored_same,
    `MWZ.SyncedPast.mixed_same,
    `MWZ.SyncedPast.collapsed_same,
    `MWZ.BDOrderBC.ordered_exact,`MWZ.BDOrderBC.contour_curve,`MWZ.LogPlane.deform_channel,`MWZ.CommonOrder.signals,`MWZ.CommonOrder.fixed,
    `MWZ.CommonOrder.two,`MWZ.CommonOrder.three,`MWZ.CommonOrder.same,
    `MWZ.CommonOrder.collapsed_eq,`MWZ.CommonOrder.single_eq,`MWZ.CommonOrder.squeezed_eq,
    `MWZ.CommonOrder.dimensional,`MWZ.CommonOrder.anchorC,`MWZ.CommonEnd.predictions,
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

#check MWZ.ScalarExchange.clock_signals
#check MWZ.SyncedPast.Matches.a
#check MWZ.SyncedPast.Matches.b
#check MWZ.SyncedPast.Matches.c
#check MWZ.SyncedPast.Combined.a
#check MWZ.SyncedPast.Combined.b
#check MWZ.SyncedPast.Combined.c
#print axioms MWZ.ScalarExchange.clock_signals
