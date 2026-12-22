import MWZ.GeneralRegression
import Lean.Util.CollectAxioms
open Lean Elab Command

private def deps (env : Environment) (start : List Name) : CommandElabM NameSet := do
  let mut stack := start
  let mut seen : NameSet := {}
  repeat
    let n :: more := stack | break
    stack := more
    if seen.contains n then continue
    let u := privateToUserName n
    unless [`Clock,`MWZ,`Shared].any (fun r => r.isPrefixOf u) do continue
    seen := seen.insert n
    let some info := env.checked.get.find? n | throwError "Unknown declaration {n}"
    if let .inductInfo i := info then stack := i.ctors ++ stack
    if let some v := info.value? true then stack := v.getUsedConstants.toList ++ stack
    stack := info.type.getUsedConstants.toList ++ stack
  return seen

set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (n, item) in env.constants do
    unless [`MWZ.GeneralB,`MWZ.GeneralScale,`MWZ.GeneralC,`MWZ.General,`MWZ.GeneralOrder,`MWZ.GeneralCarrier,`MWZ.GeneralDyson,
      `MWZ.GeneralSew,`MWZ.GeneralDiff,`MWZ.GeneralReal,`MWZ.Central,`MWZ.CentralMean,`MWZ.Selection,`MWZ.Exchange,`MWZ.ExchangeArm,
      `MWZ.ExchangeCarrier,`MWZ.ExchangeCharged,`MWZ.ExchangeGrade,`MWZ.ExchangeGradient,
      `MWZ.ExchangeMode,`MWZ.ExchangePinch,`MWZ.ExchangeSingle,`MWZ.ExchangeSurface,`MWZ.ExchangeSurfaceMix,
      `MWZ.ExchangeDiff,`MWZ.ExchangeReal,`MWZ.ExchangeLate,`MWZ.ExchangeAbel,
      `MWZ.ExchangeSqueezed,`MWZ.ExchangeDirect,`MWZ.ExchangeBox,`MWZ.ExchangeReference].any (fun r => r.isPrefixOf (privateToUserName n)) do continue
    if item.isUnsafe then throwError "Unsafe declaration {n}"
    for ax in ← collectAxioms n do
      unless [`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "{n} uses {ax}"
    count := count + 1
  logInfo m!"Checked {count} declarations across the central, selection and endpoint modules."
  let main ← deps env [`MWZ.General.main]
  logInfo m!"Main closure: {main.toList.length} project declarations."
  for a in [`MWZ.General.Protocol.path,`MWZ.General.Protocol.same,
      `MWZ.General.Protocol.reduced,`MWZ.General.Protocol.arm_live,`MWZ.General.uniform,`MWZ.General.transfer_all,`MWZ.GeneralC.uniform,`MWZ.GeneralC.point,
      `MWZ.GeneralOrder.reference,`MWZ.GeneralOrder.ordered_limit,`MWZ.GeneralOrder.moving,
      `MWZ.GeneralOrder.path_data,`MWZ.GeneralB.signal,`MWZ.GeneralB.Path.transfer,
      `MWZ.GeneralB.measured,`MWZ.GeneralB.Path.regular,`MWZ.GeneralB.Path.cyclic,
      `MWZ.GeneralB.Path.fourth_path,`MWZ.GeneralB.cyclic_eq,`MWZ.GeneralB.endpoints,
      `MWZ.General.Rotated.wick,`MWZ.General.compact_transfer,`MWZ.GeneralScale.B_norm,
      `MWZ.GeneralScale.C_norm,`MWZ.General.verify,`MWZ.General.bridge,`MWZ.General.result,`MWZ.General.fixed,
      `MWZ.General.Path.pair_selection,`MWZ.General.third_path,`MWZ.GeneralC.varying,`MWZ.General.Path.arms,
      `MWZ.General.Path.band,`MWZ.GeneralDyson.read,`MWZ.GeneralDyson.Readout.regulated,
      `MWZ.GeneralDiff.ready,`MWZ.GeneralReal.estimate,`MWZ.GeneralDiff.uniform_shift,
      `MWZ.General.branch,`MWZ.General.compare_both,`MWZ.General.direct_density,
      `MWZ.General.projected_direct,`MWZ.General.inner_eval,`MWZ.General.mixed_density,
      `MWZ.General.decompose,`MWZ.General.atEnds_eval,`MWZ.General.split,
      `MWZ.General.recovery,`MWZ.General.recover_at,`MWZ.GeneralOrder.classified,
      `MWZ.GeneralSew.diagonal,`MWZ.GeneralSew.opposite,`MWZ.GeneralSew.equal_order,
      `MWZ.GeneralSew.moving,`MWZ.GeneralSew.printed_limit,`MWZ.Exchange.verify,`MWZ.Exchange.physical_past,`MWZ.Exchange.past_first,
      `MWZ.ExchangeSingle.combined,`MWZ.ExchangeSingle.place,`MWZ.ExchangeSingle.combine,
      `MWZ.ExchangeSingle.restore,`MWZ.ExchangeSingle.formula,`MWZ.ExchangeSingle.phase,
      `MWZ.ExchangeSingle.actual,`MWZ.ExchangeAbel.Terminal.waveform,`MWZ.ExchangeAbel.generalized,
      `MWZ.ExchangeGradient.combine,`MWZ.ExchangeGradient.physical,`MWZ.ExchangeGradient.vertex_total,
      `MWZ.ExchangeSqueezed.combined,`MWZ.ExchangeSqueezed.orderedMix,`MWZ.ExchangeSqueezed.fixedLimit,
      `MWZ.ExchangeSqueezed.green_read,`MWZ.ExchangeSqueezed.pair_reduction,
      `MWZ.ExchangeCharged.align,`MWZ.ExchangeCharged.ordered,`MWZ.ExchangeCharged.referenceB,
      `MWZ.ExchangeCharged.joined,`MWZ.ExchangeCharged.resolves,`MWZ.ExchangeCharged.raw_eq_vertex,
      `MWZ.ExchangeCharged.bWick_eq,`MWZ.ExchangeCharged.cWick_eq,`MWZ.ExchangeCharged.path,
      `MWZ.ExchangeCharged.sourceB,`MWZ.ExchangeCarrier.sourceC,`MWZ.ExchangeCharged.localB,
      `MWZ.ExchangeCharged.localC,`MWZ.ExchangeCharged.resolved,`MWZ.ExchangeCharged.glue,
      `MWZ.ExchangeCharged.right_fits,`MWZ.ExchangeCharged.Source.of_mono,
      `MWZ.ExchangeCharged.charged_weighted_int,`MWZ.ExchangeCarrier.apply_matched,
      `MWZ.ExchangePinch.read,`MWZ.ExchangePinch.green_read,`MWZ.ExchangePinch.HardTest.vanish,
      `MWZ.ExchangeSurface.cEquals,`MWZ.ExchangeSurface.pinched,`MWZ.ExchangeSurface.all_E,
      `MWZ.ExchangeSurface.ordered_E,`MWZ.ExchangeSurface.joint,`MWZ.ExchangeSurface.ordinary,
      `MWZ.ExchangeMode.free_line,`MWZ.ExchangeMode.physical_third,
      `MWZ.ExchangeDiff.orderedEnds,`MWZ.ExchangeDiff.damped_branch,`MWZ.ExchangeDiff.all_shells,
      `MWZ.ExchangeDiff.uniform_shift,`MWZ.ExchangeDiff.shell_stable,`MWZ.ExchangeDiff.retract,
      `MWZ.ExchangeDiff.restored,`MWZ.ExchangeDiff.successive,`MWZ.ExchangeDiff.parts,
      `MWZ.ExchangeDiff.leading_channel,`MWZ.ExchangeDiff.leading_sum,
      `MWZ.ExchangeAbel.prepared,`MWZ.ExchangeAbel.hierarchy,`MWZ.ExchangeAbel.green,
      `MWZ.ExchangeAbel.derivative,`MWZ.ExchangeAbel.low_reads,`MWZ.ExchangeAbel.anchor,
      `MWZ.ExchangeAbel.soft_growth,`MWZ.ExchangeAbel.actual_force,`MWZ.ExchangeAbel.unitDE,
      `MWZ.ExchangeAbel.physical_DE,`MWZ.ExchangeAbel.lightSource_reads,
      `MWZ.ExchangeAbel.squareSource_reads,`MWZ.ExchangeAbel.plain_reads,
      `MWZ.ExchangeDiff.order,`MWZ.ExchangeDiff.switched_limit,`MWZ.ExchangeDiff.past_uniform,
      `MWZ.ExchangeDiff.release,`MWZ.ExchangeDiff.close_shell,`MWZ.ExchangeDiff.uniform_error,
      `MWZ.ExchangeDiff.six_stable,`MWZ.ExchangeReal.six_late,`MWZ.ExchangeReal.all_windows,
      `MWZ.ExchangeArm.limitC,`MWZ.ExchangeArm.abel_pair,`MWZ.ExchangeArm.crossed,
      `MWZ.ExchangeArm.sumProj_reads,`MWZ.ExchangeArm.sumErr_reads,`MWZ.ExchangeAbel.terminal,
      `MWZ.ExchangeDirect.physicalD_order,`MWZ.ExchangeDirect.orderedD_of,
      `MWZ.ExchangeDirect.integrated_resolve,`MWZ.ExchangeLate.two_whole,`MWZ.ExchangeLate.three_whole,
      `MWZ.ExchangeBox.innerPaths,`MWZ.ExchangeBox.innerAt,
      `MWZ.ExchangeSqueezed.all_paths,`MWZ.ExchangeLate.both,
      `MWZ.Exchange.transfer,`MWZ.Exchange.compare_phase,`MWZ.Exchange.both_ends,
      `MWZ.Exchange.valid,`MWZ.Exchange.simultaneous,`MWZ.Exchange.uniform,`MWZ.Exchange.bound,
      `MWZ.ExchangeBox.all_past,`MWZ.ExchangeBox.all_ends,`MWZ.ExchangeBox.integrate_first,
      `MWZ.ExchangeBox.wickL,`MWZ.ExchangeBox.wickR,`MWZ.ExchangeBox.wickB,`MWZ.ExchangeBox.wickE,
      `MWZ.ExchangeArm.all_ends,`MWZ.ExchangeArm.both,`MWZ.ExchangeArm.t_eq,`MWZ.ExchangeArm.u_eq,
      `MWZ.ExchangeReference.scale_interval,`MWZ.ExchangeReference.no_tone,`MWZ.ExchangeReference.absent,
      `MWZ.ExchangeReference.contact_limit,`MWZ.ExchangeReference.contact_absent,
      `MWZ.ExchangeReference.logarithm,`MWZ.ExchangeReference.match_tail,
      `MWZ.ExchangeReference.half_quartic,`MWZ.ExchangeReference.light_order,
      `MWZ.ExchangeSqueezed.verify,`MWZ.ExchangeSqueezed.all_moving_ends,
      `MWZ.ExchangeSqueezed.endsT,`MWZ.ExchangeSqueezed.endsU,
      `MWZ.ExchangeBox.conserving,`MWZ.ExchangeArm.moving_direct,`MWZ.ExchangeArm.fullC,
      `MWZ.ExchangeArm.lateC,`MWZ.ExchangeArm.moving_err,`MWZ.ExchangeDirect.physicalD,
      `MWZ.ExchangeDirect.fullD,`MWZ.ExchangeDirect.release,`MWZ.ExchangeDirect.restore,
      `MWZ.ExchangeDirect.directB,`MWZ.ExchangeDirect.directC,`MWZ.ExchangeDirect.full,
      `MWZ.Central.verify,`MWZ.Central.each_local,`MWZ.Central.each_cross,`MWZ.Central.from_windows,
      `MWZ.Central.endpoint_match,`MWZ.Central.jet_degree,`MWZ.Central.distinction,`MWZ.Central.asymptotic,`MWZ.Central.from_tree,`MWZ.Central.physical_scales,
      `MWZ.Central.joint_eq,`MWZ.Central.change_order,`MWZ.Central.cross_eq,`MWZ.Central.jump_eq,
      `MWZ.Central.reverse,`MWZ.Central.split,`MWZ.Central.order_independent,`MWZ.Central.classified,
      `MWZ.Central.coincidence,`MWZ.Central.equal_powers,`MWZ.Central.normalized,`MWZ.Central.density,
      `MWZ.Central.ordered_tag,`MWZ.Central.contract_outer,`MWZ.Central.sk,`MWZ.Central.phase,
      `MWZ.Central.remove,`MWZ.Central.exhaustive,`MWZ.Central.exact_ratio,`MWZ.Central.Series.inclusive,
      `MWZ.Central.Series.strict,`MWZ.Central.Series.remove_damping,`MWZ.Central.same_ends,
      `MWZ.Order.combined,`MWZ.Order.at_time,`MWZ.Order.act_power,`MWZ.Moving.drop_edge,
      `MWZ.Original.Bridge.finite_four,`MWZ.CentralMean.direct,`MWZ.CentralMean.along_real,`MWZ.CentralMean.cross_only,`MWZ.CentralMean.local_only,`MWZ.Window.Split.sub_eq,`MWZ.Window.from_action,
      `MWZ.Selection.intrinsic,`MWZ.Selection.external_path,`MWZ.Selection.rigid4,`MWZ.Selection.rigid3,
      `MWZ.Selection.prove,`MWZ.Selection.generated,`MWZ.Selection.exact_rows,`MWZ.Selection.along,
      `MWZ.Selection.momentum,`MWZ.Selection.soft,`MWZ.Selection.wick_cut,`MWZ.Selection.criterion_iff,
      `MWZ.Selection.pair_stable,`MWZ.Selection.fourth_stable,`MWZ.Selection.third_stable,
      `MWZ.Selection.bothC_paths,`MWZ.Selection.no_cubic,`MWZ.Selection.no_contact,
      `MWZ.Selection.selected_pair,`MWZ.Selection.selected_fourth,`MWZ.Selection.selected_third,
      `MWZ.Selection.recombine,`MWZ.Selection.routes,`MWZ.Selection.compare,`MWZ.Selection.channels,
      `MWZ.Selection.kernels_eq,`MWZ.Selection.cube_eq,`MWZ.Selection.extracted_eq,
      `MWZ.Window.families,`MWZ.Link.two_ledgers,`MWZ.Link.bothC,
      `MWZ.Attach.integratedC,`MWZ.Attach.integratedB,`MWZ.Attach.integratedE,`MWZ.Boxes.second_read,
      `MWZ.Attach.readD,`MWZ.Attach.readB,`MWZ.Attach.readC,`MWZ.Attach.readE,
      `MWZ.External.extract,`MWZ.External.paper,`Clock.InIn.Ordered.commutator_eq,
      `Clock.InIn.Ordered.rest_integral,`Clock.InIn.inin_eq,`Clock.Paper.FiniteMatch.collapsed_eq,
      `Clock.Paper.FiniteMatch.single,`Clock.Paper.FiniteMatch.squeezed,`Clock.AppendixA.leading,
      `Clock.Paper.AppendixB.leading,`Clock.Paper.AppendixC.leading] do
    unless main.contains a do logError m!"Missing dependency {a}"
  for a in [`Clock.InIn.Ordered.orderedTail_zero,`Clock.InIn.Ordered.no_clock,
      `Clock.InIn.Ordered.readout_zero,`Clock.InIn.Ordered.transfer,`MWZ.Trace.harmonics,
      `MWZ.Moving.contrast,`MWZ.Ray.clock_finite,`MWZ.Quartic.with_exchange] do
    if main.contains a then throwError "Unexpected hierarchy dependency {a}"
  let inference ← deps env [`MWZ.Selection.pairTrees,`MWZ.Selection.fourthTrees,
    `MWZ.Selection.thirdTrees,`MWZ.Selection.selected,`MWZ.Selection.rest,
    `MWZ.Selection.fromWick,`MWZ.Selection.kernels,`MWZ.Selection.cube,`MWZ.Central.selected]
  for n in inference.toList do
    if (`Clock.TeX).isPrefixOf (privateToUserName n) then throwError "Formula in inference: {n}"
  for n in [`MWZ.Window.collapsed,`MWZ.Window.single,`MWZ.Window.squeezed,`MWZ.Window.plain,
      `MWZ.Window.pairB,`MWZ.Window.pairC,`MWZ.Window.singleBE,`MWZ.Window.singleC,
      `MWZ.Window.singleU,`MWZ.Link.otherCollapsed,`MWZ.Link.otherSingle,`MWZ.External.ledger,
      `MWZ.Attach.group,`MWZ.Attach.kernels] do
    if inference.contains n then throwError "Hard-coded reference in cut or readout: {n}"
  for (name,dep) in [(`MWZ.Central.selected,`MWZ.Selection.rest),
      (`MWZ.Central.B,`MWZ.Selection.selected),(`MWZ.Central.ExternalFamily,`MWZ.Selection.selected)] do
    let used ← deps env [name]
    unless used.contains dep && used.contains `MWZ.Selection.hits do
      throwError "Readout {name} bypassed selected graph rows"
  logInfo m!"Checked {inference.toList.length} selection dependencies. All three tree readouts use the cut without reference lists."
  let physical ← deps env [`MWZ.ExchangeSingle.observable,`MWZ.ExchangeGradient.sumC,
    `MWZ.ExchangeSqueezed.integratedU,`MWZ.ExchangeDiff.residue]
  for n in [`Clock.Paper.AppendixB.coef,`MWZ.Attach.group,`MWZ.Attach.kernels,
      `MWZ.ExchangeCharged.limit,`MWZ.ExchangeCharged.reference,`MWZ.ExchangeSingle.value,
      `MWZ.ExchangeSingle.target,`MWZ.ExchangeGradient.total,`MWZ.ExchangeGradient.result,
      `MWZ.ExchangeSqueezed.mixValue,`MWZ.ExchangeArm.directValue] do
    if physical.contains n then throwError "Reference coefficient in physical integral: {n}"
  logInfo m!"Checked {physical.toList.length} physical dependencies without target coefficients."
  let input ← deps env [`MWZ.General.Protocol.fromTree,`MWZ.General.Protocol.windowed,`MWZ.GeneralB.frame,`MWZ.GeneralB.Path,`MWZ.GeneralB.cyclicLedger,
    `MWZ.GeneralB.dimensionalValue,`MWZ.GeneralB.sum,`MWZ.GeneralC.measured,`MWZ.GeneralOrder.observed,
    `MWZ.General.Path,`MWZ.General.read,`MWZ.General.past,`MWZ.General.rect,
    `MWZ.General.adjusted,`MWZ.General.raw,`MWZ.General.reference,`MWZ.General.ordered,
    `MWZ.General.response,`MWZ.General.atEnds,`MWZ.GeneralDiff.value,`MWZ.GeneralDyson.switched,
    `MWZ.Exchange.physical,`MWZ.Exchange.released,`MWZ.ExchangeArm.wickT,
    `MWZ.ExchangeSingle.observable,`MWZ.ExchangeSingle.integrated,
    `MWZ.ExchangeCharged.measure,`MWZ.ExchangeCharged.raw,`MWZ.ExchangeSurface.innerC,
    `MWZ.ExchangeGradient.sumC,`MWZ.ExchangeSqueezed.integratedU,
    `MWZ.ExchangeDiff.residue,`MWZ.ExchangeDiff.damped,`MWZ.ExchangeDiff.restoredTree,
    `MWZ.ExchangeDiff.afterEnds,`MWZ.ExchangeDiff.endValue,`MWZ.ExchangeDiff.reading,
    `MWZ.ExchangeAbel.Prepared,`MWZ.ExchangeAbel.errorSource,
    `MWZ.ExchangeDirect.released,`MWZ.ExchangeArm.readC,`MWZ.ExchangeSqueezed.physicalT,
    `MWZ.ExchangeSqueezed.physicalU,`MWZ.ExchangeReference.readout,
    `MWZ.ExchangeArm.wickU,`MWZ.ExchangeBox.groupB,`MWZ.ExchangeBox.groupE,`MWZ.ExchangeBox.groupL,
    `MWZ.ExchangeBox.groupR,`MWZ.ExchangeReference.ref,`MWZ.ExchangeDirect.two,`MWZ.ExchangeDirect.three,
    `MWZ.Central.A,`MWZ.Central.B,`MWZ.Central.C,`MWZ.Central.selected,
    `MWZ.Central.treeFP,`MWZ.Central.joint,`MWZ.Central.seriesAt,`MWZ.Original.Bridge.signalIntegral,
    `MWZ.External.extracted,`MWZ.Central.Data,`MWZ.Central.route,`MWZ.Central.treeWave,`MWZ.Central.FromTree,`MWZ.Central.Components,`MWZ.Central.same_ends,`MWZ.Central.Reads,`MWZ.Central.ExternalFamily]
  for a in input.toList do
    if (`Clock.TeX).isPrefixOf (privateToUserName a) then throwError "Formula in input: {a}"
  logInfo m!"Checked {input.toList.length} input dependencies without manuscript targets."
#check MWZ.General.main
#check MWZ.General.result
#print axioms MWZ.General.main
#print axioms MWZ.General.result
#print axioms MWZ.General.bridge
#print axioms MWZ.General.Recovery
#print axioms MWZ.General.Regression.both
#print axioms MWZ.General.Regression.threshold
#check MWZ.Exchange.main
#print axioms MWZ.Exchange.main
#print axioms MWZ.Central.physical_scales
#print axioms MWZ.Central.fixed_ratio
#print axioms MWZ.Central.joint_eq
#print axioms MWZ.Central.asymptotic

#print axioms MWZ.Selection.prove
#print axioms MWZ.Selection.kernels_eq
#print axioms MWZ.Selection.cube_eq
#print axioms MWZ.Selection.channels

#print axioms MWZ.ExchangeSingle.combined
#print axioms MWZ.ExchangeSqueezed.combined
#print axioms MWZ.ExchangeDiff.restored
#print axioms MWZ.ExchangeDiff.orderedEnds

#print axioms MWZ.General.uniform
#print axioms MWZ.GeneralB.measured
#print axioms MWZ.GeneralB.endpoints
#print axioms MWZ.GeneralB.Path.cyclic
#print axioms MWZ.GeneralC.uniform
#print axioms MWZ.GeneralOrder.moving
#print axioms MWZ.General.Protocol.same
