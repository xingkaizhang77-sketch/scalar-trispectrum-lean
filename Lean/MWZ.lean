import MWZ.SyncedPastBridge
import MWZ.CommonOrderReadings
import MWZ.CentralLarge
import MWZ.QuarticSignal
import MWZ.ReturnJointEnd
import MWZ.SwitchingBD
import MWZ.PulseMatch
import MWZ.FieldSeparate
import MWZ.ArmObserved
import MWZ.CrossEffects
import MWZ.RimPath
import MWZ.MomentEffects
import MWZ.RayEffects
import MWZ.ShoreEffects
import MWZ.TiePaper
import MWZ.OpenRead
import MWZ.RateRead
import MWZ.SectorFirst
import MWZ.LogPlaneBend
import MWZ.InclinePaper
import MWZ.InnerPaper
import MWZ.StripPaper
import MWZ.EvenPaper
import MWZ.WedgeTotal
import MWZ.Replay
import MWZ.SampleTotal
import MWZ.JoinTotal
import MWZ.SwitchTotal
import MWZ.RawTotal
import MWZ.JetTotal
import MWZ.EndTotal
import MWZ.PastTotal
import MWZ.TiltWave
import MWZ.BoxTotal
import MWZ.AttachTotal
import MWZ.TriadTotal
import MWZ.LineTotal
import MWZ.SpectrumPaper
import MWZ.SpanTotal
import MWZ.MeanTotal
import MWZ.TraceResult
import MWZ.OrderResult
import MWZ.FluxCancel
import MWZ.LocalResult
import MWZ.PhaseEnd
import MWZ.MoveSignal
import MWZ.CutTest
import MWZ.BDTotal
import MWZ.BDOrdered
import MWZ.BridgeSum
import MWZ.LinkCertificate
import MWZ.OrigActionEnd
import MWZ.LateTotal
import MWZ.OriginalCheck
import MWZ.SectionSix
import MWZ.Predictions
import MWZ.FullProjection
import MWZ.Principles
import MWZ.SharedWave
import MWZ.Waveforms
import MWZ.Higher
import Clock
import Lean.Util.CollectAxioms

/-! Check the dependency closure of each declaration of both developments. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut mods : NameSet := {}
  for (name, info) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless (`Clock).isPrefixOf mod || (`MWZ).isPrefixOf mod do continue
    -- Lean emits a runtime constructor indexer for each inductive type.
    -- Check these helpers together with the mathematical declarations.
    if info.isUnsafe && !([`MWZ.CommonOrder.Route.ctorIdx._impl,
        `MWZ.Original.Bridge.Raw.Region.ctorIdx._impl, `Clock.Paper.AppendixC.Diagram.ctorIdx._impl, `MWZ.Classification.Charge.ctorIdx._impl, `MWZ.Field.ctorIdx._impl, `MWZ.Route.ctorIdx._impl,
        `MWZ.Window.Bond.ctorIdx._impl, `MWZ.Window.Pick.ctorIdx._impl,
        `MWZ.Window.Source.ctorIdx._impl, `MWZ.Late.Packet.ctorIdx._impl].contains name) then
      throwError "Unsafe declaration {name}"
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    mods := mods.insert mod
    count := count + 1
  logInfo m!"Audited {count} declarations in {mods.toList.length} modules"
/- Keep manuscript expressions out of the input kernels, including
the physical hard response. Comparisons and theorem conclusions may use them. -/
run_cmd do
  let env ← getEnv
  let mut todo := [`MWZ.SyncedPast.collapsed, `MWZ.SyncedPast.fourth, `MWZ.SyncedPast.squeezed,
    `MWZ.SyncedPast.signalB, `MWZ.SyncedPast.signalC, `MWZ.Probe.source, `MWZ.Probe.diagonal, `MWZ.Original.Bridge.Raw.fromAction, `MWZ.Original.Bridge.signalIntegral,
    `MWZ.Original.Bridge.fromDirectSK, `MWZ.Link.defect, `MWZ.Window.Split.rectangular,
    `MWZ.Window.Split.halves, `MWZ.Window.Split.timeOrder, `MWZ.Original.Bridge.weights, `MWZ.Original.Bridge.branches,
    `MWZ.Original.Bridge.directSK, `MWZ.Original.verticesOK, `MWZ.Original.fourierBlock, `MWZ.Original.massive,
    `MWZ.Original.kernel, `MWZ.Original.weight, `MWZ.Window.weightA, `MWZ.Window.weightB,
    `MWZ.Window.weightC, `MWZ.Window.segment, `MWZ.Projected.collapsed, `MWZ.Projected.single, `MWZ.Projected.squeezed,
    `Clock.AppendixA.integral, `Clock.Paper.AppendixB.kernels,
    `Clock.Paper.AppendixC.kernels, `MWZ.FiniteCollapsed.kernels, `MWZ.finiteSingle, `MWZ.finitePair,
    `MWZ.FreeModes.Stationary, `MWZ.Action.Euler, `MWZ.sharedThree, `MWZ.sharedSingle,
    `Clock.Paper.collapsedWave, `Clock.Paper.collapsedScan, `Clock.Paper.squeezedAt,
    `Clock.Paper.physicalSingleAt, `Clock.Paper.orientations, `Clock.Paper.singleNorm,
    `Clock.Paper.collapsedNorm, `Clock.Paper.squeezedNorm, `MWZ.singleAt, `MWZ.threeAt,
    `MWZ.fourAt, `MWZ.fourScan, `MWZ.Dyson.measuredAt, `Clock.Paper.collapsed, `Clock.Paper.singleSoft, `Clock.Paper.squeezed,
    `Clock.Paper.graphSum, `Clock.Paper.hardGraphs, `Clock.Bulk.SK.PairFlux.hardVertex, `Clock.Bulk.SoftRetarded.total,
    `Clock.Bulk.SK.physical, `MWZ.Dyson.measuredLine, `Clock.Bulk.rawPair, `Clock.Bulk.rawTriangle,
    `MWZ.four, `MWZ.single, `MWZ.three, `MWZ.Couplings]
  let mut seen : NameSet := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    if (`Clock.TeX).isPrefixOf n then throwError "Manuscript formula used as input: {n}"
    unless (`Clock).isPrefixOf n || (`MWZ).isPrefixOf n do continue
    seen := seen.insert n
    let some info := env.find? n | throwError "Unknown declaration {n}"
    if let some v := info.value? then todo := v.getUsedConstants.toList ++ todo
    todo := info.type.getUsedConstants.toList ++ todo
  logInfo m!"Input audit passed through {seen.toList.length} local declarations"

#print axioms MWZ.couplings
#print axioms MWZ.Action.rotate_deriv
#print axioms MWZ.Action.rotate
#print axioms MWZ.Action.effective_mass
#print axioms MWZ.Action.background_eom
#print axioms Clock.background
#print axioms MWZ.Action.from_original
#print axioms MWZ.Action.no_higher
#print axioms MWZ.Action.scale_background
#print axioms MWZ.Action.scale_vertices
#print axioms MWZ.Action.four_point
#print axioms MWZ.Action.three_point
#print axioms MWZ.Light.free_eom
#print axioms MWZ.Light.eom
#print axioms MWZ.Light.wronskian
#print axioms MWZ.Light.external_deriv
#print axioms MWZ.Dyson.readout
#print axioms MWZ.Dyson.select
#print axioms MWZ.Dyson.order_eq
#print axioms MWZ.Dyson.to_direct
#print axioms MWZ.Dyson.to_single
#print axioms MWZ.Dyson.to_mixed
#print axioms MWZ.Dyson.to_projected
#print axioms MWZ.Higher.at_b
#print axioms MWZ.Higher.at_c
#print axioms MWZ.Higher.at_e
#print axioms MWZ.Higher.at_bis
#print axioms MWZ.Higher.integrate_b
#print axioms MWZ.Higher.two_leaves
#print axioms MWZ.trees
#print axioms MWZ.direct_sk
#print axioms MWZ.single_sk
#print axioms MWZ.squeezed_sk
#print axioms MWZ.direct_integral
#print axioms MWZ.single_integral
#print axioms MWZ.squeezed_projected
#print axioms MWZ.waveforms
#print axioms MWZ.scan
#print axioms MWZ.clocks
#print axioms Clock.Paper.clocks
#print axioms Clock.Paper.vertex_ne_zero
#print axioms Clock.Paper.shared_dip

#print axioms MWZ.model_inputs
#print axioms MWZ.shared_waveforms
#print axioms MWZ.FiniteCollapsed.physical
#print axioms MWZ.FiniteCollapsed.finite
#print axioms MWZ.FiniteCollapsed.ordered_finite
#print axioms MWZ.FiniteCollapsed.ordered_leading
#print axioms MWZ.single_quadrature
#print axioms MWZ.finitePair_eval
#print axioms MWZ.collapsed_leading
#print axioms MWZ.single_leading
#print axioms MWZ.pair_leading
#print axioms MWZ.Projected.finite

#print axioms MWZ.Window.from_action
#print axioms MWZ.SectionSix.light_modes
#print axioms MWZ.SectionSix.finite

#print axioms MWZ.Original.from_action
#print axioms MWZ.Original.action_exchange
#print axioms MWZ.Original.direct_product
#print axioms MWZ.Original.direct_soft
#print axioms MWZ.Original.sum_limit
#print axioms MWZ.Window.pair_limit
#print axioms MWZ.Window.internal_soft
#print axioms MWZ.Endpoints.hard_both
#print axioms MWZ.Endpoints.soft
#print axioms MWZ.Endpoints.balanced
#print axioms MWZ.Original.Bridge.from_action
#print axioms MWZ.Original.Bridge.ordered_contact
#print axioms MWZ.Original.Bridge.wightman
#print axioms MWZ.Original.Bridge.late_surface
#print axioms MWZ.Original.Bridge.early_zero
#print axioms MWZ.Original.Bridge.upper_zero
#print axioms MWZ.Original.Bridge.Past.initial_zero
#print axioms MWZ.Original.Bridge.raw_reads
#print axioms MWZ.Original.Bridge.weights_eq
#print axioms MWZ.Original.Bridge.leading
#print axioms MWZ.Original.Bridge.summed
#print axioms MWZ.Link.certificate
#print axioms MWZ.Original.Bridge.ordered_mixing
#print axioms MWZ.Original.Bridge.direct_action
#print axioms MWZ.Original.Bridge.cubic_action
#print axioms MWZ.Original.Bridge.restored
#print axioms MWZ.Link.common_replacement
#print axioms MWZ.Original.Bridge.Raw.raw_eq
#print axioms MWZ.Original.Bridge.Raw.finite
#print axioms MWZ.Original.Bridge.Raw.reads_raw
#print axioms MWZ.Original.Bridge.Raw.shared_zero
#print axioms MWZ.Original.Bridge.Raw.agree
#print axioms MWZ.Original.Bridge.Raw.all_hard
#print axioms MWZ.Original.Bridge.finite_four
#print axioms MWZ.Original.Bridge.leading_four
#print axioms MWZ.Original.Bridge.common_signal
#print axioms MWZ.Window.Split.jump_independent
#print axioms MWZ.Window.Split.ninety_eight
#print axioms MWZ.Link.bound_halves
#print axioms MWZ.Link.soft_halves
#print axioms MWZ.Link.remove_past
#print axioms MWZ.Link.compare
#print axioms MWZ.Link.full_identity
#print axioms MWZ.Link.finite_late
#print axioms MWZ.Link.tree_bound
#print axioms MWZ.Link.tree_limit
#print axioms MWZ.Link.test_iff
#print axioms MWZ.Window.Split.fixed_branch
#print axioms MWZ.Window.Split.reduce_all
#print axioms MWZ.Window.Split.physical_all
#print axioms MWZ.Window.Split.future_zero
#print axioms MWZ.Window.Split.both_past
#print axioms MWZ.Window.Split.raw_ordered
#print axioms MWZ.Window.Split.nonlocal_sum
#print axioms MWZ.Window.Split.local_sum
#print axioms MWZ.Window.Split.obstruction
#print axioms MWZ.Ray.physical_density
#print axioms MWZ.Ray.damping
#print axioms MWZ.Ray.evaluate
#print axioms MWZ.Ray.mirror
#print axioms MWZ.Ray.rectangle_eq
#print axioms MWZ.Ray.clock_finite
#print axioms MWZ.Ray.clock_large
#print axioms MWZ.Window.Split.direct_remainder
#print axioms MWZ.Link.gap_bound
#print axioms MWZ.Link.normalized
#print axioms MWZ.Link.calibrated

#print axioms MWZ.Central.main
#print axioms MWZ.CommonOrder.results

#print axioms MWZ.ScalarExchange.clock_signals
