import MWZ.SyncedPastBridge
import Lean.Util.CollectAxioms

open Lean Elab Command

private def localName (n : Name) : Bool :=
  [`Clock,`MWZ,`Shared].any (·.isPrefixOf (privateToUserName n))

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

/- The dependency graph includes elaborated implicit arguments and typeclass
   instances. Separate uses in a type from uses in the proof or definition.
   External dependencies are listed but their own library bodies are omitted. -/
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let mut queue := [`MWZ.ScalarExchange.clock_signals]
  let mut seen : NameSet := {}
  let mut buf := "name\tkind\ttype_dependencies\tbody_dependencies\tconstructors\n"
  let fmt (ns : List Name) := String.intercalate " " ((ns.map toString).mergeSort)
  repeat
    let n :: tail := queue | break
    queue := tail
    if seen.contains n || !localName n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "Missing {n}"
    if c.isUnsafe then throwError "unsafe {n}"
    let ty := c.type.getUsedConstants.toList
    let body := (c.value? true).map (·.getUsedConstants.toList) |>.getD []
    let ctors := if let .inductInfo i := c then i.ctors else []
    buf := buf ++ s!"{n}\t{kind c}\t{fmt ty}\t{fmt body}\t{fmt ctors}\n"
    queue := ty ++ body ++ ctors ++ queue
  IO.FS.writeFile "synced-deps.tsv" buf
  logInfo m!"Wrote the typed dependency rows of {seen.toList.length} project declarations."

set_option pp.explicit true in
#check @MWZ.ScalarExchange.clock_signals
#print axioms MWZ.ScalarExchange.clock_signals
#print MWZ.SyncedPast.Combined
#print MWZ.SyncedPast.Matches
#print MWZ.SyncedPast.Predictions
#print MWZ.SyncedPast.Pass
#print MWZ.SyncedPast.Same
#print MWZ.SyncedPast.physical
#print MWZ.SyncedPast.read
#print MWZ.SyncedPast.Windows
#print MWZ.SyncedPast.collapsed
#print MWZ.SyncedPast.exactRays
#print MWZ.SyncedPast.exactA
#print MWZ.SyncedPast.side
#print MWZ.SyncedPast.fourth
#print MWZ.SyncedPast.single
#print MWZ.SyncedPast.squeezed
#print MWZ.SyncedPast.current
#print MWZ.SyncedPast.drive
#print MWZ.SyncedPast.center
#print MWZ.SyncedPast.drawn
#print MWZ.SyncedPast.signalB
#print MWZ.SyncedPast.signalC
#print MWZ.SyncedPast.Tracks
#print MWZ.SyncedPast.Err
#print MWZ.SyncedPast.Rate
set_option pp.explicit true in
#check @MWZ.CommonOrder.results
#print axioms MWZ.CommonOrder.results
#print MWZ.CommonOrder.Route
#print MWZ.CommonOrder.read
#print MWZ.CommonOrder.collapsed
#print MWZ.CommonOrder.rawB
#print MWZ.CommonOrder.rawC
#print MWZ.CommonOrder.single
#print MWZ.CommonOrder.squeezed
#print MWZ.CommonOrder.Signals
#print MWZ.CommonOrder.Verified
set_option pp.explicit true in
#check @MWZ.CommonEnd.results
#print axioms MWZ.CommonEnd.results
#print MWZ.Window.Model
#print MWZ.Central.Data
#print MWZ.Central.route
#print MWZ.General.Verified
#print MWZ.General.Inputs
#print MWZ.Exchange.Verified
#print MWZ.Central.Leading
#print MWZ.General.Path
#print MWZ.General.Uniform
#print MWZ.General.admissible
#print MWZ.General.PairSelection
#print MWZ.General.Result
#print MWZ.General.Fixed
#print MWZ.General.Recovery
#print MWZ.General.adjusted
#print MWZ.General.rect
#print MWZ.General.response
#print MWZ.General.rest
#print MWZ.General.Components
#print MWZ.GeneralOrder.Reference
#print MWZ.GeneralOrder.MovingReference
#print MWZ.GeneralB.Dimensional
#print MWZ.GeneralB.Path
#print MWZ.GeneralB.Signal
#print MWZ.GeneralB.EndsAt
#print MWZ.GeneralB.PhysicalResult
#print MWZ.GeneralB.Fourth
#print MWZ.ExchangeBox.PhysicalPath
#print MWZ.ExchangeSqueezed.Moving
#print MWZ.GeneralC.Uniform
#print MWZ.General.Third
#print MWZ.External.Physical
#check MWZ.External.produce
#print MWZ.Selection.Proven
#check MWZ.Selection.prove
#print MWZ.ExchangeDiff.OrderedEnds
#print MWZ.ExchangeAbel.Terminal
#print MWZ.ExchangeSingle.Combined
#print MWZ.ExchangeSingle.observable
#print MWZ.ExchangeSingle.target
#print MWZ.ExchangeGradient.Combined
#print MWZ.ExchangeGradient.sumC
#print MWZ.ExchangeSingle.integrated
#print MWZ.ExchangeSqueezed.integratedU
#print MWZ.Central.scale
#print MWZ.General.Protocol.Same
#print MWZ.General.Protocol.hard
#print MWZ.General.Protocol.windowed
#print MWZ.General.Protocol.switched
#print MWZ.General.Protocol.fromTree
#print MWZ.GeneralDiff.value
#print MWZ.GeneralB.normalized
#print MWZ.GeneralB.cyclicLedger

#print MWZ.CommonEnd.Verified
#print MWZ.CommonEnd.Placement
#print MWZ.CommonEnd.Third
#print MWZ.CommonEnd.Fourth
#print MWZ.CommonEnd.Lines
#print MWZ.CommonEnd.BranchB
#print MWZ.CommonEnd.BranchC
#print MWZ.CommonEnd.Fits
#print MWZ.CommonEnd.thirdBD
#print MWZ.CommonEnd.singleBD
#print MWZ.CommonEnd.observe
#print MWZ.CommonA.Common
#print MWZ.CommonA.pure
#print MWZ.CommonA.fromTree
#print MWZ.CommonOuter.shared
#print MWZ.CommonOuter.residueOuter
#print MWZ.CommonOuter.adjust
#print MWZ.CommonOuter.offsetB
#print MWZ.CommonOuter.offsetC
#print MWZ.CommonOuter.atB
#print MWZ.CommonOuter.atC
#print MWZ.CommonOuter.FourthSurface
#print MWZ.CommonOuter.ThirdSurface
#print MWZ.CommonTransport.Loss
#print MWZ.CommonTransport.extension
#print MWZ.CommonTransport.bend
#print MWZ.CommonTransport.rayB
#print MWZ.CommonTransport.rayC
#print MWZ.CommonRay.Anchored
#print MWZ.CommonRay.Inside
#print MWZ.CommonRay.native
#print MWZ.CommonBC.WickB
#print MWZ.CommonBC.WickC
#print MWZ.CommonBC.centeredAt
#print MWZ.CommonBC.commonCurrent
#print MWZ.CommonBC.finiteBody
#print MWZ.CommonBC.z
#print MWZ.CommonBC.C
#print MWZ.BoundaryAgreement.Joint
#print MWZ.BoundaryAgreement.Agreement
#print MWZ.Orders.Complete
#print MWZ.Orders.Verified
#print MWZ.Orders.Four
#print MWZ.Orders.Proven
#print MWZ.Orders.Three
#print MWZ.Orders.Twice
#print MWZ.Orders.diagonal
#print MWZ.Orders.mean
#print MWZ.CommonEnd.Predictions
#print MWZ.CommonEnd.Margin
#print MWZ.BoundaryAgreement.JointMatch
#print MWZ.BDOrderBC.contour
#print Clock.InIn.damping
#print Clock.InIn.weightAt
