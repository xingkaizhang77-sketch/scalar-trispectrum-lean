module
import all MWZ.QuarticBound
import all MWZ.QuarticClosed
import all MWZ.QuarticCompare
import all MWZ.QuarticControl
import all MWZ.QuarticFour
import all MWZ.QuarticGraph
import all MWZ.QuarticKernel
import all MWZ.QuarticLamp
import all MWZ.QuarticLimit
import all MWZ.QuarticMatch
import all MWZ.QuarticMeasure
import all MWZ.QuarticModes
import all MWZ.QuarticPast
import all MWZ.QuarticRatio
import all MWZ.QuarticRead
import all MWZ.QuarticRemove
import all MWZ.QuarticSignal
import all MWZ.QuarticSum
import all MWZ.QuarticWick
import all MWZ.ReturnAnchor
import all MWZ.ReturnCap
import all MWZ.ReturnClosed
import all MWZ.ReturnDecay
import all MWZ.ReturnFinite
import all MWZ.ReturnInitial
import all MWZ.ReturnIntegrand
import all MWZ.ReturnJoint
import all MWZ.ReturnJointEnd
import all MWZ.ReturnLight
import all MWZ.ReturnLimits
import all MWZ.ReturnLower
import all MWZ.ReturnPacket
import all MWZ.ReturnProjection
import all MWZ.ReturnRate
import all MWZ.ReturnRatio
import all MWZ.ReturnReadout
import all MWZ.ReturnReverse
import all MWZ.ReturnRows
import all MWZ.ReturnSlope
import all MWZ.ReturnTail
import all MWZ.ReturnWeight
import all MWZ.SwitchingBD
import all MWZ.SwitchingBalance
import all MWZ.SwitchingBounds
import all MWZ.SwitchingCircle
import all MWZ.SwitchingContact
import all MWZ.SwitchingCurrent
import all MWZ.SwitchingEdge
import all MWZ.SwitchingEnd
import all MWZ.SwitchingJump
import all MWZ.SwitchingLeaf
import all MWZ.SwitchingLimit
import all MWZ.SwitchingOrder
import all MWZ.SwitchingParts
import all MWZ.SwitchingPast
import all MWZ.SwitchingRead
import all MWZ.SwitchingReal
import all MWZ.SwitchingSlope
import all MWZ.SwitchingSource
import all MWZ.SwitchingTerminal
import all MWZ.SwitchingWave
import all MWZ.PulseBranch
import all MWZ.PulseEdge
import all MWZ.PulseGrowth
import all MWZ.PulseMatch
import all MWZ.PulseMean
import all MWZ.PulsePacket
import all MWZ.PulsePair
import all MWZ.PulseRead
import all MWZ.PulseSplit
import all MWZ.PulseStart
import all MWZ.PulseSwitch
import all MWZ.FieldDensity
import all MWZ.FieldEnd
import all MWZ.FieldFuture
import all MWZ.FieldIdentity
import all MWZ.FieldInsertion
import all MWZ.FieldKernel
import all MWZ.FieldPacket
import all MWZ.FieldPast
import all MWZ.FieldPrimitive
import all MWZ.FieldPulse
import all MWZ.FieldSeparate
import all MWZ.FieldSeven
import all MWZ.FieldStart
import all MWZ.ArmGreen
import all MWZ.ArmObserved
import all MWZ.ArmPlacement
import all MWZ.ArmPrinted
import all MWZ.ArmRate
import all MWZ.ArmSeparation
import all MWZ.ArmWaves
import all MWZ.CrossArc
import all MWZ.CrossCells
import all MWZ.CrossCompact
import all MWZ.CrossEffects
import all MWZ.CrossExpansion
import all MWZ.CrossExtra
import all MWZ.CrossFar
import all MWZ.CrossMajor
import all MWZ.CrossOne
import all MWZ.CrossOrder
import all MWZ.CrossPaper
import all MWZ.CrossPart
import all MWZ.CrossPath
import all MWZ.CrossPay
import all MWZ.CrossProduct
import all MWZ.CrossRegular
import all MWZ.CrossRight
import all MWZ.CrossSingle
import all MWZ.CrossSource
import all MWZ.CrossSplit
import all MWZ.RimAmplify
import all MWZ.RimChain
import all MWZ.RimCost
import all MWZ.RimCut
import all MWZ.RimEndpoint
import all MWZ.RimFilter
import all MWZ.RimFinite
import all MWZ.RimFix
import all MWZ.RimGain
import all MWZ.RimGap
import all MWZ.RimGraph
import all MWZ.RimGrid
import all MWZ.RimKernel
import all MWZ.RimLine
import all MWZ.RimPast
import all MWZ.RimPath
import all MWZ.RimProbes
import all MWZ.RimReading
import all MWZ.RimSegment
import all MWZ.RimShift
import all MWZ.RimStrip
import all MWZ.RimTail
import all MWZ.RimUniform
import all MWZ.RimWeight
import all MWZ.RimZero
import all MWZ.MomentAll
import all MWZ.MomentBox
import all MWZ.MomentBridge
import all MWZ.MomentCap
import all MWZ.MomentDecay
import all MWZ.MomentDirect
import all MWZ.MomentEffects
import all MWZ.MomentEnds
import all MWZ.MomentFactor
import all MWZ.MomentFactors
import all MWZ.MomentLight
import all MWZ.MomentLoss
import all MWZ.MomentMass
import all MWZ.MomentMixed
import all MWZ.MomentNode
import all MWZ.MomentOrder
import all MWZ.MomentOuter
import all MWZ.MomentPaper
import all MWZ.MomentPath
import all MWZ.MomentRead
import all MWZ.MomentScale
import all MWZ.MomentScene
import all MWZ.MomentSix
import all MWZ.MomentStep
import all MWZ.MomentTags
import all MWZ.MomentTree2
import all MWZ.MomentTree3
import all MWZ.MomentTree4
import all MWZ.RayAngle
import all MWZ.RayBond
import all MWZ.RayBounds
import all MWZ.RayCaps
import all MWZ.RayChannel
import all MWZ.RayCost
import all MWZ.RayCurve
import all MWZ.RayDCT
import all MWZ.RayData
import all MWZ.RayEffects
import all MWZ.RayEquation
import all MWZ.RayGrade
import all MWZ.RayGraphs
import all MWZ.RayGrowth
import all MWZ.RayLift
import all MWZ.RayLight
import all MWZ.RayLines
import all MWZ.RayMatch
import all MWZ.RayMode
import all MWZ.RayNode
import all MWZ.RayPaper
import all MWZ.RayPast
import all MWZ.RayPhysical
import all MWZ.RayPoints
import all MWZ.RaySelect
import all MWZ.RaySoft
import all MWZ.RayStart
import all MWZ.RaySwitch
import all MWZ.RayTree2
import all MWZ.RayTree3
import all MWZ.RayTree4
import all MWZ.RayTrees
import all MWZ.RayUniform
import all MWZ.RayVary
import all MWZ.RayVertex
import all MWZ.RayZero
import all MWZ.ShoreEnd
import all MWZ.ShoreWing
import all MWZ.ShoreMajor
import all MWZ.ShoreClose
import all MWZ.ShoreMove
import all MWZ.ShoreRegular
import all MWZ.ShoreCorner
import all MWZ.ShoreJump
import all MWZ.ShoreWingSize
import all MWZ.ShoreWings
import all MWZ.ShoreFar
import all MWZ.ShorePart
import all MWZ.ShoreSigns
import all MWZ.ShoreSingle
import all MWZ.ShoreChart
import all MWZ.ShoreHalf
import all MWZ.ShoreTail
import all MWZ.ShoreResidual
import all MWZ.ShoreCombine
import all MWZ.ShoreFilter
import all MWZ.ShoreSamples
import all MWZ.ShorePaper
import all MWZ.ShoreEffects
import all MWZ.TieMeasure
import all MWZ.TieSurface
import all MWZ.TieWing
import all MWZ.TieTest
import all MWZ.TieSlice
import all MWZ.TieThree
import all MWZ.TieSmall
import all MWZ.TieDouble
import all MWZ.TieDirect
import all MWZ.TieScale
import all MWZ.TieTail
import all MWZ.TieTags
import all MWZ.TieRegroup
import all MWZ.TieExpansion
import all MWZ.TiePhysical
import all MWZ.TieRead
import all MWZ.TieFold
import all MWZ.TieEarly
import all MWZ.TieProduct
import all MWZ.TieSimultaneous
import all MWZ.TieNonlocal
import all MWZ.TieShared
import all MWZ.TiePaper
import all MWZ.OpenPrimitive
import all MWZ.OpenTail
import all MWZ.OpenGate
import all MWZ.OpenPath
import all MWZ.OpenMajor
import all MWZ.OpenStrip
import all MWZ.OpenRegion
import all MWZ.OpenRest
import all MWZ.OpenSample
import all MWZ.OpenFour
import all MWZ.OpenRemote
import all MWZ.OpenOrder
import all MWZ.OpenRight
import all MWZ.OpenSum
import all MWZ.OpenBound
import all MWZ.OpenDouble
import all MWZ.OpenAct
import all MWZ.OpenCut
import all MWZ.OpenShort
import all MWZ.OpenGap
import all MWZ.OpenContact
import all MWZ.OpenPast
import all MWZ.OpenPole
import all MWZ.OpenDirect
import all MWZ.OpenRead
import all MWZ.RateZone
import all MWZ.RateNorm
import all MWZ.RateCap
import all MWZ.RateSplit
import all MWZ.RateBound
import all MWZ.RateRemote
import all MWZ.RateTransfer
import all MWZ.RateLedger
import all MWZ.RateBoxes
import all MWZ.RateMask
import all MWZ.RateAct
import all MWZ.RateMatch
import all MWZ.RateOrdered
import all MWZ.RateTerms
import all MWZ.RateAll
import all MWZ.RateRead
import all MWZ.SectorModes
import all MWZ.SectorSlow
import all MWZ.SectorFactors
import all MWZ.SectorPath
import all MWZ.SectorCost
import all MWZ.SectorPoints
import all MWZ.SectorDCT
import all MWZ.SectorLines
import all MWZ.SectorTrees
import all MWZ.SectorGraphs
import all MWZ.SectorPast
import all MWZ.SectorRead
import all MWZ.SectorUniform
import all MWZ.SectorSoft
import all MWZ.SectorFirst
import all MWZ.LogPlaneStep
import all MWZ.LogPlaneBound
import all MWZ.LogPlaneUniform
import all MWZ.LogPlaneReal
import all MWZ.LogPlaneMode
import all MWZ.LogPlanePath
import all MWZ.LogPlaneLink
import all MWZ.LogPlaneLeaf
import all MWZ.LogPlanePair
import all MWZ.LogPlaneTrees
import all MWZ.LogPlaneVertex
import all MWZ.LogPlaneNode
import all MWZ.LogPlaneGraph
import all MWZ.LogPlaneSample
import all MWZ.LogPlaneRead
import all MWZ.LogPlanePaper
import all MWZ.LogPlaneBend
import all MWZ.InclineArc
import all MWZ.InclineRay
import all MWZ.InclinePath
import all MWZ.InclineEdge
import all MWZ.InclineBoth
import all MWZ.InclineEnds
import all MWZ.InclineMix
import all MWZ.InclinePaper
import all MWZ.InnerPacket
import all MWZ.InnerValue
import all MWZ.InnerCommon
import all MWZ.InnerRows
import all MWZ.InnerPanel
import all MWZ.InnerMeasure
import all MWZ.InnerSix
import all MWZ.InnerTail
import all MWZ.InnerPast
import all MWZ.InnerTotal
import all MWZ.InnerFilter
import all MWZ.InnerRestore
import all MWZ.InnerPaper
import all MWZ.StripLight
import all MWZ.StripPacket
import all MWZ.StripAttach
import all MWZ.StripIntegral
import all MWZ.StripMatch
import all MWZ.StripCubic
import all MWZ.StripWindow
import all MWZ.StripMeasure
import all MWZ.StripSix
import all MWZ.StripFilter
import all MWZ.StripRestore
import all MWZ.StripPaper
import all MWZ.FutureRate
import all MWZ.EvenBounds
import all MWZ.EvenCheck
import all MWZ.EvenCommon
import all MWZ.EvenFar
import all MWZ.EvenMask
import all MWZ.EvenMove
import all MWZ.EvenPaper
import all MWZ.EvenPast
import all MWZ.EvenRows
import all MWZ.EvenStrip
import all MWZ.EvenSum
import all MWZ.EvenTags
import all MWZ.EvenTail
import all MWZ.EvenTotal
import all MWZ.WedgeArms
import all MWZ.WedgeAveraged
import all MWZ.WedgeCompare
import all MWZ.WedgeDiagonal
import all MWZ.WedgeExact
import all MWZ.WedgeFuture
import all MWZ.WedgeMoment
import all MWZ.WedgeOrdered
import all MWZ.WedgePair
import all MWZ.WedgePast
import all MWZ.WedgePaths
import all MWZ.WedgeRate
import all MWZ.WedgeRead
import all MWZ.WedgeReadFirst
import all MWZ.WedgeRoot
import all MWZ.WedgeSamples
import all MWZ.WedgeScale
import all MWZ.WedgeTest
import all MWZ.WedgeTestLimit
import all MWZ.WedgeTotal
import all MWZ.WedgeUniform
import all MWZ.WedgeVanish
import all MWZ.Replay
import all MWZ.SampleAngles
import all MWZ.SampleBoth
import all MWZ.SampleChannel
import all MWZ.SampleCompact
import all MWZ.SampleFold
import all MWZ.SampleLimit
import all MWZ.SampleMask
import all MWZ.SampleOrder
import all MWZ.SamplePacket
import all MWZ.SamplePhysical
import all MWZ.SamplePowers
import all MWZ.SampleProject
import all MWZ.SampleRestore
import all MWZ.SampleRoute
import all MWZ.SampleSum
import all MWZ.SampleTotal
import all MWZ.JoinAnchor
import all MWZ.JoinAverage
import all MWZ.JoinContact
import all MWZ.JoinEarly
import all MWZ.JoinExact
import all MWZ.JoinExpand
import all MWZ.JoinFilter
import all MWZ.JoinFirst
import all MWZ.JoinLeading
import all MWZ.JoinPacket
import all MWZ.JoinPast
import all MWZ.JoinPhysical
import all MWZ.JoinRead
import all MWZ.JoinReadout
import all MWZ.JoinRight
import all MWZ.JoinScale
import all MWZ.JoinShape
import all MWZ.JoinTotal
import all MWZ.SwitchAnswer
import all MWZ.SwitchEnd
import all MWZ.SwitchFold
import all MWZ.SwitchLimit
import all MWZ.SwitchOrders
import all MWZ.SwitchPhysical
import all MWZ.SwitchPowers
import all MWZ.SwitchProject
import all MWZ.SwitchRead
import all MWZ.SwitchRoute
import all MWZ.SwitchSample
import all MWZ.SwitchSum
import all MWZ.SwitchTotal
import all MWZ.RawAttach
import all MWZ.RawBlock
import all MWZ.RawCut
import all MWZ.RawEmit
import all MWZ.RawInside
import all MWZ.RawLarge
import all MWZ.RawLimit
import all MWZ.RawOrder
import all MWZ.RawPhysical
import all MWZ.RawScale
import all MWZ.RawSum
import all MWZ.RawTags
import all MWZ.RawTotal
import all MWZ.RawWave
import all MWZ.RawZero
import all MWZ.JetBare
import all MWZ.JetFold
import all MWZ.JetLarge
import all MWZ.JetMoment
import all MWZ.JetMove
import all MWZ.JetPower
import all MWZ.JetRatio
import all MWZ.JetSignal
import all MWZ.JetTotal
import all MWZ.JetWindow
import all MWZ.EndAverage
import all MWZ.EndBoth
import all MWZ.EndBranch
import all MWZ.EndDirect
import all MWZ.EndJoin
import all MWZ.EndLater
import all MWZ.EndLocal
import all MWZ.EndMask
import all MWZ.EndMean
import all MWZ.EndMix
import all MWZ.EndPair
import all MWZ.EndRegions
import all MWZ.EndRule
import all MWZ.EndSmall
import all MWZ.EndTotal
import all MWZ.PastAnswer
import all MWZ.PastBounds
import all MWZ.PastCarrier
import all MWZ.PastDirect
import all MWZ.PastEnd
import all MWZ.PastGap
import all MWZ.PastIBP
import all MWZ.PastKernel
import all MWZ.PastLater
import all MWZ.PastLeg
import all MWZ.PastMean
import all MWZ.PastMeasure
import all MWZ.PastMixed
import all MWZ.PastMode
import all MWZ.PastPair
import all MWZ.PastPower
import all MWZ.PastRegions
import all MWZ.PastRemain
import all MWZ.PastRight
import all MWZ.PastSmall
import all MWZ.PastTail
import all MWZ.PastTotal
import all MWZ.PastTriangle
import all MWZ.TiltArm
import all MWZ.TiltCoefficient
import all MWZ.TiltDegree
import all MWZ.TiltGlobal
import all MWZ.TiltHalf
import all MWZ.TiltLate
import all MWZ.TiltLimit
import all MWZ.TiltMeasure
import all MWZ.TiltOrder
import all MWZ.TiltOrigin
import all MWZ.TiltRelease
import all MWZ.TiltTags
import all MWZ.TiltTotal
import all MWZ.TiltTrees
import all MWZ.TiltWave
import all MWZ.TiltWeight
import all MWZ.BoxGraphs
import all MWZ.BoxHard
import all MWZ.BoxLimit
import all MWZ.BoxMoving
import all MWZ.BoxSoft
import all MWZ.BoxTotal
import all MWZ.AttachB
import all MWZ.AttachBoth
import all MWZ.AttachC
import all MWZ.AttachCIntegral
import all MWZ.AttachClip
import all MWZ.AttachContact
import all MWZ.AttachConvolution
import all MWZ.AttachE
import all MWZ.AttachFlip
import all MWZ.AttachHard
import all MWZ.AttachMix
import all MWZ.AttachPath
import all MWZ.AttachRead
import all MWZ.AttachShape
import all MWZ.AttachShift
import all MWZ.AttachSoft
import all MWZ.AttachSum
import all MWZ.AttachSweep
import all MWZ.AttachTest
import all MWZ.AttachTotal
import all MWZ.AttachWeights
import all MWZ.TriadGraphs
import all MWZ.TriadModes
import all MWZ.TriadOrdered
import all MWZ.TriadOuter
import all MWZ.TriadProbe
import all MWZ.TriadRead
import all MWZ.TriadResults
import all MWZ.TriadSoft
import all MWZ.TriadSum
import all MWZ.TriadTotal
import all MWZ.LineBlock
import all MWZ.LineCharge
import all MWZ.LineEntry
import all MWZ.LineError
import all MWZ.LineExtract
import all MWZ.LineLimit
import all MWZ.LineLocal
import all MWZ.LinePaper
import all MWZ.LineRatio
import all MWZ.LineRaw
import all MWZ.LineSeparate
import all MWZ.LineSource
import all MWZ.LineStages
import all MWZ.LineThree
import all MWZ.LineTotal
import all MWZ.SpectrumPaper
import all MWZ.SpectrumLarge
import all MWZ.SpectrumRate
import all MWZ.SpectrumSqueezed
import all MWZ.SpectrumAverage
import all MWZ.SpectrumEmit
import all MWZ.SpectrumGate
import all MWZ.SpectrumGrowth
import all MWZ.SpectrumIterated
import all MWZ.SpectrumMass
import all MWZ.SpectrumMatch
import all MWZ.SpectrumOrder
import all MWZ.SpectrumRead
import all MWZ.SpectrumRight
import all MWZ.SpectrumShape
import all MWZ.SpectrumTags
import all MWZ.SpectrumTail
import all MWZ.SpectrumTest
import all MWZ.SpectrumTotal
import all MWZ.SpectrumUnique
import all MWZ.SpectrumWindow
import all MWZ.SpanAbel
import all MWZ.SpanControl
import all MWZ.SpanEnvelope
import all MWZ.SpanGrowth
import all MWZ.SpanInner
import all MWZ.SpanMeasure
import all MWZ.SpanPast
import all MWZ.SpanPull
import all MWZ.SpanRatio
import all MWZ.SpanRemoval
import all MWZ.SpanTags
import all MWZ.SpanTail
import all MWZ.SpanTest
import all MWZ.SpanTotal
import all MWZ.SpanWeights
import all MWZ.MeanChart
import all MWZ.MeanCompact
import all MWZ.MeanControl
import all MWZ.MeanJoint
import all MWZ.MeanMode
import all MWZ.MeanRatio
import all MWZ.MeanRead
import all MWZ.MeanResult
import all MWZ.MeanScaling
import all MWZ.MeanShared
import all MWZ.MeanSource
import all MWZ.MeanTotal
import all MWZ.MeanTransport
import all MWZ.MeanTwo
import all MWZ.MeanWeights
import all MWZ.MeanWindow
import all MWZ.TraceAttach
import all MWZ.TraceDirect
import all MWZ.TraceEnd
import all MWZ.TraceIntegral
import all MWZ.TraceLimit
import all MWZ.TraceLine
import all MWZ.TracePower
import all MWZ.TraceResult
import all MWZ.TraceSmall
import all MWZ.TraceSum
import all MWZ.TraceWave
import all MWZ.OrderAll
import all MWZ.OrderCases
import all MWZ.OrderClean
import all MWZ.OrderContract
import all MWZ.OrderDirect
import all MWZ.OrderEdge
import all MWZ.OrderFold
import all MWZ.OrderJump
import all MWZ.OrderLedger
import all MWZ.OrderMerge
import all MWZ.OrderResult
import all MWZ.OrderRoute
import all MWZ.OrderSwitch
import all MWZ.FluxCancel
import all MWZ.FluxAnswer
import all MWZ.FluxEnd
import all MWZ.FluxFrequency
import all MWZ.FluxLayout
import all MWZ.FluxMode
import all MWZ.FluxMoment
import all MWZ.FluxPair
import all MWZ.FluxResult
import all MWZ.FluxRight
import all MWZ.FluxShift
import all MWZ.FluxValue
import all MWZ.FluxWeights
import all MWZ.LocalAngle
import all MWZ.LocalBound
import all MWZ.LocalColumn
import all MWZ.LocalEnds
import all MWZ.LocalMatch
import all MWZ.LocalPaper
import all MWZ.LocalPhysical
import all MWZ.LocalResult
import all MWZ.LocalSplit
import all MWZ.LocalTwice
import all MWZ.PhaseLine
import all MWZ.PhaseRectangle
import all MWZ.PhaseEnd
import all MWZ.PhaseAngle
import all MWZ.PhaseChannel
import all MWZ.PhaseCompact
import all MWZ.PhaseConclusion
import all MWZ.PhaseExamples
import all MWZ.PhaseGeometry
import all MWZ.PhaseLimit
import all MWZ.PhaseOther
import all MWZ.PhasePeriod
import all MWZ.PhasePhysical
import all MWZ.PhaseRHS
import all MWZ.PhaseRead
import all MWZ.PhaseResult
import all MWZ.PhaseSample
import all MWZ.PhaseTie
import all MWZ.MoveAction
import all MWZ.MoveAngle
import all MWZ.MoveBracket
import all MWZ.MoveCarrier
import all MWZ.MoveClock
import all MWZ.MoveContact
import all MWZ.MoveData
import all MWZ.MoveFlux
import all MWZ.MoveGradient
import all MWZ.MoveHalf
import all MWZ.MoveNonlocal
import all MWZ.MoveOuter
import all MWZ.MovePaper
import all MWZ.MovePhase
import all MWZ.MoveResult
import all MWZ.MoveSignal
import all MWZ.MoveSource
import all MWZ.MoveSpatial
import all MWZ.MoveSwitch
import all MWZ.MoveVertex
import all MWZ.CutTest
import all MWZ.CutSpecial
import all MWZ.CutClock
import all MWZ.CutComparison
import all MWZ.CutConj
import all MWZ.CutDirect
import all MWZ.CutExact
import all MWZ.CutFinite
import all MWZ.CutFold
import all MWZ.CutFull
import all MWZ.CutIBP
import all MWZ.CutJump
import all MWZ.CutKernel
import all MWZ.CutLate
import all MWZ.CutLedger
import all MWZ.CutLeg
import all MWZ.CutOrder
import all MWZ.CutPast
import all MWZ.CutRay
import all MWZ.CutRead
import all MWZ.CutScale
import all MWZ.CutSew
import all MWZ.CutSignal
import all MWZ.CutSource
import all MWZ.CutTotal
import all MWZ.CutTrace
import all MWZ.CutTurn
import all MWZ.CutUnits
import all Clock.Abel
import all Clock.AbelAverage
import all Clock.Accuracy
import all Clock.Amplitudes
import all Clock.BDMode
import all Clock.BDModeArcs
import all Clock.BDModeBoundary
import all Clock.BDModeEquation
import all Clock.BDModeGaussian
import all Clock.BDModeKernel
import all Clock.BDModeReal
import all Clock.BDModeRemainder
import all Clock.BDModeReverse
import all Clock.BDModeSaddle
import all Clock.BDModeTall
import all Clock.BDModeTallBase
import all Clock.BDModeTallDrive
import all Clock.BDModeUnique
import all Clock.BDModeVacuum
import all Clock.BDModeWightman
import all Clock.BDModeWindow
import all Clock.Base
import all Clock.Branches
import all Clock.Bridge
import all Clock.Bulk
import all Clock.ClosedTime
import all Clock.CollapsedEndpoints
import all Clock.RawPair
import all Clock.CommonLate
import all Clock.OrderedExchange
import all Clock.ContactAverage
import all Clock.ContactFlux
import all Clock.ContactSurface
import all Clock.Continue
import all Clock.ContourSum
import all Clock.Contractions
import all Clock.Convolution
import all Clock.Derivative
import all Clock.Dips
import all Clock.EdgeTwo
import all Clock.EdgeTwoFinal
import all Clock.EdgeTwoInitial
import all Clock.EnergyRead
import all Clock.Exchange
import all Clock.Frobenius
import all Clock.Future
import all Clock.Green
import all Clock.Hankel
import all Clock.HardEnergySource
import all Clock.HardLine
import all Clock.HardResponse
import all Clock.HardSmooth
import all Clock.HardStability
import all Clock.HardStabilityApprox
import all Clock.HardStabilityLimit
import all Clock.HardStabilityResponse
import all Clock.HardTail
import all Clock.HardTailAsymptotic
import all Clock.HardTailDamping
import all Clock.HardTailFuture
import all Clock.HardTailGauge
import all Clock.HardTailLimit
import all Clock.HardTailMaximum
import all Clock.HardTailODE
import all Clock.HardTailReduction
import all Clock.HardTailResponse
import all Clock.HardTailSource
import all Clock.InIn
import all Clock.Individual
import all Clock.Initial
import all Clock.InitialAbel
import all Clock.InitialAbelPlus
import all Clock.InitialAlgebra
import all Clock.InitialDiagonal
import all Clock.InitialEdge
import all Clock.InitialFamily
import all Clock.InitialLimit
import all Clock.InitialMode
import all Clock.InitialSurface
import all Clock.InitialTail
import all Clock.Interference
import all Clock.Laplace
import all Clock.Leading
import all Clock.Localization
import all Clock.Manuscript
import all Clock.Match
import all Clock.MeasuredEquation
import all Clock.MeasuredTriangle
import all Clock.Mellin
import all Clock.Mixed
import all Clock.MixedInsertion
import all Clock.ModeEnergy
import all Clock.Moduli
import all Clock.MomentBounds
import all Clock.Moments
import all Clock.Normalize
import all Clock.OrderedTail
import all Clock.OrderedTailKernel
import all Clock.OrderedTailLimit
import all Clock.OrderedTailSignal
import all Clock.OrderedTailTest
import all Clock.Ordering
import all Clock.OuterCut
import all Clock.OuterCutFuture
import all Clock.OuterCutLimit
import all Clock.OuterCutPast
import all Clock.PairContact
import all Clock.PairFlux
import all Clock.PairShift
import all Clock.Paper
import all Clock.Past
import all Clock.Phase
import all Clock.Physical
import all Clock.PhysicalHard
import all Clock.Reading
import all Clock.RealTime
import all Clock.Regular
import all Clock.ResponseIntegral
import all Clock.RoutedSK
import all Clock.Routing
import all Clock.ShiftEndpoint
import all Clock.ShiftWindow
import all Clock.Short
import all Clock.ShortMode
import all Clock.ShortSurface
import all Clock.Signals
import all Clock.Soft
import all Clock.SoftMixing
import all Clock.SoftRetarded
import all Clock.SoftRetardedAbel
import all Clock.SoftRetardedBD
import all Clock.SoftRetardedContour
import all Clock.SoftRetardedFull
import all Clock.SoftRetardedGlobal
import all Clock.SoftRetardedHard
import all Clock.SoftRetardedLate
import all Clock.SoftRetardedMatch
import all Clock.SoftRetardedPair
import all Clock.SoftRetardedPast
import all Clock.SoftRetardedScale
import all Clock.SoftRetardedShift
import all Clock.SoftRetardedWeighted
import all Clock.SoftTime
import all Clock.SurfaceAssembly
import all Clock.Triangle
import all Clock.Truncation
import all Clock.UniformFuture
import all Clock.UniformFutureBounds
import all Clock.UniformFutureEstimate
import all Clock.UniformFutureFlux
import all Clock.UniformFutureLimit
import all Clock.UniformFutureTerm
import all Clock.Vacuum
import all Clock.Velocity
import all Clock.Vertices
import all Clock.Wightman
import all MWZ.Action
import all MWZ.Background
import all MWZ.Classification
import all MWZ.Dyson
import all MWZ.FiniteContour
import all MWZ.FiniteContourLine
import all MWZ.FromAction
import all MWZ.Higher
import all MWZ.Integrals
import all MWZ.Light
import all MWZ.Measured
import all MWZ.Modes
import all MWZ.Signals
import all MWZ.Trees
import all Clock.CollapsedWave
import all Clock.CommonMoment
import all Clock.ExternalFactors
import all Clock.ImaginaryPhase
import all Clock.ManuscriptWave
import all Clock.MomentumWave
import all Clock.ReadWave
import all Clock.Resonance
import all Clock.Signed
import all Clock.UnitPhase
import all Clock.WaveMatch
import all Clock.Waveforms
import all MWZ.Waveforms
import all MWZ.Waves
import all Clock.AppendixA
import all Clock.AppendixB
import all Clock.AppendixC
import all Clock.Attractor
import all Clock.Canonical
import all Clock.ComponentRates
import all Clock.Curvature
import all Clock.ExternalLimit
import all Clock.FiniteBound
import all Clock.FiniteResponse
import all Clock.FullProjection
import all Clock.HardQuadrature
import all Clock.Oscillators
import all Clock.Shapes
import all Clock.SharedHard
import all Clock.SharedTime
import all Clock.SharedWave
import all Clock.SoftWindow
import all Clock.SumFrequency
import all Clock.TimeWave
import all Clock.UniformSoft
import all MWZ.BackgroundSolution
import all MWZ.FiniteCollapsed
import all MWZ.FiniteSingle
import all MWZ.FiniteSqueezed
import all MWZ.FourierDensity
import all MWZ.FreeModes
import all MWZ.FullProjection
import all MWZ.PhysicalLegs
import all MWZ.Principles
import all MWZ.Quantization
import all MWZ.SharedWave
import all Clock.FiniteMatch
import all Clock.ManuscriptFinite
import all MWZ.ExternalPower
import all MWZ.Predictions
import all MWZ.WordCheck
import all MWZ.WindowOrder
import all MWZ.WindowVertex
import all MWZ.WindowMeasure
import all MWZ.WindowDiagrams
import all MWZ.WindowTaylor
import all MWZ.WindowRouting
import all MWZ.WindowPicks
import all MWZ.WindowFamily
import all MWZ.WindowPhysical
import all MWZ.WindowCross
import all MWZ.WindowSection
import all MWZ.SectionSix
import all MWZ.HardPairLimit
import all MWZ.OriginalDecay
import all MWZ.OriginalVertex
import all MWZ.OriginalAction
import all MWZ.OriginalTrees
import all MWZ.OriginalSoft
import all MWZ.OriginalModel
import all MWZ.OriginalExtract
import all MWZ.OriginalExchange
import all MWZ.WindowSoft
import all MWZ.WindowApply
import all MWZ.EndpointInputs
import all MWZ.OriginalCheck
import all MWZ.LateTools
import all MWZ.LateLight
import all MWZ.LateVertex
import all MWZ.LateSum
import all MWZ.LateKernel
import all MWZ.LateMeasure
import all MWZ.LateLimit
import all MWZ.LateClasses
import all MWZ.LateTotal
import all MWZ.LinkArm
import all MWZ.LinkBox
import all MWZ.LinkCertificate
import all MWZ.LinkChannels
import all MWZ.LinkClasses
import all MWZ.LinkCollect
import all MWZ.LinkContact
import all MWZ.LinkCross
import all MWZ.LinkFace
import all MWZ.LinkFourth
import all MWZ.LinkFull
import all MWZ.LinkGroup
import all MWZ.LinkLate
import all MWZ.LinkLedger
import all MWZ.LinkPath
import all MWZ.LinkPlan
import all MWZ.LinkRegroup
import all MWZ.LinkSolve
import all MWZ.LinkSum
import all MWZ.LinkTips
import all MWZ.LinkVertex
import all MWZ.RotArms
import all MWZ.RotClosed
import all MWZ.RotContact
import all MWZ.RotGreen
import all MWZ.RotLight
import all MWZ.RotLimit
import all MWZ.RotSK
import all MWZ.RotSum
import all MWZ.RotTree
import all MWZ.RotatedLate
import all MWZ.OrigActionEnd
import all MWZ.BridgeSum
import all MWZ.BDAbel
import all MWZ.BDEnvelope
import all MWZ.BDExterior
import all MWZ.BDGlobal
import all MWZ.BDHalves
import all MWZ.BDJumps
import all MWZ.BDKernel
import all MWZ.BDLink
import all MWZ.BDMass
import all MWZ.BDMean
import all MWZ.BDOriginal
import all MWZ.BDPair
import all MWZ.BDPast
import all MWZ.BDProduct
import all MWZ.BDSeparate
import all MWZ.BDSources
import all MWZ.BDTotal
import all MWZ.BDKick
import all MWZ.BDMoving
import all MWZ.BDCommon
import all MWZ.BDOrdered
import all MWZ.BDWave
import all MWZ.OrigCurrent
import all MWZ.OrigFlux
import all MWZ.OrigFuture
import all MWZ.OrigLeading
import all MWZ.OrigOrdered
import all MWZ.OrigPast
import all MWZ.OrigPlain
import all MWZ.OrigRatios
import all MWZ.OrigRead
import all MWZ.OrigSeam
import Lean

/-! A syntactic dependency check for the two section 6 entry points.
Inspect types and proof terms, including private declarations. The traversal
follows Clock and MWZ to the three named library results. For the separate axiom check use Lean/MWZ.lean. -/
open Lean Elab Command
private def mwzDependencies (env : Environment) (roots : List Name) : CommandElabM NameSet := do
  let mut todo := roots
  let mut seen : NameSet := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    let userName := privateToUserName n
    if [`VariationOfParameters.reconstruct, `Cosmology.Inflation.Massive.Schlafli.quadratic_error, `TransportEstimate.control].contains userName then
      seen := seen.insert userName
      continue
    unless (`Clock).isPrefixOf userName || (`MWZ).isPrefixOf userName || (`Shared).isPrefixOf userName do continue
    seen := seen.insert n
    let some info := env.checked.get.find? n | throwError "unknown {n}"
    if let .inductInfo i := info then todo := i.ctors ++ todo
    if let some v := info.value? true then todo := v.getUsedConstants.toList ++ todo
    todo := info.type.getUsedConstants.toList ++ todo
  return seen

set_option maxHeartbeats 600000 in
run_cmd do
  let env ← getEnv
  let roots := [`MWZ.clocks, `Clock.Paper.clocks, `Clock.Paper.physical_coefficients,
    `Clock.Bulk.SK.response_integral, `Clock.Paper.soft_lines, `Clock.Paper.ordered_limit]
  let deps ← roots.mapM fun n => mwzDependencies env [n]
  logInfo m!"Columns: {roots}"
  let checks := [`MWZ.exchange_classes, `MWZ.Classification.Data.full_expansion,
    `MWZ.Classification.exchanges, `MWZ.Dyson.measuredLine_eval, `MWZ.Dyson.hardMix_eq,
    `Clock.BD.Schlafli.late_of_free, `Clock.BD.Schlafli.integrated_split,
    `Clock.Bulk.SK.PairFlux.equal_pair, `Clock.Bulk.SoftRetarded.physical_lines,
    `Clock.Bulk.SoftRetarded.outer_errors, `Clock.Bulk.SoftRetarded.moment_agreement,
    `Clock.InIn.Ordered.difference_eval, `Clock.Bulk.SK.read_triangle_integrals,
        `Clock.Paper.measured_total, `Clock.Paper.graphSum_eq,
        `Clock.Bulk.SK.Triangle.fullGraphs_eq, `Clock.Bulk.SK.Triangle.incoming_eq,
        `Clock.Bulk.SK.Triangle.returning_eq, `Clock.Bulk.shiftError_zero,
    `Clock.Bulk.SK.OuterCut.cut, `Clock.Bulk.SK.read_edge₂, `Clock.Bulk.SK.response_integral,
    `Clock.Bulk.SK.boundary, `Clock.Bulk.SK.uniform_energy_source, `Clock.Bulk.Energy.stable_response,
    `Clock.Bulk.Sample.energy_ode, `Clock.Bulk.SK.Initial.lower_zero, `Clock.Bulk.SK.upper_zero_uniform,
    `MWZ.Action.from_original, `MWZ.Action.vertices, `MWZ.Light.free_eom, `MWZ.Dyson.order_eq,
    `MWZ.couplings, `MWZ.localGraph_eq, `MWZ.diagramD_eq, `Clock.Paper.clocks,
    `Clock.Paper.reductions, `Clock.Paper.physical_coefficients, `Clock.Paper.saddle,
    `Clock.Paper.responseLaw, `Clock.Bulk.TwoMoments, `Clock.Bulk.Matched, `Clock.Bulk.Centered]
  for n in checks do
    unless env.contains n do throwError "Unknown name: {n}"
    let line := String.intercalate " " (deps.map fun d => if d.contains n then "Y" else ".")
    logInfo m!"{line}  {n}"
  for d in deps.take 2 do
    for n in [`Clock.Paper.saddle, `Clock.Paper.responseLaw, `Clock.Bulk.TwoMoments,
        `Clock.Bulk.Matched, `Clock.Bulk.Centered, `Clock.Bulk.Localizes] do
      if d.contains n then throwError "Unexpected localization dependency {n}"
    for n in [`Clock.BD.Schlafli.late_of_free, `Clock.BD.Schlafli.integrated_split,
        `Clock.Bulk.SK.PairFlux.equal_pair, `Clock.Bulk.SoftRetarded.physical_lines,
        `Clock.Bulk.SoftRetarded.outer_errors, `Clock.Bulk.SoftRetarded.moment_agreement,
        `Clock.InIn.Ordered.difference_eval, `Clock.Bulk.SK.read_triangle_integrals,
        `Clock.Paper.measured_total, `Clock.Paper.graphSum_eq,
        `Clock.Bulk.SK.Triangle.fullGraphs_eq, `Clock.Bulk.SK.Triangle.incoming_eq,
        `Clock.Bulk.SK.Triangle.returning_eq, `Clock.Bulk.shiftError_zero,
        `Clock.Bulk.SK.OuterCut.cut, `Clock.Bulk.SK.read_edge₂, `Clock.Bulk.SK.response_integral,
        `Clock.Bulk.SK.boundary, `Clock.Bulk.SK.uniform_energy_source,
        `Clock.Bulk.Energy.stable_response, `Clock.Bulk.Sample.energy_ode,
        `Clock.Bulk.SK.Initial.lower_zero, `Clock.Bulk.SK.upper_zero_uniform] do
      unless d.contains n do throwError "Missing derivation {n}"
  for n in [`MWZ.Classification.exchanges, `MWZ.Classification.Data.full_expansion,
      `MWZ.Dyson.measuredLine_eval, `MWZ.Dyson.hardMix_eq] do
    unless deps.head!.contains n do throwError "Missing Physlib derivation {n}"
  let waves ← [`MWZ.waveforms, `Clock.Paper.waveforms].mapM fun n => mwzDependencies env [n]
  for d in waves do
    for n in [`Clock.imaginary_phase, `Clock.EulerPhase.phase_bound,
        `Clock.BD.gamma_part_limit, `Clock.BD.joint_complex, `Clock.BD.three_complex,
        `Clock.Paper.sum_complex, `Clock.Paper.graphSum_eval, `Clock.Paper.graphSum_eq,
        `Clock.Paper.match_collapsed, `Clock.Paper.match_squeezed, `Clock.Paper.match_single,
        `Clock.Paper.rotate_error, `Clock.Paper.timeEnd_eq, `Clock.Paper.mixedWindow_eq,
        `Clock.Paper.sineCoeff_limit, `Clock.Paper.collapsed_wave_eval,
        `Clock.Paper.single_norm, `Clock.Paper.collapsed_norm, `Clock.Paper.squeezed_norm,
        `Clock.Bulk.SK.response_integral, `Clock.Bulk.SK.read_triangle_integrals,
        `Clock.BD.squeezed_eval, `Clock.InIn.Ordered.readout_zero] do
      unless d.contains n do throwError "Missing waveform derivation {n}"
    for n in [`Clock.Paper.clocks, `Clock.Paper.measured_total, `Clock.BD.three_limit,
        `Clock.phaseShift, `Clock.Paper.saddle] do
      if d.contains n then throwError "Unexpected power or saddle dependency {n}"
  for n in [`MWZ.fourAt_eq, `MWZ.orderPart_eq, `MWZ.reduce_tree, `MWZ.threeAt_eq,
      `MWZ.singleAt_eq, `MWZ.Dyson.measuredAt_eval, `MWZ.Dyson.hardMixAt_factor] do
    unless waves.head!.contains n do throwError "Missing tree-to-waveform derivation {n}"
  logInfo m!"Waveform derivations checked, including phases and all three manuscript expressions"
  let inputs ← mwzDependencies env [`MWZ.Projected.collapsed, `MWZ.Projected.single, `MWZ.Projected.squeezed,
    `Clock.AppendixA.integral, `Clock.Paper.AppendixB.kernels,
    `Clock.Paper.AppendixC.kernels, `MWZ.FiniteCollapsed.kernels, `MWZ.finiteSingle, `MWZ.finitePair,
    `MWZ.FreeModes.Stationary, `MWZ.Action.Euler, `MWZ.sharedThree, `MWZ.sharedSingle,
    `Clock.Paper.collapsedWave, `Clock.Paper.collapsedScan, `Clock.Paper.squeezedAt,
    `Clock.Paper.physicalSingleAt, `Clock.Paper.orientations, `Clock.Paper.singleNorm,
    `Clock.Paper.collapsedNorm, `Clock.Paper.squeezedNorm, `MWZ.singleAt, `MWZ.threeAt,
    `MWZ.fourAt, `MWZ.fourScan, `MWZ.Dyson.measuredAt, `Clock.Paper.graphSum, `Clock.Paper.hardGraphs, `Clock.Paper.collapsed,
    `Clock.Paper.singleSoft, `Clock.Paper.squeezed, `Clock.Bulk.SK.physical,
    `Clock.Bulk.SK.PairFlux.hardVertex, `Clock.Bulk.SoftRetarded.total,
    `MWZ.Dyson.measuredLine, `Clock.Bulk.rawPair, `Clock.Bulk.rawTriangle,
    `MWZ.four, `MWZ.single, `MWZ.three, `MWZ.Couplings]
  for n in inputs.toList do
    if (`Clock.TeX).isPrefixOf (privateToUserName n) then throwError "Unexpected TeX input {n}"
  logInfo m!"Checked {inputs.toList.length} input dependencies including private declarations"

  for root in [`Clock.AppendixA.integral, `Clock.AppendixA.orderedIntegral,
      `MWZ.FiniteCollapsed.kernels, `MWZ.FiniteCollapsed.orderedKernels, `MWZ.Projected.collapsed] do
    let d ← mwzDependencies env [root]
    for n in [`Clock.AppendixA.endFromGraphs, `Clock.AppendixA.pairGraphs,
        `Clock.Bulk.SK.CommonLate.commonBare, `Clock.Bulk.SK.CommonLate.commonDerivative,
        `Clock.Bulk.SK.CommonLate.common, `Clock.Bulk.SK.OuterCut.raw, `Clock.Bulk.charge, `Clock.Bulk.neutral] do
      unless d.contains n do throwError "Missing hard integral {n} in {root}"
    for n in [`Clock.M, `Clock.N, `Clock.V, `Clock.InIn.line, `Clock.Paper.rules,
        `Clock.Paper.hard, `Clock.Paper.printed, `Clock.BD.exchangeSK,
        `Clock.Bulk.SK.PairFlux.extraMix, `Clock.Bulk.shiftSol, `Clock.Bulk.SK.Triangle.outerValue] do
      if d.contains n then throwError "Reduced weight {n} in {root}"
    if root == `MWZ.FiniteCollapsed.orderedKernels then
      for n in [`MWZ.FiniteCollapsed.orderedTrees, `MWZ.FiniteCollapsed.orderIntegral,
          `MWZ.FiniteCollapsed.rawOrder, `MWZ.FiniteCollapsed.ordered, `MWZ.FiniteCollapsed.branches,
          `Clock.InIn.Ordered.test, `MWZ.FiniteCollapsed.entry] do
        unless d.contains n do throwError "Missing time-ordering integral {n} in {root}"
      for n in d.toList do
        if (`Clock.TeX).isPrefixOf (privateToUserName n) then throwError "Unexpected TeX input {n}"
    logInfo m!"Checked integral inputs for {root}"


  let paths : List (Name × List Name) := [
    (`MWZ.Link.common_replacement, [`MWZ.Link.certificate, `MWZ.Link.dyson_limit,
      `MWZ.Late.late_time, `MWZ.Link.difference_full, `MWZ.Link.two_ledgers,
      `MWZ.Link.collapsed_part, `MWZ.Link.pureDyson, `MWZ.Link.otherCollapsed,
      `MWZ.Window.Late.collapsed_internal, `MWZ.Window.Late.sum_entries, `MWZ.Window.Late.leadingOrders]),
    (`MWZ.Original.Bridge.ordered_mixing, [`MWZ.Original.Bridge.ordered_contact,
      `MWZ.Original.Bridge.jump, `MWZ.Original.Bridge.from_action,
      `MWZ.Original.Bridge.on_piece, `MWZ.Original.mix_eq, `MWZ.Action.original]),
    (`MWZ.Original.Bridge.direct_action, [`MWZ.Original.direct_eq, `MWZ.Action.original]),
    (`MWZ.Original.Bridge.cubic_action, [`MWZ.Original.current_eq, `MWZ.Action.original]),
    (`MWZ.Original.Bridge.restored, [`MWZ.Original.Bridge.exchange_eq, `MWZ.Original.Bridge.raw_reads,
      `MWZ.Original.Bridge.read_direct, `MWZ.Original.Bridge.read_hard]),
    (`MWZ.Original.Bridge.summed, [
      `MWZ.Original.Bridge.leading, `MWZ.Original.Bridge.weights_eq,
      `MWZ.Original.Bridge.exchange_eq, `MWZ.Original.Bridge.raw_reads,
      `MWZ.Original.Bridge.endpoint_eq, `MWZ.Original.Bridge.split_raw,
      `MWZ.Original.Bridge.read_top, `MWZ.Original.Bridge.Past.initial_zero,
      `MWZ.Original.Bridge.Past.resolve_pulse, `MWZ.Original.Bridge.read_direct,
      `MWZ.Original.Bridge.direct_density, `MWZ.Original.Bridge.read_hard,
      `MWZ.Original.Bridge.hard_eval, `MWZ.Original.Bridge.branch_eval,
      `MWZ.Original.Bridge.joined, `MWZ.Original.Bridge.current_ibp,
      `MWZ.Original.Bridge.vertex_eq, `MWZ.Original.Bridge.eom,
      `MWZ.Original.Bridge.phases, `Clock.Bulk.SK.CommonLate.read_common_N,
      `Clock.Bulk.SK.PairFlux.read_contraction, `Clock.Bulk.SK.OuterCut.finite,
      `Clock.Bulk.SK.CommonLate.edge_zero, `Clock.both_bases]),
    (`MWZ.Original.Bridge.from_action, [
      `MWZ.Original.Bridge.mixing_ibp, `MWZ.Original.Bridge.opposite,
      `MWZ.Original.Bridge.ibp, `MWZ.Original.Bridge.eom,
      `MWZ.Original.mix_eq, `MWZ.Original.odd_eq,
      `MWZ.Action.original]),
    (`MWZ.Original.Bridge.ordered_contact, [
      `MWZ.Original.Bridge.weak, `MWZ.Original.Bridge.jump,
      `MWZ.Original.Bridge.ibp, `MWZ.Original.Bridge.eom,
      `MWZ.Original.Bridge.phases, `MWZ.Original.rotate_derivative]),
    (`MWZ.Original.Bridge.upper_zero, [
      `MWZ.Original.Bridge.late_surface, `MWZ.Original.Bridge.future_zero,
      `MWZ.Original.Bridge.soft_falls, `Clock.Bulk.glue]),
    (`MWZ.Original.Bridge.early_zero, [
      `Clock.BD.Schlafli.global_bound]),
    (`MWZ.Link.certificate, [
      `MWZ.Link.both_channels, `MWZ.Link.dyson_limit,
      `MWZ.Late.late_time]),
    (`MWZ.Window.Late.moving_cut, [`MWZ.Window.Late.collapsed_internal, `MWZ.Window.Late.routes,
      `MWZ.Window.Late.sum_entries, `MWZ.Window.Late.entry, `MWZ.Window.Late.permute,
      `MWZ.Window.Late.classes, `MWZ.Window.from_action, `MWZ.Window.diagramA,
      `MWZ.Window.diagramB, `MWZ.Window.diagramC, `MWZ.Window.Late.control,
      `MWZ.Window.Late.uniform, `MWZ.Window.Late.finite, `MWZ.Window.Late.envOne,
      `MWZ.Window.Late.covers, `MWZ.Window.Late.kernelA, `MWZ.Window.Late.kernelB,
      `MWZ.Window.Late.kernelC, `MWZ.Window.Late.join_bound, `MWZ.Window.Late.half_bound,
      `MWZ.Window.Late.laterL, `MWZ.Window.Late.laterR, `MWZ.Window.Late.direct_ok,
      `MWZ.Window.Late.mid_ok, `MWZ.Window.Late.mix_ok, `MWZ.Window.Late.legs,
      `MWZ.Window.Late.soft, `Clock.BD.Schlafli.quadratic_error]),

    (`MWZ.Original.action_exchange, [`MWZ.Action.original, `MWZ.Original.expand,
      `MWZ.Original.mix_eq, `MWZ.Original.direct_eq, `MWZ.Original.current_eq,
      `MWZ.Original.mixed_pair, `MWZ.Original.vertex_bounds, `MWZ.Original.light_dot,
      `MWZ.Original.heavy_dot, `MWZ.Original.massive_ok, `MWZ.Original.Falls.integrable,
      `MWZ.Original.common_limit]),
    (`MWZ.Original.direct_product, [`MWZ.Action.original, `MWZ.Original.cross_eq, `MWZ.Original.direct_eq]),
    (`MWZ.Original.from_action, [`MWZ.Action.original, `MWZ.Original.expand, `MWZ.Original.contraction,
      `MWZ.Original.fourier, `MWZ.Original.block_bound, `MWZ.Original.light_dot,
      `MWZ.Original.heavy_dot, `MWZ.Original.rotate_derivative, `MWZ.Original.Falls.integrable]),
    (`MWZ.Original.exchange, [`MWZ.Original.diagrams, `MWZ.Original.safe, `MWZ.Original.common_limit,
      `MWZ.Original.light_ok, `MWZ.Original.massive_ok, `MWZ.Original.direct_bound,
      `MWZ.Original.mixing_bound, `MWZ.Original.current_bound, `MWZ.Original.Falls.integrable]),
    (`MWZ.Original.direct_soft, [`MWZ.Original.source_ok, `MWZ.Original.Falls.integrable,
      `Clock.BD.Schlafli.integrated_split, `Clock.BD.Schlafli.halfline_error]),
    (`MWZ.Window.internal_soft, [`MWZ.Window.from_action, `MWZ.Window.estimate, `MWZ.Window.line_bound,
      `MWZ.Window.softA, `MWZ.Window.softB, `MWZ.Window.softC, `MWZ.Window.diagramA,
      `MWZ.Window.diagramB, `MWZ.Window.diagramC, `Clock.BD.Schlafli.quadratic_error]),
    (`MWZ.Window.pair_limit, [`MWZ.Window.polynomial_error, `MWZ.Window.pair_bound, `MWZ.Window.soft_gap]),
    (`MWZ.Endpoints.hard_both, [`Clock.AppendixA.readPair, `Clock.Bulk.SK.CommonLate.read_common_M,
      `Clock.Bulk.SK.CommonLate.read_common_N, `Clock.Bulk.SK.CommonLate.edge_zero]),
    (`MWZ.Endpoints.soft, [`Clock.Paper.uniform_soft, `Clock.Bulk.SoftRetarded.OuterBound.joint]),
    (`MWZ.Endpoints.balanced, [`MWZ.Endpoints.finite_part, `Clock.InIn.inin_eq,
      `Clock.InIn.channel_eval, `Clock.InIn.End.eval]),
    (`MWZ.FiniteCollapsed.ordered_finite, [`MWZ.FiniteCollapsed.orderedKernels_eq,
      `MWZ.FiniteCollapsed.orderedTrees_eq, `MWZ.FiniteCollapsed.trees_eq, `MWZ.FiniteCollapsed.ordered_eq,
      `MWZ.FiniteCollapsed.reverse_projected, `MWZ.reduce_tree,
      `Clock.Paper.FiniteMatch.collapsed_ordered, `Clock.InIn.Ordered.commutator_eq,
      `Clock.InIn.Ordered.readout_zero, `Clock.InIn.Ordered.commutator_no_clock,
      `Clock.InIn.Ordered.offDiagonal_eq, `Clock.Bulk.SK.OuterCut.cut, `Clock.AppendixA.readPair,
      `Clock.Bulk.SK.CommonLate.read_common_M,
      `Clock.Bulk.SK.CommonLate.read_common_N, `Clock.Bulk.SK.CommonLate.edge_zero,
      `Clock.Bulk.SK.CommonLate.common_eq, `Clock.Bulk.SK.CommonLate.charge_ok,
      `Clock.Bulk.SK.CommonLate.velocity_ok, `Clock.Bulk.SK.OuterCut.finite,
      `Clock.Bulk.SK.PairFlux.read_raw_M, `Clock.Bulk.SK.PairFlux.read_raw_N, `Clock.TeX.collapsedFinite]),
    (`MWZ.FiniteCollapsed.ordered_leading, [`MWZ.FiniteCollapsed.ordered_finite,
      `Clock.AppendixA.leading, `Clock.TeX.collapsedWave]),
    (`MWZ.Projected.finite, [`MWZ.model_inputs, `MWZ.FreeModes.power_limit,
      `MWZ.FiniteCollapsed.reverse_projected, `MWZ.single_quadrature, `MWZ.finitePair_eval,
      `MWZ.FiniteCollapsed.finite, `Clock.AppendixA.finite, `Clock.AppendixA.exchangeFromGraphs_eq,
      `Clock.AppendixA.readPair, `Clock.Bulk.SK.CommonLate.read_common_M,
      `Clock.Bulk.SK.CommonLate.read_common_N, `Clock.Bulk.SK.CommonLate.edge_zero,
      `Clock.Bulk.SK.CommonLate.common_eq, `Clock.Bulk.SK.CommonLate.charge_ok,
      `Clock.Bulk.SK.CommonLate.velocity_ok, `Clock.Bulk.SK.OuterCut.finite,
      `Clock.Bulk.SK.PairFlux.read_raw_M, `Clock.Bulk.SK.PairFlux.read_raw_N,
      `Clock.Bulk.SK.OuterCut.cut,
      `Clock.TeX.collapsedFinite, `Clock.TeX.singleFinite, `Clock.TeX.squeezedFinite]),
    (`MWZ.model_inputs, [`MWZ.Action.background_solution, `MWZ.Action.euler_iff,
      `MWZ.FreeModes.quantization, `MWZ.FreeModes.stationary_iff, `MWZ.FreeModes.physical_legs,
      `Clock.Bulk.canonical_amplitude, `Clock.Bulk.canonical_two_point]),
    (`MWZ.collapsed_leading, [`MWZ.FiniteCollapsed.finite, `MWZ.FiniteCollapsed.kernels_eq,
      `MWZ.reduce_tree, `Clock.AppendixA.finite, `Clock.BD.exchangeSK_eval, `Clock.AppendixA.leading,
      `Clock.AppendixA.exchangeFromGraphs_eq, `Clock.AppendixA.end_match, `Clock.AppendixA.readPair,
      `Clock.Bulk.SK.CommonLate.read_common_M,
      `Clock.Bulk.SK.CommonLate.read_common_N, `Clock.Bulk.SK.CommonLate.edge_zero,
      `Clock.Bulk.SK.CommonLate.common_eq, `Clock.Bulk.SK.CommonLate.charge_ok,
      `Clock.Bulk.SK.CommonLate.velocity_ok, `Clock.Bulk.SK.OuterCut.finite,
      `Clock.Bulk.SK.PairFlux.read_raw_M, `Clock.Bulk.SK.PairFlux.read_raw_N,
      `Clock.Bulk.SK.OuterCut.cut,
      `Clock.TeX.collapsedWave]),
    (`MWZ.single_leading, [`MWZ.finiteSingle_eval, `MWZ.Dyson.measuredAt_eq,
      `Clock.Paper.AppendixB.finite, `Clock.Bulk.SK.read_triangle_integrals_finite,
      `Clock.Bulk.SK.triangleLine_quadrature, `Clock.Paper.AppendixB.plus_zero,
      `Clock.Bulk.SK.triangleLine_bound, `Clock.Paper.sum_complex, `Clock.TeX.singleWave]),
    (`MWZ.pair_leading, [`MWZ.finitePair_eval, `MWZ.reduce_tree, `Clock.Paper.AppendixC.finite,
      `Clock.Paper.AppendixC.hard_read, `Clock.Paper.AppendixC.coherent_limit,
      `Clock.TeX.squeezedWave])]
  for (root, required) in paths do
    let d ← mwzDependencies env [root]
    for dep in required do
      unless d.contains dep do throwError "Missing {dep} in {root}"
    logInfo m!"Verified {root} through {required}"

  for n in [`VariationOfParameters.reconstruct, `Cosmology.Inflation.Massive.Schlafli.quadratic_error, `TransportEstimate.control] do
    for d in deps.take 2 do
      unless d.contains n do throwError "Missing local library dependency {n}"
    logInfo m!"Both clock proofs use {n}"
    if n != `Cosmology.Inflation.Massive.Schlafli.quadratic_error then
      for d in waves do
        unless d.contains n do throwError "Missing waveform library dependency {n}"
      logInfo m!"Both waveform proofs use {n}"


/- Both old endpoints must remain available independently. The shared
model theorem has to use both, including the time-ordered hard line. -/
run_cmd do
  let env ← getEnv
  let joint ← mwzDependencies env [`MWZ.SectionSix.finite]
  for d in [`MWZ.Window.from_action, `MWZ.SectionSix.light_modes, `MWZ.Action.settles,
      `MWZ.Projected.finite, `MWZ.FiniteCollapsed.ordered_finite,
      `MWZ.Window.order_to_sk, `MWZ.Window.assemble, `MWZ.Window.integrable_entries,
      `Clock.Bulk.SK.CommonLate.read_common_M, `Clock.Bulk.SK.CommonLate.read_common_N,
      `Clock.Bulk.SK.CommonLate.edge_zero, `Clock.InIn.Ordered.orderedTail_zero,
      `Clock.TeX.collapsedFinite, `Clock.TeX.singleFinite, `Clock.TeX.squeezedFinite] do
    unless joint.contains d do throwError "Missing joint proof dependency {d}"
  -- BackgroundSolution includes a comparison with (2.8) as an output.
  -- No manuscript expression may enter either finite-window integrand.
  let inputs ← mwzDependencies env [`MWZ.Window.orders, `MWZ.Window.integrals,
    `MWZ.Window.Model.BG, `MWZ.Window.Model.m]
  for d in inputs.toList do
    let n := privateToUserName d
    if (`Clock.TeX).isPrefixOf n || (`MWZ.Projected).isPrefixOf n then
      throwError "Unexpected reference in window input {n}"
  let windows ← mwzDependencies env [`MWZ.Window.from_action]
  unless windows.contains `Clock.Paper.background_match do
    throwError "Missing comparison with the background formula"
  for d in windows.toList do
    let n := privateToUserName d
    if ((`Clock.TeX).isPrefixOf n && !(`Clock.TeX.background).isPrefixOf n) || (`MWZ.Projected).isPrefixOf n ||
       (`MWZ.SectionSix).isPrefixOf n then throwError "Unexpected projected input {n}"
  logInfo m!"Verified MWZ.SectionSix.finite with both proofs and common physical inputs."

  let starting ← mwzDependencies env [`MWZ.Original.Bridge.weights]
  for n in starting.toList do
    let u := privateToUserName n
    if (`Clock.TeX).isPrefixOf u || [`Clock.insertion, `Clock.both_bases, `Clock.amplitude,
       `Clock.original, `Clock.N, `Clock.M, `Clock.Paper.rules, `Clock.Paper.printed].contains u then
      throwError "Closed form or manuscript formula in the original integral input: {u}"
  logInfo "Original integral definitions are independent of the printed weights and reduced coefficients."

run_cmd do
  let env ← getEnv
  let orig ← mwzDependencies env [`MWZ.Original.Bridge.leading_four]
  for n in [`MWZ.Original.Bridge.finite_four, `MWZ.Original.Bridge.derivative_unit,
      `MWZ.Original.Bridge.hardScale_eq, `MWZ.Original.Bridge.both_scales, `MWZ.Original.Bridge.Raw.all_hard,
      `MWZ.Original.Bridge.Raw.agree, `MWZ.Original.Bridge.Raw.shared_read, `MWZ.Original.Bridge.Raw.shared_mean, `MWZ.Original.Bridge.Raw.shared_zero, `MWZ.Original.Bridge.Raw.shared_eq, `MWZ.Original.Bridge.Raw.field_bound,
      `MWZ.Original.Bridge.Raw.reads_raw, `MWZ.Original.Bridge.Raw.mean_eval,
      `MWZ.Original.Bridge.Raw.finite, `MWZ.Original.Bridge.Raw.cuts,
      `MWZ.Original.Bridge.Raw.raw_eq, `MWZ.Original.Bridge.Raw.same_eval,
      `MWZ.Original.Bridge.Raw.single, `MWZ.Original.Bridge.jump,
      `MWZ.Original.Bridge.from_action, `MWZ.Original.Bridge.direct_action, `MWZ.Original.Bridge.cubic_action,
      `Clock.Bulk.SK.pair_surfaces_of_pos, `MWZ.Original.Bridge.Past.initial_zero,
      `Clock.Bulk.SK.OuterCut.initial_zero, `Clock.AppendixA.readPair, `Clock.AppendixA.leading] do
    unless orig.contains n do throwError "Missing original end dependency {n}"
    logInfo m!"original wave depends on {n}"
  let both ← mwzDependencies env [`MWZ.Original.Bridge.common_signal]
  for n in [`MWZ.Original.Bridge.ordered_four, `MWZ.Original.Bridge.finite_four,
      `Clock.InIn.Ordered.transfer, `Clock.InIn.Ordered.readout_zero,
      `MWZ.FiniteCollapsed.ordered_finite, `Clock.Paper.FiniteMatch.collapsed_eq] do
    unless both.contains n do throwError "Missing ordered dependency {n}"
    logInfo m!"ordered comparison depends on {n}"
  let links ← mwzDependencies env [`MWZ.Link.remove_past]
  for n in [`MWZ.Link.averaged_replacement, `MWZ.Link.difference_full, `MWZ.Link.certificate,
      `MWZ.Window.Late.Profile.averaged, `MWZ.Window.Late.Profile.bound,
      `MWZ.Window.Late.global_quad, `MWZ.Window.Late.ends, `MWZ.Window.Split.ninety_eight,
      `MWZ.Window.Split.factorize, `MWZ.Window.Split.split_measure,
      `MWZ.Window.Split.separate, `MWZ.Window.Split.jump_independent,
      `MWZ.FiniteCollapsed.physical] do
    unless links.contains n do throwError "Missing tree dependency {n}"
    logInfo m!"regulated sum depends on {n}"
  let raw ← mwzDependencies env [`MWZ.Original.Bridge.signalIntegral, `MWZ.Original.Bridge.orderedOriginal, `MWZ.Link.defect]
  for n in raw.toList do
    let u := privateToUserName n
    if (`Clock.TeX).isPrefixOf u || [`MWZ.Original.Bridge.actualMixed, `MWZ.Original.Bridge.rotRead,
        `Clock.AppendixA.legs, `Clock.AppendixA.prefactor,
        `Clock.AppendixA.vertex, `Clock.AppendixA.signal, `Clock.AppendixA.pairGraphs,
        `Clock.Paper.rules, `Clock.Paper.printed, `Clock.original, `Clock.amplitude].contains u then
      throwError "Result used as integral input {u}"
  logInfo "BD: both dependencies and raw inputs verified."

  let c0 ← mwzDependencies env [`MWZ.Link.compare]
  for n in [`MWZ.Link.full_identity, `MWZ.Link.contraction, `MWZ.Link.exact_clock, `MWZ.Link.exact_split, `MWZ.Window.Split.ninety_eight, `MWZ.Window.Split.physical_all, `MWZ.Window.Split.finite_part, `MWZ.Window.Split.flatten, `MWZ.Window.Split.branch_exact, `MWZ.Window.Split.direct_three, `MWZ.Window.Split.fixed_branch, `MWZ.Window.Split.ordered_line, `MWZ.Window.Split.contracted, `MWZ.Ray.physical_density, `MWZ.Ray.mirror, `MWZ.Ray.raw_reflected, `MWZ.Ray.clock_finite, `MWZ.Ray.rectangle_eq, `MWZ.Ray.physical_side, `MWZ.Ray.unit_combination, `MWZ.Ray.evaluate, `MWZ.Ray.with_order, `MWZ.Window.Split.appendix, `Clock.InIn.Ordered.orderedTail_zero, `Clock.TeX.collapsedFinite] do
    unless c0.contains n do throwError "Missing MWZ.Link.compare dependency {n}"
    logInfo m!"MWZ.Link.compare depends on {n}"

  let c1 ← mwzDependencies env [`MWZ.Link.tree_limit]
  for n in [`MWZ.Link.cut_exact, `MWZ.Link.remove_past, `MWZ.Window.Split.physical_all, `MWZ.Link.averaged_replacement] do
    unless c1.contains n do throwError "Missing MWZ.Link.tree_limit dependency {n}"
    logInfo m!"MWZ.Link.tree_limit depends on {n}"

  let c2 ← mwzDependencies env [`MWZ.Window.Split.obstruction]
  for n in [`MWZ.Window.Split.cannot_drop, `MWZ.Window.Split.raw_ordered, `MWZ.Window.Split.recombine, `MWZ.Window.Split.splitSK, `MWZ.Window.Split.switching, `MWZ.Window.Split.seam_eq, `MWZ.Window.Split.physical_jump, `MWZ.Window.Split.model_test, `MWZ.Window.Split.combined_deriv] do
    unless c2.contains n do throwError "Missing MWZ.Window.Split.obstruction dependency {n}"
    logInfo m!"MWZ.Window.Split.obstruction depends on {n}"

  let c3 ← mwzDependencies env [`MWZ.Ray.clock_large]
  for n in [`MWZ.Ray.integral_eq, `MWZ.Ray.four_signals, `Clock.AppendixA.leading, `Clock.TeX.collapsedWave] do
    unless c3.contains n do throwError "Missing MWZ.Ray.clock_large dependency {n}"
    logInfo m!"MWZ.Ray.clock_large depends on {n}"

  let c4 ← mwzDependencies env [`MWZ.Window.Split.both_past]
  for n in [`Clock.Bulk.SK.OuterCut.initial_zero] do
    unless c4.contains n do throwError "Missing MWZ.Window.Split.both_past dependency {n}"
    logInfo m!"MWZ.Window.Split.both_past depends on {n}"

  let c5 ← mwzDependencies env [`MWZ.Window.Split.future_zero]
  for n in [`Clock.Bulk.SK.CommonLate.edge_bound] do
    unless c5.toList.any (fun u => privateToUserName u == n) do throwError "Missing MWZ.Window.Split.future_zero dependency {n}"
    logInfo m!"MWZ.Window.Split.future_zero depends on {n}"

  let src ← mwzDependencies env [`MWZ.Link.contracted4, `MWZ.Link.remainder, `MWZ.Ray.clockIntegral, `MWZ.Window.Split.actualSK]
  for n in src.toList do
    let u := privateToUserName n
    if (`Clock.TeX).isPrefixOf u || [`Clock.AppendixA.signal, `Clock.AppendixA.endFromGraphs,
       `Clock.AppendixA.prefactor, `Clock.Paper.printed, `MWZ.Ray.projectedSignal,
       `MWZ.Window.Split.traceAt, `MWZ.Window.Split.seam].contains u then
      throwError "Conclusion used as raw input {u}"
  let special ← mwzDependencies env [`MWZ.Window.Split.direct_remainder]
  for n in [`MWZ.Window.Split.no_current, `MWZ.Window.Split.no_tie, `MWZ.Window.Split.no_gradient, `MWZ.Window.Split.no_surface] do
    unless special.contains n do throwError "Missing c=1 dependency {n}"
  let normtest ← mwzDependencies env [`MWZ.Link.calibrated]
  for n in [`MWZ.Link.normalized, `MWZ.Link.gap_bound, `MWZ.Link.gap_eq, `MWZ.Link.exact_clock, `MWZ.Link.averaged_replacement, `Clock.InIn.Ordered.calibration] do
    unless normtest.contains n do throwError "Missing calibrated test dependency {n}"
    logInfo m!"MWZ.Link.calibrated depends on {n}"
  logInfo "Contour dependency checks passed."

run_cmd do
  let env ← getEnv
  let z_compare ← mwzDependencies env [`MWZ.Moving.compare]
  for n in [`MWZ.Moving.identity, `MWZ.Moving.from_pairs, `MWZ.Moving.read_angle, `MWZ.Moving.quadratic, `MWZ.Moving.finite, `MWZ.Moving.transfer, `MWZ.Moving.ray_side, `MWZ.Moving.real_side, `MWZ.Moving.read_raw, `MWZ.Moving.drop_edge, `MWZ.Moving.read_flat, `MWZ.Moving.read_grad, `MWZ.Moving.read_contact, `MWZ.Moving.read_mono, `MWZ.Moving.missing, `MWZ.Moving.read_spatial, `MWZ.Moving.extra_read, `MWZ.Moving.moment_read, `MWZ.Moving.moving_ends, `MWZ.Moving.past_edge, `MWZ.Moving.coeff_eq, `MWZ.Moving.moving_coeff, `MWZ.Moving.read_moving, `MWZ.Window.Split.branch_exact, `MWZ.Window.Split.actual, `MWZ.Window.Split.ninety_eight, `MWZ.Window.Split.collect_all, `MWZ.Link.difference_full, `MWZ.Ray.mirror, `MWZ.Ray.evaluate, `MWZ.Ray.clock_finite, `Clock.TeX.collapsedFinite] do
    unless z_compare.contains n do throwError "Missing MWZ.Moving.compare dependency {n}"
    logInfo m!"MWZ.Moving.compare depends on {n}"
  let z_nonlocal_finite ← mwzDependencies env [`MWZ.Moving.nonlocal_finite]
  for n in [`MWZ.Moving.both, `MWZ.Moving.extract, `MWZ.Moving.contrast, `MWZ.Moving.difference, `MWZ.Moving.step_amp, `MWZ.Moving.direct_read, `MWZ.Moving.read_raw, `MWZ.Moving.read_spatial, `MWZ.Moving.moving_ends, `MWZ.Moving.component, `Clock.TeX.collapsedFinite] do
    unless z_nonlocal_finite.contains n do throwError "Missing MWZ.Moving.nonlocal_finite dependency {n}"
    logInfo m!"MWZ.Moving.nonlocal_finite depends on {n}"
  let z_nonlocal_limit ← mwzDependencies env [`MWZ.Moving.nonlocal_limit]
  for n in [`MWZ.Moving.switched_limit, `MWZ.Moving.switched, `MWZ.Moving.ends_zero, `MWZ.Moving.moving_ends, `MWZ.Window.Split.ordered_exact, `MWZ.Window.Split.weights_eq] do
    unless z_nonlocal_limit.contains n do throwError "Missing MWZ.Moving.nonlocal_limit dependency {n}"
    logInfo m!"MWZ.Moving.nonlocal_limit depends on {n}"
  let z_integrated ← mwzDependencies env [`MWZ.Moving.integrated]
  for n in [`MWZ.Moving.joined_switch, `MWZ.Window.Split.raw_ordered, `MWZ.Window.Split.seam_eq, `MWZ.Window.Split.recombine] do
    unless z_integrated.contains n do throwError "Missing MWZ.Moving.integrated dependency {n}"
    logInfo m!"MWZ.Moving.integrated depends on {n}"
  let z_fixed_outer ← mwzDependencies env [`MWZ.Moving.fixed_outer]
  for n in [`MWZ.Moving.ends_zero, `MWZ.Moving.moving_ends] do
    unless z_fixed_outer.contains n do throwError "Missing MWZ.Moving.fixed_outer dependency {n}"
    logInfo m!"MWZ.Moving.fixed_outer depends on {n}"
  let z_large ← mwzDependencies env [`MWZ.Moving.large]
  for n in [`MWZ.Moving.replace, `MWZ.Moving.transfer, `MWZ.Ray.clock_large, `Clock.TeX.collapsedWave] do
    unless z_large.contains n do throwError "Missing MWZ.Moving.large dependency {n}"
    logInfo m!"MWZ.Moving.large depends on {n}"
  let z_split_raw ← mwzDependencies env [`MWZ.Moving.split_raw]
  for n in [`MWZ.Moving.separate_labels, `MWZ.Moving.equal_labels, `MWZ.Window.Split.actual] do
    unless z_split_raw.contains n do throwError "Missing MWZ.Moving.split_raw dependency {n}"
    logInfo m!"MWZ.Moving.split_raw depends on {n}"
  let inputs ← mwzDependencies env [`MWZ.Moving.observed, `MWZ.Moving.clock, `MWZ.Moving.rest, `MWZ.Moving.piece]
  for n in inputs.toList do
    let name := privateToUserName n
    if (`Clock.TeX).isPrefixOf name || [`MWZ.Moving.a24, `MWZ.Moving.paper, `MWZ.Moving.out, `MWZ.Moving.score, `MWZ.Moving.angular, `Clock.InIn.End.answer].contains name then
      throwError "Conclusion used in moving input {name}"
  let plain ← mwzDependencies env [`MWZ.Moving.observed]
  for n in [`MWZ.Moving.keep, `MWZ.Moving.common, `MWZ.Moving.localCT, `MWZ.Moving.restore, `MWZ.Moving.cutBranch] do
    if plain.contains n then throwError "Boundary subtraction used in nonlocal raw kernel {n}"
  logInfo "Moving dependency checks passed."

run_cmd do
  let env ← getEnv
  let proof ← mwzDependencies env [`MWZ.Probe.for_scales]
  for n in [`MWZ.Probe.signal, `MWZ.Probe.Geometry.realizable, `MWZ.Probe.full_window,
      `MWZ.Probe.other_zero, `MWZ.Probe.complement, `MWZ.Probe.regular, `MWZ.Probe.places,
      `MWZ.Probe.four_cont, `MWZ.Probe.propagating, `MWZ.Probe.averaged,
      `MWZ.Link.two_ledgers, `MWZ.Link.collapsed_part, `MWZ.Window.Late.moving_cut,
      `MWZ.Probe.channel, `MWZ.Probe.on_shell, `MWZ.Probe.one_pick, `MWZ.Probe.unchanged,
      `MWZ.Probe.same_window, `MWZ.Probe.rectangle, `MWZ.Probe.tie_same,
      `MWZ.Window.Split.item, `MWZ.Window.Split.collect_all, `MWZ.Window.Split.join_eq,
      `MWZ.Probe.read_pair, `MWZ.Probe.product_read, `MWZ.Moving.direct_read,
      `MWZ.Moving.read_raw, `MWZ.Moving.moving_ends, `MWZ.Moving.both,
      `MWZ.Moving.extract, `Clock.TeX.collapsedFinite] do
    unless proof.contains n do throwError "Missing physical dependency {n}"
    logInfo m!"MWZ.Probe.for_scales depends on {n}"
  let raw ← mwzDependencies env [`MWZ.Probe.source, `MWZ.Probe.Family]
  for n in [`MWZ.Link.dyson4, `MWZ.Window.Pick.start, `MWZ.Window.dyson] do
    unless raw.contains n do throwError "Missing input dependency {n}"
  for n in raw do
    if (`Clock.TeX).isPrefixOf n || [`MWZ.Probe.printed, `MWZ.Moving.a24, `MWZ.Probe.diagonal,
         `MWZ.Window.Late.leadingOrders, `MWZ.Moving.rest, `MWZ.Probe.Twice,
         `MWZ.Link.complementary, `MWZ.Moving.nonlocalRaw].contains n then
      throwError "Answer or projected integral in the physical input: {n}"
  let fixed ← mwzDependencies env [`MWZ.Probe.full_window]
  -- As in Window.from_action, BackgroundSolution compares its derived
  -- value with (2.8). None of the signal formulae is used in the soft limit.
  for n in [`MWZ.Action.bounded_solution, `MWZ.Action.settles, `MWZ.Action.background_solution,
      `Clock.Paper.background_match] do
    unless fixed.contains n do throwError "Missing background derivation {n}"
  for n in fixed do
    let u := privateToUserName n
    if (`Clock.TeX).isPrefixOf u then logInfo m!"Background comparison: {u}"
    if ((`Clock.TeX).isPrefixOf u && !(`Clock.TeX.background).isPrefixOf u) || [`MWZ.Moving.a24, `MWZ.Probe.printed,
         `MWZ.Probe.Twice].contains n then throwError "Endpoint prescription used too early {n}"
  let order ← mwzDependencies env [`MWZ.Probe.ordered_signal]
  for n in [`MWZ.Probe.signal, `MWZ.Probe.read_reverse, `MWZ.Probe.physical_pair,
    `MWZ.Probe.shape, `MWZ.Probe.integrate_end, `MWZ.Probe.integrate, `MWZ.Window.Split.power_decompose] do
    unless order.contains n do throwError "Missing ordered dependency {n}"
    logInfo m!"MWZ.Probe.ordered_signal depends on {n}"
  let early ← mwzDependencies env [`MWZ.Probe.twoEnds]
  for n in [`MWZ.Probe.kernel, `MWZ.line, `Clock.BD.Schlafli.approxMode,
    `MWZ.Window.Split.direct, `MWZ.Window.Split.mixed, `MWZ.Window.prop] do
    unless early.contains n do throwError "Missing line {n}"
  for n in early do
    let u := privateToUserName n
    if (`Clock.TeX).isPrefixOf u || [`MWZ.Probe.diagonal, `MWZ.Moving.a24, `MWZ.Moving.part,
      `MWZ.Probe.amplitude, `MWZ.Probe.printed, `MWZ.Moving.out].contains u then
      throwError "Projected answer in unfactorized exchange {u}"
  logInfo "Physical dependency checks passed."

run_cmd do
  let env ← getEnv
  let closure ← mwzDependencies env [`MWZ.Local.residual_and_signal]
  for n in [`MWZ.Local.unfiltered, `MWZ.Local.all_soft, `MWZ.Local.read_four,
      `MWZ.Local.local_pair, `MWZ.Local.edge_eq, `MWZ.Local.edge_sum,
      `MWZ.Local.identify, `MWZ.Local.read_fp, `MWZ.Local.both_products, `MWZ.Local.matched,
      `MWZ.Local.rectangle_result, `MWZ.Local.sum_paper, `MWZ.Local.split_channel,
      `MWZ.Local.equal_correction, `MWZ.Local.opposite, `MWZ.Local.weld,
      `MWZ.Local.invariant, `MWZ.Local.angle, `MWZ.Local.bounded, `MWZ.Link.two_ledgers,
      `MWZ.Window.Late.moving_cut, `MWZ.Probe.complement, `MWZ.Moving.read_raw,
      `MWZ.Probe.read_pair, `MWZ.Probe.read_reverse, `MWZ.Moving.moving_ends,
      `MWZ.Ray.rectangle_eq, `MWZ.Ray.transfer, `Clock.Paper.FiniteMatch.collapsed_eq,
      `Clock.TeX.collapsedFinite, `Clock.AppendixA.localSignal] do
    unless closure.contains n do throwError "Missing local dependency {n}"
    logInfo m!"MWZ.Local.residual_and_signal depends on {n}"
  let direct ← mwzDependencies env [`MWZ.Local.all_soft]
  for n in direct do
    let u := privateToUserName n
    if ((`Clock.TeX).isPrefixOf u && !(`Clock.TeX.background).isPrefixOf u) ||
        [`MWZ.Probe.test, `MWZ.Probe.path, `MWZ.Local.printedLocal, `MWZ.Local.read_four,
          `MWZ.Moving.paper, `MWZ.Moving.a24, `MWZ.Probe.Twice].contains u then
      throwError "Independent physical limit depends on {u}"
  let terms ← mwzDependencies env [`MWZ.Local.remaining, `MWZ.Local.four]
  for n in [`MWZ.Window.Split.timeOrder, `MWZ.Window.Split.tie, `MWZ.Link.complementary,
      `MWZ.Local.earlier, `MWZ.Moving.localCT, `MWZ.Moving.common, `MWZ.Window.Split.rawAt,
      `MWZ.Local.pairCut, `MWZ.Probe.diagonal] do
    unless terms.contains n do throwError "Missing term {n}"
  for n in terms do
    let u := privateToUserName n
    if (`Clock.TeX).isPrefixOf u || [`MWZ.Link.dyson4, `MWZ.Local.printedLocal, `MWZ.Moving.a24,
      `MWZ.Moving.paper, `MWZ.Moving.out].contains u then
      throwError "Target or circular definition in the split {u}"
  logInfo "Local dependency checks passed."

run_cmd do
  let env ← getEnv
  for (entry, targets) in [
    (`MWZ.Flux.identity, [`MWZ.Local.all_soft, `MWZ.Flux.decompose, `MWZ.Link.dyson4,
      `MWZ.Window.Split.timeOrder, `MWZ.Local.sum_right, `MWZ.Flux.finitePair]),
    (`MWZ.Flux.read_later, [`MWZ.Local.read_fp, `MWZ.Moving.read_raw, `MWZ.Flux.read_right]),
    (`MWZ.Flux.read_earlier, [`MWZ.Flux.late, `MWZ.Flux.closed, `MWZ.Flux.last_value,
      `MWZ.Flux.finite_value, `MWZ.Flux.mode_limit]),
    (`MWZ.Flux.read_past, [`MWZ.Flux.past, `MWZ.Flux.eval, `MWZ.Flux.coeff_total,
      `MWZ.Flux.coeff_sum, `Clock.Bulk.SoftRetarded.greenMix_eval]),
    (`MWZ.Flux.strength_ne, [`MWZ.Flux.survives, `MWZ.Flux.exact_phase, `MWZ.Flux.join,
      `MWZ.Flux.jump, `MWZ.Flux.final_ne]),
    (`MWZ.Flux.pair, [`MWZ.Flux.reverse, `MWZ.Flux.join, `MWZ.Flux.out_flip])] do
    let proof ← mwzDependencies env [entry]
    for n in targets do
      unless proof.contains n do throwError "Missing flux dependency {entry}: {n}"
      logInfo m!"{entry} depends on {n}"
    for n in proof do
      let u := privateToUserName n
      if [`MWZ.Local.printedLocal, `MWZ.Local.read_four, `Clock.TeX.collapsedFinite,
          `Clock.AppendixA.localSignal, `MWZ.Flux.strength_ne].contains u && u != entry then
        throwError "Unexpected dependency {entry}: {u}"
  logInfo "Flux dependency checks passed."

run_cmd do
  let env ← getEnv
  let proof ← mwzDependencies env [`MWZ.Flux.integrated_cancel]
  for n in [`MWZ.Flux.cancel, `MWZ.Flux.wedge, `MWZ.Flux.actual_pair, `MWZ.Flux.adjacent,
      `MWZ.Window.Split.splitSK, `MWZ.Window.Split.sub_eq, `MWZ.Window.Split.ordered_line,
      `MWZ.Window.Split.contracted] do
    unless proof.contains n do throwError "Missing ordered integral dependency {n}"
    logInfo m!"MWZ.Flux.integrated_cancel depends on {n}"
  logInfo "Ordered endpoint checks passed."

run_cmd do
  let env ← getEnv
  let proof ← mwzDependencies env [`MWZ.Order.combined]
  for n in [`MWZ.Local.all_soft, `MWZ.Order.all, `MWZ.Order.merged, `MWZ.Order.ledger,
      `MWZ.Order.reverse_ledger, `MWZ.Order.tie_ledger, `MWZ.Order.switch, `MWZ.Order.all_routes,
      `MWZ.Order.reindex, `MWZ.Order.under, `MWZ.Order.prior, `MWZ.Order.pair_integral,
      `MWZ.Order.subtract, `MWZ.Order.joint, `MWZ.Order.result, `MWZ.Order.at_time,
      `MWZ.Order.clean_mix, `MWZ.Order.tail_eq, `MWZ.Order.direct_power, `MWZ.Order.act_power,
      `MWZ.Order.contract, `MWZ.Order.jump_eq, `MWZ.Window.Split.contracted,
      `MWZ.Window.Split.sub_eq, `MWZ.Window.Split.timeOrder, `MWZ.Link.dyson4] do
    unless proof.contains n do throwError "Order dependency not found {n}"
    logInfo m!"MWZ.Order.combined depends on {n}"
  for n in proof do
    let u := privateToUserName n
    if [`MWZ.Local.printedLocal, `MWZ.Local.read_four, `Clock.TeX.collapsedFinite,
        `Clock.AppendixA.localSignal, `MWZ.Flux.strength, `MWZ.Moving.out].contains u then
      throwError "An answer entered the physical identity {u}"
  let rest ← mwzDependencies env [`MWZ.Order.orderedRest]
  for n in [`MWZ.Flux.turnRest, `MWZ.Flux.contactRest, `MWZ.Order.mixEnd,
      `MWZ.Order.directEnd, `MWZ.Window.Split.hard] do
    unless rest.contains n do throwError "Lost ordered remainder {n}"
  for n in rest do
    let u := privateToUserName n
    if [`MWZ.Window.Split.timeOrder, `MWZ.Local.earlier, `MWZ.Local.four, `MWZ.Flux.strength,
        `MWZ.Moving.common, `MWZ.Moving.last, `MWZ.Link.dyson4, `MWZ.Order.act].contains u then
      throwError "Unreduced remainder {u}"
  logInfo "All 98 ordered routings checked."

run_cmd do
  let env ← getEnv
  let proof ← mwzDependencies env [`MWZ.Trace.comparison]
  for n in [`MWZ.Trace.physical, `MWZ.Order.combined, `MWZ.Trace.partition,
    `MWZ.Trace.ordered, `MWZ.Trace.product, `MWZ.Trace.emit, `MWZ.Trace.outer,
    `MWZ.Trace.distribute, `MWZ.Trace.at_vertex, `MWZ.Trace.all7, `MWZ.Trace.separate,
    `MWZ.Trace.simple_eq, `MWZ.Trace.lead_eq, `MWZ.Trace.amount_eq, `MWZ.Trace.denominator,
    `MWZ.Trace.smaller, `MWZ.Trace.late, `MWZ.Trace.both, `MWZ.Trace.part_value,
    `MWZ.Trace.inner_zero, `MWZ.Trace.vanish, `MWZ.Trace.atom, `MWZ.Trace.small,
    `MWZ.Trace.hard_eq, `MWZ.Late.line_sk, `Clock.Bulk.SoftRetarded.from_ordered,
    `MWZ.Trace.contact_zero, `MWZ.Trace.grad_zero, `MWZ.Trace.rem_eq,
    `MWZ.Trace.rem_small, `MWZ.Trace.read, `MWZ.Trace.evaluation, `MWZ.Flux.exact_phase,
    `MWZ.Flux.last_value, `MWZ.Flux.eval, `MWZ.Flux.pair, `MWZ.Local.read_four] do
    unless proof.contains n do throwError "Trace proof missing dependency {n}"
    logInfo m!"MWZ.Trace.comparison depends on {n}"
  let phys ← mwzDependencies env [`MWZ.Trace.physical]
  for n in phys do
    let u := privateToUserName n
    if [`MWZ.Local.printedLocal, `MWZ.Local.read_four, `Clock.TeX.collapsedFinite,
        `Clock.AppendixA.localSignal, `MWZ.Flux.strength, `MWZ.Flux.total,
        `MWZ.Flux.final, `MWZ.Trace.harmonics, `MWZ.Moving.out].contains u then
      throwError "A final expression entered the integral identity {u}"
  let rem ← mwzDependencies env [`MWZ.Trace.rest]
  for n in [`MWZ.Trace.smallPart, `MWZ.Trace.directPhase, `MWZ.Trace.finite,
      `MWZ.Trace.contactRem, `MWZ.Trace.gradRem, `MWZ.Order.rest, `MWZ.Flux.atStart] do
    unless rem.contains n do throwError "Trace remainder missing {n}"
  for n in rem do
    let u := privateToUserName n
    if [`MWZ.Local.four, `MWZ.Window.Split.timeOrder, `MWZ.Order.orderedRest, `MWZ.Link.dyson4,
        `MWZ.Trace.signal, `MWZ.Moving.out, `MWZ.Flux.strength, `MWZ.Flux.residue].contains u then
      throwError "Unexpected residual dependency {u}"
  logInfo "All trace comparisons checked."

run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Mean.check]
  for n in [`MWZ.Trace.physical, `MWZ.Mean.result, `MWZ.Mean.extract, `MWZ.Mean.from_past,
      `MWZ.Mean.both, `MWZ.Mean.joint, `MWZ.Mean.Safe.read, `MWZ.Mean.basic, `MWZ.Mean.envelope,
      `MWZ.Mean.edge, `MWZ.Mean.coefficient, `MWZ.Mean.source, `MWZ.Mean.rescale, `MWZ.Mean.last,
      `MWZ.Mean.first, `MWZ.Flux.past, `MWZ.Flux.exact_phase, `Shared.simultaneous_signal,
      `Shared.crossed_joint, `MWZ.Mean.minus_joint, `MWZ.Mean.compact, `MWZ.Mean.anchor,
      `MWZ.Mean.equation, `MWZ.Mean.ratio, `MWZ.Mean.separate, `MWZ.Mean.via, `MWZ.Mean.direct,
      `MWZ.Mean.mixed, `MWZ.Mean.prop_scale, `MWZ.Mean.mode, `MWZ.Mean.scaled_leg, `MWZ.Mean.one,
      `MWZ.Mean.two, `MWZ.Mean.test, `MWZ.Mean.point, `MWZ.Mean.majorize, `MWZ.Mean.acting,
      `MWZ.Trace.smaller, `MWZ.Trace.at_vertex, `MWZ.Local.read_four] do
    unless deps.contains n do throwError "Missing dependency {n}"
    logInfo m!"MWZ.Mean.check depends on {n}"
  let rem ← mwzDependencies env [`MWZ.Mean.remainder]
  for n in [`MWZ.Order.outsideTag, `MWZ.Mean.resize, `MWZ.Mean.up, `MWZ.Trace.residual,
      `MWZ.Window.Split.mixed, `MWZ.Window.Split.direct, `MWZ.Trace.smallPart] do
    unless rem.contains n do throwError "Missing rescaled vertex {n}"
  for n in rem do
    let u := privateToUserName n
    if [`MWZ.Trace.harmonics, `MWZ.Trace.signal, `MWZ.Local.four, `MWZ.Moving.out, `MWZ.Mean.leading,
        `MWZ.Flux.strength, `MWZ.Flux.residue, `MWZ.Link.dyson4, `MWZ.Mean.testPart].contains u then
      throwError "Unexpected input to rescaled remainder {u}"
  logInfo "All common-parameter and dilation checks passed."


run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Span.check]
  for n in [`MWZ.Trace.physical, `MWZ.Trace.ordered, `MWZ.Mean.result,
      `MWZ.Mean.separate, `MWZ.Mean.translate, `MWZ.Mean.direct, `MWZ.Mean.mixed,
      `MWZ.Mean.mode, `MWZ.Mean.prop_scale, `MWZ.Mean.point, `MWZ.Trace.smaller,
      `MWZ.Flux.last_value, `MWZ.Local.read_four,
      `MWZ.Span.shared, `MWZ.Span.release, `MWZ.Span.anchor,
      `MWZ.Span.each, `MWZ.Span.at_one, `MWZ.Span.ratio,
      `MWZ.Span.combine, `MWZ.Span.pull, `MWZ.Span.damped,
      `MWZ.Span.rescale, `MWZ.Span.ordered, `MWZ.Span.fixed,
      `MWZ.Span.removal, `MWZ.Span.contraction, `MWZ.Span.tests,
      `MWZ.Span.test, `MWZ.Span.same, `MWZ.Span.env,
      `MWZ.Span.start_eq, `MWZ.Span.tails, `MWZ.Span.plain_error,
      `MWZ.Span.plain_bound, `MWZ.Span.plain_int, `MWZ.Span.tail,
      `MWZ.Span.zone, `MWZ.Span.slice, `MWZ.Span.crop,
      `MWZ.Span.large, `MWZ.Span.include_at, `MWZ.Span.cut,
      `MWZ.Span.supp, `MWZ.Span.total, `MWZ.Span.dominate,
      `MWZ.Span.survivor, `MWZ.Span.exp_bound, `MWZ.Span.mixed_bound,
      `MWZ.Span.direct_bound, `MWZ.Span.vertex, `MWZ.Span.propagator,
      `MWZ.Span.light_leg, `MWZ.Span.bound, `MWZ.Span.normalized_bound,
      `MWZ.Span.bounded_finite, `MWZ.Span.bounded_part, `MWZ.Span.bounded_inner,
      `MWZ.Span.packet_bound, `MWZ.Span.contact_bound, `MWZ.Span.grad_bound,
      `MWZ.Span.moving] do
    unless deps.contains n do throwError "Missing span proof dependency {n}"
    logInfo m!"MWZ.Span.check depends on {n}"
  let rem ← mwzDependencies env [`MWZ.Span.remainder]
  for n in [`MWZ.Span.moved, `MWZ.Span.damp, `Clock.InIn.damping, `MWZ.Span.phys,
      `MWZ.Trace.residual, `MWZ.Mean.up, `MWZ.Order.against, `MWZ.Window.Split.mixed,
      `MWZ.Window.Split.direct, `MWZ.Trace.smallPart, `MWZ.Order.rest] do
    unless rem.contains n do throwError "Lost physical term {n}"
  for n in rem do
    let u := privateToUserName n
    if [`MWZ.Trace.harmonics, `MWZ.Trace.signal, `MWZ.Local.four, `MWZ.Moving.out,
        `MWZ.Span.main, `MWZ.Span.leading, `MWZ.Span.leadingAt, `MWZ.Mean.normalized,
        `MWZ.Flux.strength, `MWZ.Flux.residue, `MWZ.Link.dyson4].contains u then
      throwError "A target entered the regulated integral {u}"
  logInfo "All shared initial surface checks passed."


run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Spectrum.check]
  for n in [`MWZ.Order.combined, `MWZ.Mean.result, `MWZ.Span.shared, `MWZ.Span.removal,
      `MWZ.Trace.distribute, `MWZ.Trace.emit, `MWZ.Local.read_fp, `MWZ.Local.edge_sum,
      `MWZ.Flux.past, `MWZ.Flux.exact_phase, `MWZ.Flux.weights, `MWZ.Flux.reverse,
      `MWZ.Mean.translate, `MWZ.Mean.direct, `MWZ.Mean.mixed, `MWZ.Trace.smaller,
      `MWZ.Flux.last_value, `MWZ.Local.read_four, `MWZ.Trace.nonzero, `MWZ.Trace.zero,
      `MWZ.Spectrum.raw_limit, `MWZ.Spectrum.test, `MWZ.Spectrum.obstruction,
      `MWZ.Spectrum.one, `MWZ.Spectrum.retract, `MWZ.Spectrum.limit_coeff,
      `MWZ.Spectrum.adjust, `MWZ.Spectrum.physical_cuts, `MWZ.Spectrum.towards_zero,
      `MWZ.Spectrum.cascade, `MWZ.Spectrum.iterated, `MWZ.Spectrum.mode_scale,
      `MWZ.Spectrum.exact_scale, `MWZ.Spectrum.distinct, `MWZ.Spectrum.frequency_sum,
      `MWZ.Spectrum.dist, `MWZ.Spectrum.shrink, `MWZ.Spectrum.step,
      `MWZ.Spectrum.alone, `MWZ.Spectrum.unique_tone, `MWZ.Spectrum.upper_wave,
      `MWZ.Spectrum.lower_wave, `MWZ.Spectrum.paired, `MWZ.Spectrum.identify,
      `MWZ.Spectrum.initial, `MWZ.Spectrum.at_end, `MWZ.Spectrum.at_start,
      `MWZ.Spectrum.first, `MWZ.Spectrum.second, `MWZ.Spectrum.original,
      `MWZ.Spectrum.anchor, `MWZ.Spectrum.remove, `MWZ.Spectrum.separate,
      `MWZ.Spectrum.difference_limit, `MWZ.Spectrum.expansion, `MWZ.Spectrum.factor,
      `MWZ.Spectrum.zero_arm, `MWZ.Spectrum.fixed_arm, `MWZ.Spectrum.unit,
      `MWZ.Spectrum.scaling, `MWZ.Spectrum.shift, `MWZ.Spectrum.emit_pull,
      `MWZ.Spectrum.isolate, `MWZ.Spectrum.growing, `MWZ.Spectrum.grow_end,
      `MWZ.Spectrum.grow_tag, `MWZ.Spectrum.grow, `MWZ.Spectrum.moment_reg,
      `MWZ.Spectrum.match_end, `MWZ.Spectrum.match_tag, `MWZ.Spectrum.evaluate,
      `MWZ.Spectrum.Matches.add, `MWZ.Spectrum.Matches.zero, `MWZ.Spectrum.Matches.sum,
      `MWZ.Spectrum.Matches.read, `MWZ.Spectrum.single_match, `MWZ.Spectrum.on_window,
      `MWZ.Spectrum.integrable, `MWZ.Spectrum.decay, `MWZ.Spectrum.difference,
      `MWZ.Spectrum.single, `MWZ.Spectrum.mass, `MWZ.Spectrum.Uniform.const,
      `MWZ.Spectrum.Uniform.growth, `MWZ.Spectrum.Uniform.mul, `MWZ.Spectrum.hard_prop,
      `MWZ.Spectrum.ext_leg, `MWZ.Spectrum.inserted, `MWZ.Spectrum.power,
      `MWZ.Spectrum.direct_growth, `MWZ.Spectrum.mixed_growth, `MWZ.Spectrum.middle,
      `MWZ.Spectrum.finite_reg, `MWZ.Spectrum.average_eq, `MWZ.Spectrum.gate,
      `MWZ.Spectrum.gate_range, `MWZ.Spectrum.inner, `MWZ.Spectrum.outer,
      `MWZ.Spectrum.int] do
    unless deps.contains n do throwError "Missing spectrum proof dependency {n}"
    logInfo m!"MWZ.Spectrum.check depends on {n}"
  let rem ← mwzDependencies env [`MWZ.Spectrum.integralSum]
  for n in [`MWZ.Spectrum.arm, `MWZ.Spectrum.orderedArm, `MWZ.Span.damp, `Clock.InIn.damping,
      `MWZ.Span.phys, `MWZ.Order.clean, `MWZ.Mean.up, `MWZ.Order.against,
      `MWZ.Window.Split.mixed, `MWZ.Window.Split.direct] do
    unless rem.contains n do throwError "Lost physical term {n}"
  for n in rem do
    let u := privateToUserName n
    if [`MWZ.Trace.harmonics, `MWZ.Trace.signal, `MWZ.Local.four, `MWZ.Moving.out,
        `MWZ.Span.main, `MWZ.Span.leading, `MWZ.Span.leadingAt, `MWZ.Mean.normalized,
        `MWZ.Spectrum.released, `MWZ.Spectrum.profile, `MWZ.Spectrum.wave, `MWZ.Spectrum.right,
        `MWZ.Flux.strength, `MWZ.Flux.residue, `MWZ.Link.dyson4].contains u then
      throwError "A target entered the regulated integral {u}"
  logInfo "All ordered spectrum checks passed."

run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Spectrum.paper]
  for n in [`MWZ.Spectrum.check, `MWZ.Spectrum.restore, `MWZ.Spectrum.to_three,
      `MWZ.Spectrum.comparison, `MWZ.Spectrum.negligible, `MWZ.Spectrum.wave_limit,
      `MWZ.Spectrum.sum_decay, `MWZ.Spectrum.diff_decay, `MWZ.Spectrum.residue_rate,
      `MWZ.Spectrum.transfer_limit, `MWZ.Spectrum.transfer_mod, `MWZ.Ray.bulk_coeff,
      `Clock.Paper.AppendixC.rate, `Clock.Paper.AppendixC.rapid, `Clock.AppendixA.leading,
      `Clock.Paper.FiniteMatch.collapsed_eq] do
    unless deps.contains n do throwError "Missing coefficient comparison {n}"
    logInfo m!"MWZ.Spectrum.paper depends on {n}"
  logInfo "All ordered coefficient comparisons passed."

set_option maxHeartbeats 1200000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.External.from_action]
  for n in [`MWZ.Window.diagramT, `MWZ.Window.diagramU, `MWZ.Window.verify, `MWZ.Window.at_metric,
      `Clock.Bulk.SoftRetarded.physical_lines, `Clock.Bulk.SoftRetarded.gap_bound,
      `MWZ.Spectrum.evaluate, `MWZ.Local.read_fp, `MWZ.Ray.bulk_coeff, `MWZ.Flux.y_eq,
      `Clock.Paper.FiniteMatch.squeezed_eq, `Clock.Paper.AppendixC.wave_re,
      `MWZ.External.amp_unit, `MWZ.External.analytic, `MWZ.External.arm_predict,
      `MWZ.External.branch_arm, `MWZ.External.charge_flip, `MWZ.External.charged_flip,
      `MWZ.External.current_flip, `MWZ.External.direct_flip, `MWZ.External.direct_stage,
      `MWZ.External.err_meas, `MWZ.External.err_vanish, `MWZ.External.exact_split,
      `MWZ.External.expand, `MWZ.External.expectation, `MWZ.External.ext_flip,
      `MWZ.External.extract, `MWZ.External.from_action, `MWZ.External.integral_decompose,
      `MWZ.External.layout, `MWZ.External.leading, `MWZ.External.line_flip,
      `MWZ.External.measured_int, `MWZ.External.mix_flip, `MWZ.External.mixed_flip,
      `MWZ.External.mixing_stage, `MWZ.External.ordered, `MWZ.External.oriented_limit,
      `MWZ.External.paper, `MWZ.External.pedestal_int, `MWZ.External.produce,
      `MWZ.External.prop_flip, `MWZ.External.ratio, `MWZ.External.raw_flip,
      `MWZ.External.reduceT, `MWZ.External.reduceU, `MWZ.External.scale,
      `MWZ.External.separate, `MWZ.External.soft_arm, `MWZ.External.soft_flip,
      `MWZ.External.soft_sum, `MWZ.External.soft_tag, `MWZ.External.sources,
      `MWZ.External.split_line, `MWZ.External.squeezed, `MWZ.External.stage_eq,
      `MWZ.External.substitute, `MWZ.External.value, `MWZ.External.vanish_power,
      `MWZ.External.vanishes, `MWZ.External.vanishing, `MWZ.External.wave_eq] do
    unless deps.contains n do throwError "Missing squeezed dependency {n}"
    logInfo m!"MWZ.External.from_action depends on {n}"
  let raw ← mwzDependencies env [`MWZ.External.extracted]
  for n in [`MWZ.External.cube, `MWZ.External.ledger, `MWZ.External.orderedTag, `MWZ.External.rawT,
      `MWZ.External.rawU, `MWZ.External.staged, `MWZ.Window.entry, `MWZ.Window.input,
      `MWZ.Window.specT, `MWZ.Window.specU, `Clock.InIn.damping] do
    unless raw.contains n do throwError "Squeezed input lost {n}"
  for n in raw do
    let u := privateToUserName n
    if [`Clock.BD.g, `Clock.Paper.AppendixC.coef, `Clock.TeX.squeezedFinite,
        `MWZ.External.particular, `MWZ.External.baseline, `MWZ.External.measured, `MWZ.External.channel,
        `MWZ.External.prediction, `MWZ.External.oriented, `MWZ.Spectrum.right, `MWZ.External.oneWave,
        `MWZ.Window.rhsT, `MWZ.Window.rhsU, `MWZ.Moving.out].contains u then
      throwError "Target entered the squeezed observable {u}"
  logInfo "All squeezed ledger checks passed."

set_option maxHeartbeats 1200000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Triad.paper]
  for n in [`MWZ.External.produce, `MWZ.External.ordered, `Clock.Bulk.SoftRetarded.physical_lines,
      `Clock.Bulk.SoftRetarded.global_limit, `Clock.Bulk.SK.OuterCut.cut,
      `Clock.Bulk.SK.read_triangle_integrals_finite, `Clock.Paper.FiniteMatch.single_eq,
      `Clock.Paper.AppendixB.signal_eq, `Clock.Paper.AppendixC.wave_re,
      `MWZ.Triad.analytic_limit, `MWZ.Triad.apart, `MWZ.Triad.b_eq,
      `MWZ.Triad.branch_eval, `MWZ.Triad.c_eq, `MWZ.Triad.centered_eq,
      `MWZ.Triad.coefficient, `MWZ.Triad.d_eq, `MWZ.Triad.e_eq,
      `MWZ.Triad.envelope, `MWZ.Triad.finite, `MWZ.Triad.group_eq,
      `MWZ.Triad.identify, `MWZ.Triad.into, `MWZ.Triad.metric,
      `MWZ.Triad.mix_reg, `MWZ.Triad.onto, `MWZ.Triad.over_eq,
      `MWZ.Triad.paper, `MWZ.Triad.physical_eq, `MWZ.Triad.radial,
      `MWZ.Triad.raw_eq, `MWZ.Triad.resolve, `MWZ.Triad.result,
      `MWZ.Triad.same_mass, `MWZ.Triad.segment_eq, `MWZ.Triad.source_eq,
      `MWZ.Triad.sum_eq, `MWZ.Triad.time_order, `MWZ.Triad.weighted] do
    unless deps.contains n do throwError "Missing triangle dependency {n}"
    logInfo m!"MWZ.Triad.paper depends on {n}"
  let raw ← mwzDependencies env [`MWZ.Triad.kernels]
  for n in [`MWZ.External.lineAt, `Clock.Bulk.SK.Triangle.incoming, `Clock.Bulk.SK.Triangle.returning,
      `Clock.Bulk.SK.OuterCut.ordered, `Clock.Bulk.SK.observation,
      `MWZ.Triad.measured, `MWZ.Triad.group, `MWZ.Triad.contact, `MWZ.Triad.bPart, `MWZ.Triad.ePart,
      `MWZ.Triad.cPart, `MWZ.Triad.outerRaw, `MWZ.Triad.segment, `MWZ.Triad.test,
      `MWZ.Triad.centered, `MWZ.Triad.physical, `MWZ.Triad.sample] do
    unless raw.contains n do throwError "Single-soft input lost {n}"
  for n in raw do
    let u := privateToUserName n
    if [`Clock.BD.g, `Clock.Paper.AppendixB.coef, `Clock.Paper.TeX.singleFinite,
        `MWZ.Triad.factor, `Clock.Bulk.SK.Triangle.fullGraphs, `Clock.Paper.AppendixB.graphs,
        `Clock.Paper.AppendixB.kernels, `Clock.Paper.AppendixB.branch,
        `Clock.Paper.AppendixB.formula, `Clock.Paper.AppendixB.signal].contains u then
      throwError "Target entered the single-soft observable {u}"
  logInfo "All single-soft measurement checks passed."

set_option maxHeartbeats 1200000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Attach.from_action]
  for n in [`MWZ.Window.diagramD, `MWZ.Window.diagramB, `MWZ.Window.diagramE, `MWZ.Window.diagramC,
      `MWZ.Window.verify, `MWZ.Window.at_metric, `MWZ.Triad.identify, `MWZ.External.produce, `MWZ.External.ordered, `Clock.Bulk.SoftRetarded.physical_lines,
      `Clock.Bulk.SoftRetarded.global_limit, `Clock.Bulk.SK.OuterCut.cut,
      `Clock.Bulk.SK.read_triangle_integrals_finite, `Clock.Paper.FiniteMatch.single_eq,
      `Clock.Paper.AppendixB.signal_eq, `Clock.Paper.AppendixC.wave_re,
      `MWZ.Attach.agree, `MWZ.Attach.any_time, `MWZ.Attach.backwards,
      `MWZ.Attach.branch_eval, `MWZ.Attach.charged, `MWZ.Attach.charges,
      `MWZ.Attach.clipped, `MWZ.Attach.closed, `MWZ.Attach.collapse,
      `MWZ.Attach.contact_flip, `MWZ.Attach.counts, `MWZ.Attach.current_weight,
      `MWZ.Attach.densityB, `MWZ.Attach.densityC, `MWZ.Attach.densityD,
      `MWZ.Attach.densityE, `MWZ.Attach.diag, `MWZ.Attach.dict,
      `MWZ.Attach.direct_eq, `MWZ.Attach.dot_eq, `MWZ.Attach.endE,
      `MWZ.Attach.ends, `MWZ.Attach.ends', `MWZ.Attach.field_eq,
      `MWZ.Attach.field_reg, `MWZ.Attach.finite, `MWZ.Attach.finite_mix,
      `MWZ.Attach.fixed_cont, `MWZ.Attach.from_action, `MWZ.Attach.group_eq,
      `MWZ.Attach.inputsB, `MWZ.Attach.integrated, `MWZ.Attach.integratedB,
      `MWZ.Attach.integratedC, `MWZ.Attach.integratedE, `MWZ.Attach.light,
      `MWZ.Attach.line_int, `MWZ.Attach.mix_eq, `MWZ.Attach.mix_limit,
      `MWZ.Attach.mixing, `MWZ.Attach.mode_cont, `MWZ.Attach.moving,
      `MWZ.Attach.moving_prop, `MWZ.Attach.neutral_flip, `MWZ.Attach.nz,
      `MWZ.Attach.orderedC, `MWZ.Attach.partialC, `MWZ.Attach.plus_mom,
      `MWZ.Attach.readB, `MWZ.Attach.readC, `MWZ.Attach.readD,
      `MWZ.Attach.readE, `MWZ.Attach.realize, `MWZ.Attach.reduceB,
      `MWZ.Attach.reduceC, `MWZ.Attach.reduceD, `MWZ.Attach.reduceE,
      `MWZ.Attach.residual, `MWZ.Attach.result, `MWZ.Attach.reverseB,
      `MWZ.Attach.reverseC, `MWZ.Attach.reverseD, `MWZ.Attach.reverseE,
      `MWZ.Attach.shifted, `MWZ.Attach.simple, `MWZ.Attach.single,
      `MWZ.Attach.single_mom, `MWZ.Attach.slice_eq, `MWZ.Attach.slope,
      `MWZ.Attach.split1, `MWZ.Attach.split2, `MWZ.Attach.sum_eq,
      `MWZ.Attach.sweep_eq] do
    unless deps.contains n do throwError "Missing wick dependency {n}"
    logInfo m!"MWZ.Attach.from_action depends on {n}"
  let raw ← mwzDependencies env [`MWZ.Attach.kernels]
  for n in [`MWZ.External.wickAt, `MWZ.Window.entry, `MWZ.Window.input, `MWZ.Window.specD,
      `MWZ.Window.specB, `MWZ.Window.specE, `MWZ.Window.specC, `MWZ.Attach.rawD, `MWZ.Attach.rawB,
      `MWZ.Attach.rawE, `MWZ.Attach.rawC, `MWZ.Attach.rawOne, `MWZ.Attach.adjusted, `MWZ.Attach.sweep,
      `MWZ.Attach.outerC, `MWZ.Attach.placedD, `MWZ.Attach.group, `MWZ.Attach.extract,
      `MWZ.Triad.read, `MWZ.Triad.sample, `Clock.Bulk.SK.observation] do
    unless raw.contains n do throwError "Single-soft input lost {n}"
  for n in raw do
    let u := privateToUserName n
    if [`Clock.BD.g, `Clock.Paper.AppendixB.coef, `Clock.Paper.TeX.singleFinite,
        `MWZ.Triad.kernels, `MWZ.Triad.measured, `MWZ.Triad.factor, `MWZ.Attach.wave,
        `MWZ.Window.rhsB, `MWZ.Window.rhsD, `MWZ.Window.rhsE, `MWZ.Window.rhsC,
        `MWZ.Attach.firstC, `MWZ.Attach.kernel, `Clock.Bulk.SK.Triangle.fullGraphs, `Clock.Paper.AppendixB.graphs,
        `Clock.Paper.AppendixB.kernels, `Clock.Paper.AppendixB.branch,
        `Clock.Paper.AppendixB.formula, `Clock.Paper.AppendixB.signal].contains u then
      throwError "Target entered the Wick input {u}"
  logInfo "All Wick attachment checks passed."

set_option maxHeartbeats 1300001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Boxes.paper]
  for n in [`MWZ.Attach.from_action, `MWZ.Attach.reduceC, `MWZ.Attach.moving, `MWZ.Attach.split2,
      `Clock.Bulk.SoftRetarded.gap_bound, `MWZ.Triad.resolve, `MWZ.Window.box_mem,
      `MWZ.External.wickAt, `MWZ.Attach.sweep_eq, `MWZ.Attach.mix_eq,
      `MWZ.Boxes.Bound.add, `MWZ.Boxes.Bound.congr, `MWZ.Boxes.Bound.mul,
      `MWZ.Boxes.bHard, `MWZ.Boxes.cHard, `MWZ.Boxes.charged,
      `MWZ.Boxes.compose, `MWZ.Boxes.dHard, `MWZ.Boxes.direct,
      `MWZ.Boxes.eHard, `MWZ.Boxes.first, `MWZ.Boxes.fixed,
      `MWZ.Boxes.harmonic, `MWZ.Boxes.insertion, `MWZ.Boxes.left,
      `MWZ.Boxes.light, `MWZ.Boxes.massive, `MWZ.Boxes.moving_bound,
      `MWZ.Boxes.negative, `MWZ.Boxes.neutral, `MWZ.Boxes.paper,
      `MWZ.Boxes.peel, `MWZ.Boxes.right, `MWZ.Boxes.second_read,
      `MWZ.Boxes.soft, `MWZ.Boxes.times_power, `MWZ.Boxes.transfer,
      `MWZ.Boxes.two, `MWZ.Boxes.uniform_mode, `MWZ.Boxes.windows] do
    unless deps.contains n do throwError "Missing box dependency {n}"
    logInfo m!"MWZ.Boxes.paper depends on {n}"
  for root in [`MWZ.Boxes.cTerm, `MWZ.Boxes.dTerm, `MWZ.Boxes.bTerm, `MWZ.Boxes.eTerm, `MWZ.Boxes.second] do
    let raw ← mwzDependencies env [root]
    for n in [`MWZ.External.wickAt, `MWZ.Window.entry, `MWZ.Window.input, `MWZ.Attach.extract] do
      unless raw.contains n do throwError "Missing {n} in {root}"
    for n in raw do
      let u := privateToUserName n
      if [`Clock.BD.g, `Clock.Paper.AppendixB.coef, `Clock.Paper.TeX.singleFinite,
          `MWZ.Triad.kernels, `MWZ.Triad.measured, `MWZ.Triad.factor, `MWZ.Attach.wave,
          `MWZ.Triad.sample, `MWZ.Triad.read, `MWZ.Attach.kernels, `MWZ.Attach.group,
          `MWZ.Attach.firstC, `MWZ.Attach.kernel, `Clock.Bulk.SK.Triangle.fullGraphs,
          `Clock.Paper.AppendixB.graphs, `Clock.Paper.AppendixB.signal].contains u then
        throwError "Coefficient or measurement entered finite-window integral {root}: {u}"
  logInfo "All hard-window checks passed."


set_option maxHeartbeats 1400001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Tilt.paper, `MWZ.Tilt.special]
  for n in [`MWZ.Link.difference_full, `MWZ.Window.Late.Profile.all_classes,
      `MWZ.Window.Late.Profile.inputs, `MWZ.Window.Late.permute, `MWZ.Window.Late.finite,
      `MWZ.Spectrum.isolate, `MWZ.Spectrum.grow_end, `MWZ.Span.ratio,
      `MWZ.Spectrum.raw_limit, `MWZ.Trace.distribute, `MWZ.Order.clean,
      `MWZ.Tilt.moment, `MWZ.Tilt.weighted_limit, `MWZ.Tilt.second_limit,
      `MWZ.Tilt.value_at, `MWZ.Tilt.joint_coeff, `MWZ.Tilt.Degree.const,
      `MWZ.Tilt.Degree.var, `MWZ.Tilt.Degree.lift, `MWZ.Tilt.Degree.add,
      `MWZ.Tilt.Degree.mul, `MWZ.Tilt.Degree.pow, `MWZ.Tilt.costs,
      `MWZ.Tilt.degree_bound, `MWZ.Tilt.Bounded.add, `MWZ.Tilt.Bounded.mono,
      `MWZ.Tilt.joint, `MWZ.Tilt.delta_eq, `MWZ.Tilt.estimate,
      `MWZ.Tilt.power_norm, `MWZ.Tilt.arm_degrees, `MWZ.Tilt.single,
      `MWZ.Tilt.double, `MWZ.Tilt.open_at, `MWZ.Tilt.positive_measure,
      `MWZ.Tilt.abs_moment, `MWZ.Tilt.endpoint, `MWZ.Tilt.valid,
      `MWZ.Tilt.simultaneous, `MWZ.Tilt.iterated, `MWZ.Tilt.diagonal_rate,
      `MWZ.Tilt.cap_pos, `MWZ.Tilt.cap_int, `MWZ.Tilt.env_int,
      `MWZ.Tilt.support, `MWZ.Tilt.cap_bound, `MWZ.Tilt.cut_eq,
      `MWZ.Tilt.eventually_in, `MWZ.Tilt.allowed_ends, `MWZ.Tilt.meas,
      `MWZ.Tilt.off_sum, `MWZ.Tilt.remove, `MWZ.Tilt.expansion,
      `MWZ.Tilt.raw, `MWZ.Tilt.identify, `MWZ.Tilt.anchor,
      `MWZ.Tilt.action, `MWZ.Tilt.one_off, `MWZ.Tilt.return_tree,
      `MWZ.Tilt.each, `MWZ.Tilt.off, `MWZ.Tilt.off_arm,
      `MWZ.Tilt.release, `MWZ.Tilt.fixed_arm, `MWZ.Tilt.physical,
      `MWZ.Tilt.paper, `MWZ.Tilt.size_pos, `MWZ.Tilt.rate_pos,
      `MWZ.Tilt.uniform, `MWZ.Tilt.match_coefficients, `MWZ.Tilt.waveform,
      `MWZ.Tilt.special, `MWZ.Tilt.product, `MWZ.Tilt.above,
      `MWZ.Tilt.adjust_bound, `MWZ.Tilt.balance, `MWZ.Tilt.tilt_aux,
      `MWZ.Tilt.same_adjust, `MWZ.Tilt.scaled, `MWZ.Tilt.regular,
      `MWZ.Tilt.control, `MWZ.Tilt.bound] do
    unless deps.contains n do throwError "Missing tilt dependency {n}"
    logInfo m!"Tilt paper and waveform proofs depend on {n}"
  for root in [`MWZ.Tilt.error, `MWZ.Tilt.integralSum, `MWZ.Tilt.second, `MWZ.Tilt.momentValue] do
    let raw ← mwzDependencies env [root]
    for n in [`MWZ.Tilt.switch, `MWZ.Tilt.length] do
      unless raw.contains n do throwError "Missing {n} in {root}"
    for n in raw do
      let u := privateToUserName n
      if [`MWZ.Tilt.adjust, `Clock.InIn.damping, `MWZ.Spectrum.released,
          `MWZ.Spectrum.profile, `MWZ.Tilt.profile, `MWZ.Flux.strength, `MWZ.Tilt.rate,
          `Clock.Paper.TeX.collapsedFinite, `MWZ.Span.damp, `MWZ.Spectrum.integralSum].contains u then
        throwError "Unexpected auxiliary regulator, coefficient or rate in {root}: {u}"
  logInfo "All per-vertex checks passed."


set_option maxHeartbeats 1500001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Past.paper]
  for n in [`MWZ.Tilt.waveform, `MWZ.Spectrum.evaluate, `MWZ.Tilt.raw,
      `MWZ.Spectrum.distinct, `MWZ.Tilt.abs_moment, `MWZ.Tilt.double, `MWZ.Tilt.single,
      `Clock.Bulk.SK.Initial.reverse_decay, `Clock.BD.Schlafli.vacuum,
      `MWZ.Order.combined, `MWZ.Flux.past, `MWZ.Window.Split.direct_three,
      `MWZ.Past.twice, `MWZ.Past.two_time, `MWZ.Past.all_right,
      `MWZ.Past.finish, `MWZ.Past.start, `MWZ.Past.ratio,
      `MWZ.Past.waves, `MWZ.Past.Early.scale, `MWZ.Past.Early.corr_le,
      `MWZ.Past.Early.low, `MWZ.Past.Early.high, `MWZ.Past.carrier_norm,
      `MWZ.Past.carrier_deriv, `MWZ.Past.fast, `MWZ.Past.read_three,
      `MWZ.Past.direct_limit, `MWZ.Past.direct_eq, `MWZ.Past.late,
      `MWZ.Past.majorize, `MWZ.Past.pure_int, `MWZ.Past.compareEnd,
      `MWZ.Past.at_diag, `MWZ.Past.at_zero, `MWZ.Past.cont_t,
      `MWZ.Past.part_bound, `MWZ.Past.D_bound, `MWZ.Past.bnd,
      `MWZ.Past.tail, `MWZ.Past.deriv0, `MWZ.Past.deriv1,
      `MWZ.Past.Early.differentiate, `MWZ.Past.Early.Mpos, `MWZ.Past.Early.U_bound,
      `MWZ.Past.Early.V_bound, `MWZ.Past.kernel, `MWZ.Past.simple_norm,
      `MWZ.Past.upper, `MWZ.Past.differentiable, `MWZ.Past.small,
      `MWZ.Past.big, `MWZ.Past.later_bound, `MWZ.Past.omega_re,
      `MWZ.Past.leg, `MWZ.Past.mode_eq, `MWZ.Past.poly_ok,
      `MWZ.Past.switch_factor, `MWZ.Past.slope, `MWZ.Past.unweight,
      `MWZ.Past.wedge_meas, `MWZ.Past.density, `MWZ.Past.integral_two,
      `MWZ.Past.ordered, `MWZ.Past.equalTime, `MWZ.Past.mixed_diff,
      `MWZ.Past.separation, `MWZ.Past.pos_bound, `MWZ.Past.slow_bound,
      `MWZ.Past.arm_eq, `MWZ.Past.gap_eq, `MWZ.Past.pair_eq,
      `MWZ.Past.order_lt, `MWZ.Past.pair_lt, `MWZ.Past.expo_re,
      `MWZ.Past.reduce, `MWZ.Past.resolve, `MWZ.Past.envelope,
      `MWZ.Past.earlier_bound, `MWZ.Past.region, `MWZ.Past.region_zero,
      `MWZ.Past.outside_meas, `MWZ.Past.gap_bound, `MWZ.Past.rest_zero,
      `MWZ.Past.difference, `MWZ.Past.comparison, `MWZ.Past.read,
      `MWZ.Past.remove, `MWZ.Past.second_cont, `MWZ.Past.late_sum,
      `MWZ.Past.Early.cm, `MWZ.Past.Early.corr_int, `MWZ.Past.Early.early_int,
      `MWZ.Past.Early.identity, `MWZ.Past.Early.vanishes, `MWZ.Past.Early.uniform,
      `MWZ.Past.waveform, `MWZ.Past.back, `MWZ.Past.obstruction,
      `MWZ.Past.one, `MWZ.Past.paper, `MWZ.Past.Later.major,
      `MWZ.Past.Early.earlier_meas, `MWZ.Past.Early.late_int, `MWZ.Past.Early.ordered_limit] do
    unless deps.contains n do throwError "Missing past dependency {n}"
    logInfo m!"Past paper proof depends on {n}"
  let wave ← mwzDependencies env [`MWZ.Past.waveform]
  for n in [`MWZ.Tilt.waveform, `MWZ.Past.finish, `MWZ.Past.difference,
      `MWZ.Past.Early.ordered_limit, `MWZ.Past.unweight, `MWZ.Past.direct_limit,
      `MWZ.Past.pair_eq, `MWZ.Past.late_sum, `MWZ.Past.Early.differentiate,
      `MWZ.Past.earlier_bound, `MWZ.Past.later_bound, `MWZ.Spectrum.evaluate] do
    unless wave.contains n do throwError "Waveform bypasses {n}"
    logInfo m!"Product waveform directly reaches {n}"
  for root in [`MWZ.Past.test, `MWZ.Tilt.result, `MWZ.Past.mixedDiff] do
    let raw ← mwzDependencies env [root]
    for n in [`MWZ.Tilt.switch, `MWZ.Tilt.length, `MWZ.Window.Split.mixed] do
      unless raw.contains n do throwError "Missing {n} in {root}"
    for n in raw do
      let u := privateToUserName n
      if [`Clock.InIn.damping, `MWZ.Spectrum.released, `MWZ.Spectrum.finalCoeff,
          `MWZ.Spectrum.profile, `MWZ.Tilt.profile, `MWZ.Flux.strength, `MWZ.Tilt.rate,
          `Clock.Paper.TeX.collapsedFinite, `MWZ.Span.damp, `MWZ.Spectrum.integralSum].contains u then
        throwError "Unexpected external coefficient or weight in {root}: {u}"
  logInfo "All removal checks passed."

set_option maxHeartbeats 1600001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Branch.paper]
  for n in [`MWZ.Past.paper, `MWZ.Order.combined, `MWZ.Past.all_right, `MWZ.Local.read_fp,
      `MWZ.Local.identify, `MWZ.Moving.both, `MWZ.Past.Early.ordered_limit, `MWZ.Past.earlier_bound,
      `Clock.InIn.diff_eval, `Clock.InIn.evaluate, `MWZ.Window.Split.direct_three,
      `MWZ.Branch.obs_meas, `MWZ.Branch.close_meas, `MWZ.Branch.close_limit,
      `MWZ.Branch.signed_limit, `MWZ.Branch.norm_amp, `MWZ.Branch.same_limit,
      `MWZ.Branch.diagonal_limit, `MWZ.Branch.input, `MWZ.Branch.mix4,
      `MWZ.Branch.boundary, `MWZ.Branch.recover, `MWZ.Branch.direct_tilt,
      `MWZ.Branch.direct_sample, `MWZ.Branch.direct_value, `MWZ.Branch.reg_sub,
      `MWZ.Branch.initial, `MWZ.Branch.join, `MWZ.Branch.small,
      `MWZ.Branch.big, `MWZ.Branch.later_bound, `MWZ.Branch.opposite_limit,
      `MWZ.Branch.off_limit, `MWZ.Branch.mask_le, `MWZ.Branch.regular,
      `MWZ.Branch.growth, `MWZ.Branch.double, `MWZ.Branch.matched,
      `MWZ.Branch.tail_int, `MWZ.Branch.mean_limit, `MWZ.Branch.half_inv,
      `MWZ.Branch.continuous, `MWZ.Branch.sample_eq, `MWZ.Branch.mixed,
      `MWZ.Branch.mixed_diff, `MWZ.Branch.arm_eq, `MWZ.Branch.pair_eq,
      `MWZ.Branch.region, `MWZ.Branch.region_zero, `MWZ.Branch.rest_zero,
      `MWZ.Branch.difference, `MWZ.Branch.reg_add, `MWZ.Branch.Transfer.add,
      `MWZ.Branch.isolate, `MWZ.Branch.close_sub, `MWZ.Branch.transfer,
      `MWZ.Branch.second_cont, `MWZ.Branch.late_sum, `MWZ.Branch.waveform,
      `MWZ.Branch.paper] do
    unless deps.contains n do throwError "Missing branch dependency {n}"
    logInfo m!"End paper proof depends on {n}"
  let wave ← mwzDependencies env [`MWZ.Branch.waveform]
  for n in [`MWZ.Branch.difference, `MWZ.Branch.pair_eq, `MWZ.Branch.double,
      `MWZ.Branch.isolate, `MWZ.Branch.transfer, `MWZ.Branch.mixed, `MWZ.Branch.direct_tilt,
      `MWZ.Branch.direct_sample, `MWZ.Branch.norm_amp, `MWZ.Branch.opposite_limit,
      `MWZ.Past.all_right, `MWZ.Local.read_fp, `MWZ.Past.Early.differentiate] do
    unless wave.contains n do throwError "Waveform bypasses {n}"
    logInfo m!"Two-arm waveform directly reaches {n}"
  let raw ← mwzDependencies env [`MWZ.Branch.signal]
  for n in [`MWZ.Tilt.switch, `MWZ.Window.Split.mixed, `MWZ.Window.Split.direct,
      `MWZ.Branch.mask, `MWZ.Branch.surface, `MWZ.Moving.common, `MWZ.Moving.last,
      `Clock.InIn.derivative, `Clock.InIn.hard, `MWZ.Branch.close] do
    unless raw.contains n do throwError "Missing {n} in branch integral"
  for n in raw do
    let u := privateToUserName n
    if [`MWZ.Spectrum.released,`MWZ.Spectrum.finalCoeff,`MWZ.Moving.out,`MWZ.Local.printedLocal,
        `MWZ.Moving.paper,`MWZ.Flux.strength,`Clock.Paper.TeX.collapsedFinite,`MWZ.Branch.fixed,
        `MWZ.Spectrum.integralSum,`MWZ.Local.fp,`MWZ.Moving.signalPair].contains u then
      throwError "Unexpected target coefficient in input {u}"
  logInfo "All branch checks passed."


set_option maxHeartbeats 1700001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Surface.paper]
  for n in [`MWZ.Mean.result, `MWZ.Past.waveform, `MWZ.Past.obstruction,
      `MWZ.Branch.recover, `MWZ.Local.read_fp, `MWZ.Spectrum.comparison,
      `MWZ.Trace.physical, `MWZ.Spectrum.exact_scale, `MWZ.Spectrum.distinct,
      `MWZ.Surface.limit, `MWZ.Surface.check_edge, `MWZ.Surface.subtract,
      `MWZ.Surface.integral, `MWZ.Surface.orient, `MWZ.Surface.sorted,
      `MWZ.Surface.values, `MWZ.Surface.large, `MWZ.Surface.read_moment,
      `MWZ.Surface.two, `MWZ.Surface.error_zero, `MWZ.Surface.displacement,
      `MWZ.Surface.expand, `MWZ.Surface.delta, `MWZ.Surface.identify,
      `MWZ.Surface.timed, `MWZ.Surface.stable, `MWZ.Surface.closed,
      `MWZ.Surface.hierarchy, `MWZ.Surface.agree, `MWZ.Surface.early,
      `MWZ.Surface.local_limit, `MWZ.Surface.waveform, `MWZ.Surface.test,
      `MWZ.Surface.agreement, `MWZ.Surface.paper, `MWZ.Surface.varying,
      `MWZ.Surface.fixed, `MWZ.Surface.separate, `MWZ.Surface.read] do
    unless deps.contains n do throwError "Missing surface dependency {n}"
    logInfo m!"Surface paper proof depends on {n}"
  let wave ← mwzDependencies env [`MWZ.Surface.waveform]
  for n in [`MWZ.Surface.read, `MWZ.Surface.displacement, `MWZ.Surface.error_zero,
      `MWZ.Surface.limit, `MWZ.Surface.integral, `MWZ.Flux.exact_phase, `MWZ.Flux.pair,
      `MWZ.Branch.direct_tilt, `MWZ.Trace.amount_eq, `MWZ.Flux.split, `MWZ.Flux.coeff_total,
      `MWZ.Branch.diagonal_limit, `MWZ.Branch.recover, `MWZ.Past.all_right] do
    unless wave.contains n do throwError "Waveform bypasses {n}"
    logInfo m!"Bare waveform reaches {n}"
  let raw ← mwzDependencies env [`MWZ.Surface.signal]
  for n in [`MWZ.Tilt.switch, `MWZ.Window.Split.mixed, `MWZ.Window.Split.direct,
      `MWZ.Branch.mask, `MWZ.Branch.sum4, `MWZ.Branch.signed, `MWZ.Surface.bare,
      `Clock.InIn.derivative, `Clock.InIn.hard, `MWZ.Branch.directValue] do
    unless raw.contains n do throwError "Missing {n} in raw integral"
  for n in raw do
    let u := privateToUserName n
    if [`MWZ.Spectrum.released,`MWZ.Spectrum.finalCoeff,`MWZ.Moving.out,`MWZ.Local.printedLocal,
        `MWZ.Moving.paper,`MWZ.Flux.strength,`Clock.Paper.TeX.collapsedFinite,`MWZ.Branch.fixed,
        `MWZ.Local.edge,`MWZ.Trace.harmonics,`MWZ.Flux.residue,`MWZ.Branch.surface,
        `MWZ.Moving.common,`MWZ.Branch.close,`MWZ.Branch.half,`MWZ.Branch.mean,
        `MWZ.Spectrum.integralSum,`MWZ.Local.fp,`MWZ.Moving.signalPair].contains u then
      throwError "Unexpected boundary or target coefficient in input {u}"
  logInfo "All surface checks passed."


set_option maxHeartbeats 1800001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Common.paper]
  for n in [`MWZ.Local.split_channel, `MWZ.Tilt.expansion, `MWZ.Surface.read, `MWZ.Mean.unique,
      `MWZ.Spectrum.emit_pull, `MWZ.Spectrum.distinct, `MWZ.Spectrum.comparison,
      `MWZ.Probe.Geometry.realizable, `MWZ.Local.unfiltered,
      `MWZ.Common.attached, `MWZ.Common.fix, `MWZ.Common.balanced,
      `MWZ.Common.weights, `MWZ.Common.moments, `MWZ.Common.finite,
      `MWZ.Common.once, `MWZ.Common.trees, `MWZ.Common.action,
      `MWZ.Common.approach, `MWZ.Common.attach_eq, `MWZ.Common.undo,
      `MWZ.Common.regular, `MWZ.Common.restore_tag, `MWZ.Common.raw_input,
      `MWZ.Common.large, `MWZ.Common.reverse, `MWZ.Common.evaluate,
      `MWZ.Common.value, `MWZ.Common.local_read, `MWZ.Common.four_read,
      `MWZ.Common.difference, `MWZ.Common.by_cases, `MWZ.Common.ordered,
      `MWZ.Common.equality, `MWZ.Common.undamp, `MWZ.Common.recombine,
      `MWZ.Common.sorted_quad, `MWZ.Common.physical, `MWZ.Common.phase,
      `MWZ.Common.sorted_read, `MWZ.Common.scaled_read, `MWZ.Common.replace,
      `MWZ.Common.cancellation, `MWZ.Common.removal, `MWZ.Common.one_tag,
      `MWZ.Common.tail_order, `MWZ.Common.realized, `MWZ.Common.paper,
      `MWZ.Common.at_fixed, `MWZ.Common.actual_time, `MWZ.Common.full,
      `MWZ.Common.drop, `MWZ.Common.nonconstant, `MWZ.Common.special,
      `MWZ.Common.unweighted, `MWZ.Common.control, `MWZ.Common.to_product,
      `MWZ.Common.switch_off] do
    unless deps.contains n do throwError "Missing raw dependency {n}"
    logInfo m!"Raw paper proof depends on {n}"
  let wave ← mwzDependencies env [`MWZ.Common.full]
  for n in [`MWZ.Common.cancellation,`MWZ.Common.attach_eq,`MWZ.Common.approach,`MWZ.Common.one_tag,
      `MWZ.Common.finite,`MWZ.Common.scaled_read,`MWZ.Surface.read,`MWZ.Flux.late,`MWZ.Local.read_fp,
      `MWZ.Tilt.moment,`MWZ.Tilt.expansion,`Shared.crossed_joint,`MWZ.Spectrum.exact_scale] do
    unless wave.contains n do throwError "Waveform bypasses {n}"
    logInfo m!"Raw waveform reaches {n}"
  let raw ← mwzDependencies env [`MWZ.Common.terms]
  for n in [`MWZ.Window.Split.rawAt,`MWZ.Branch.subterm,`MWZ.Tilt.switch,`MWZ.Order.inside,
      `MWZ.Common.insideOnly,`MWZ.Common.actual,`MWZ.Window.Split.direct,`MWZ.Window.Split.mixed,
      `MWZ.Common.timeIntegral,`MWZ.Common.kept,`MWZ.Trace.emitted] do
    unless raw.contains n do throwError "Missing {n} in raw integral"
  for n in raw do
    let u := privateToUserName n
    if [`MWZ.Spectrum.released,`MWZ.Spectrum.finalCoeff,`MWZ.Moving.out,`MWZ.Local.printedLocal,
        `MWZ.Moving.paper,`MWZ.Flux.strength,`Clock.Paper.TeX.collapsedFinite,`MWZ.Branch.fixed,
        `MWZ.Trace.harmonics,`MWZ.Flux.residue,`MWZ.Flux.atStart,
        `MWZ.Moving.common,`MWZ.Local.edge,`MWZ.Branch.surface,`MWZ.Order.clean,`MWZ.Common.diff,`MWZ.Branch.close,`MWZ.Branch.half,`MWZ.Branch.mean,
        `MWZ.Spectrum.integralSum,`MWZ.Local.fp,`MWZ.Moving.signalPair].contains u then
      throwError "Unexpected target coefficient in input {u}"
  let bare ← mwzDependencies env [`MWZ.Common.kept]
  for n in bare do
    let u := privateToUserName n
    if [`MWZ.Common.diff,`MWZ.Branch.surface,`MWZ.Moving.common,`MWZ.Local.edge,`MWZ.Window.Split.endpoint].contains u then
      throwError "Unexpected finite boundary in subtracted input {u}"
  logInfo "All raw checks passed."


set_option maxHeartbeats 1900001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Switch.paper]
  for n in [`MWZ.Local.split_channel,`MWZ.Common.trees,`MWZ.Common.action,
      `MWZ.Tilt.uniform,`MWZ.Tilt.product,`MWZ.Tilt.valid,`MWZ.Tilt.abs_moment,
      `MWZ.Probe.Geometry.realizable,`MWZ.Local.labels,`MWZ.Probe.same_window,
      `MWZ.Switch.result_window, `MWZ.Switch.arm_limit, `MWZ.Switch.term_limit,
      `MWZ.Switch.waveform, `MWZ.Switch.windows, `MWZ.Switch.remove,
      `MWZ.Switch.arm_window, `MWZ.Switch.sum_signed, `MWZ.Switch.fold_exact,
      `MWZ.Switch.next, `MWZ.Switch.small, `MWZ.Switch.raw,
      `MWZ.Switch.extraction, `MWZ.Switch.zero_split, `MWZ.Switch.dyson,
      `MWZ.Switch.soft_first, `MWZ.Switch.paths, `MWZ.Switch.nested,
      `MWZ.Switch.positive, `MWZ.Switch.nonlocal_check, `MWZ.Switch.after_windows,
      `MWZ.Switch.endpoint_check, `MWZ.Switch.powers, `MWZ.Switch.four,
      `MWZ.Switch.graph_four, `MWZ.Switch.pair_step, `MWZ.Switch.piece_step,
      `MWZ.Switch.roll, `MWZ.Switch.initial, `MWZ.Switch.exact_difference,
      `MWZ.Switch.one_end, `MWZ.Switch.single_read, `MWZ.Switch.measured,
      `MWZ.Switch.separate_weight, `MWZ.Switch.cut, `MWZ.Switch.one,
      `MWZ.Switch.repeat_at, `MWZ.Switch.rescale_each, `MWZ.Switch.interpolate,
      `MWZ.Switch.channel, `MWZ.Switch.error_eq, `MWZ.Switch.uniform,
      `MWZ.Switch.release, `MWZ.Switch.paper] do
    unless deps.contains n do throwError "Missing switch dependency {n}"
    logInfo m!"Switch paper proof depends on {n}"
  let wave ← mwzDependencies env [`MWZ.Switch.endpoint_check]
  for n in [`MWZ.Switch.extraction,`MWZ.Switch.arm_limit,`MWZ.Past.all_right,
      `MWZ.Switch.measured,`MWZ.Switch.single_read,`MWZ.Switch.fold_exact,
      `MWZ.Switch.cut,`MWZ.Order.both,`MWZ.Window.Split.factorize,
      `MWZ.Switch.channel,`MWZ.Switch.powers,`MWZ.Switch.nonlocal_check,`MWZ.Moving.both,
      `MWZ.Switch.windows,`MWZ.Switch.remove,`MWZ.Tilt.abs_moment,`MWZ.Tilt.uniform] do
    unless wave.contains n do throwError "Waveform bypasses {n}"
    logInfo m!"Switch waveform reaches {n}"
  let raw ← mwzDependencies env [`MWZ.Switch.channelPart]
  for n in [`MWZ.Tilt.channel,`MWZ.Tilt.switch,`Clock.BD.Schlafli.mode,`MWZ.Window.collapsed,
      `MWZ.Switch.read,`MWZ.Probe.samples,`MWZ.Tilt.graph,`MWZ.Window.weightA,
      `MWZ.Window.weightB,`MWZ.Window.weightC] do
    unless raw.contains n do throwError "Missing {n} in raw integral"
  for n in raw do
    let u := privateToUserName n
    if [`MWZ.Moving.out,`MWZ.Probe.printed,`MWZ.Common.terms,`MWZ.Local.edge,
        `MWZ.Tilt.momentValue,`MWZ.Tilt.error,`Clock.Paper.TeX.collapsedFinite,
        `MWZ.Window.Split.weighted,`MWZ.Switch.together,`MWZ.Switch.piece,`MWZ.Order.clean,
        `MWZ.Switch.arm,`MWZ.Switch.result,`MWZ.Switch.full,`MWZ.Switch.fold,`MWZ.Probe.diagonal,
        `MWZ.Trace.harmonics,`MWZ.Flux.residue,`MWZ.Switch.ordered,`MWZ.Moving.signalPair].contains u then
      throwError "Unexpected target coefficient in input {u}"
  logInfo "All switch checks passed."

set_option maxHeartbeats 2000001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Join.paper]
  for n in [`MWZ.Switch.zero_split,`MWZ.Common.recombine,`MWZ.Common.tail_order,
      `MWZ.Probe.Geometry.realizable,`MWZ.Local.identify,`MWZ.Common.evaluate,`MWZ.Spectrum.distinct,
      `MWZ.Join.no_tilt, `MWZ.Join.clear, `MWZ.Join.fold_limit,
      `MWZ.Join.switch_limit, `MWZ.Join.at_zero, `MWZ.Join.Result.add,
      `MWZ.Join.Result.scale, `MWZ.Join.single, `MWZ.Join.waveform,
      `MWZ.Join.primitive, `MWZ.Join.early_contact, `MWZ.Join.early_gradient,
      `MWZ.Join.turn, `MWZ.Join.side, `MWZ.Join.surface,
      `MWZ.Join.flat, `MWZ.Join.actual, `MWZ.Join.transfer,
      `MWZ.Join.exchange, `MWZ.Join.regroup, `MWZ.Join.mode,
      `MWZ.Join.expand, `MWZ.Join.positive, `MWZ.Join.separate,
      `MWZ.Join.selected, `MWZ.Join.isolate, `MWZ.Join.make,
      `MWZ.Join.First.add, `MWZ.Join.First.scale, `MWZ.Join.First.sub,
      `MWZ.Join.First.change, `MWZ.Join.only_past, `MWZ.Join.vanish,
      `MWZ.Join.additive_end, `MWZ.Join.four, `MWZ.Join.normalize,
      `MWZ.Join.modulus, `MWZ.Join.usable, `MWZ.Join.remove,
      `MWZ.Join.products, `MWZ.Join.contact, `MWZ.Join.combine,
      `MWZ.Join.weighted, `MWZ.Join.earlier_limit, `MWZ.Join.frozen,
      `MWZ.Join.past_branch, `MWZ.Join.past_edge, `MWZ.Join.ordered_quad,
      `MWZ.Join.recover, `MWZ.Join.realization, `MWZ.Join.same_end,
      `MWZ.Join.split_at, `MWZ.Join.evaluate, `MWZ.Join.isolate_sum,
      `MWZ.Join.readout, `MWZ.Join.restore_profile, `MWZ.Join.nz,
      `MWZ.Join.later, `MWZ.Join.right_tag, `MWZ.Join.right_limit,
      `MWZ.Join.scale_at, `MWZ.Join.size_scale, `MWZ.Join.lift_out,
      `MWZ.Join.restore, `MWZ.Join.compare, `MWZ.Join.unique,
      `MWZ.Join.check, `MWZ.Join.discrepancy, `MWZ.Join.special,
      `MWZ.Join.paper] do
    unless deps.contains n do throwError "Missing join dependency {n}"
    logInfo m!"Join paper proof depends on {n}"
  let wave ← mwzDependencies env [`MWZ.Join.check]
  for n in [`MWZ.Join.regroup,`MWZ.Join.actual,`MWZ.Join.scale_at,`MWZ.Join.earlier_limit,
      `MWZ.Join.single,`MWZ.Join.waveform,`MWZ.Join.normalize,`MWZ.Join.isolate,`MWZ.Join.readout,
      `MWZ.Join.restore_profile,`MWZ.Common.tail_order,`MWZ.Common.raw_input,`MWZ.Common.undo,
      `MWZ.Tilt.value_at,`MWZ.Past.all_right,`MWZ.Surface.identify,`MWZ.Mean.from_past,
      `MWZ.Flux.late,`MWZ.Local.identify,`MWZ.Join.compare] do
    unless wave.contains n do throwError "Waveform bypasses {n}"
    logInfo m!"Join waveform reaches {n}"
  let raw ← mwzDependencies env [`MWZ.Join.read]
  for n in [`MWZ.Join.comb,`MWZ.Join.measured,`MWZ.Join.integral,`MWZ.Join.orderedAt,
      `MWZ.Order.inside,`MWZ.Window.Split.rawAt,`MWZ.Tilt.switch,`MWZ.Window.Split.mixed,
      `MWZ.Window.Split.direct,`MWZ.Window.Split.moment,`MWZ.Join.packet,`MWZ.Switch.fold,
      `Clock.Bulk.SK.observation] do
    unless raw.contains n do throwError "Missing {n} in raw integral"
  for n in raw do
    let u := privateToUserName n
    if [`MWZ.Moving.out,`MWZ.Probe.printed,`MWZ.Common.terms,`MWZ.Local.edge,
        `MWZ.Tilt.momentValue,`MWZ.Tilt.error,`Clock.Paper.TeX.collapsedFinite,
        `MWZ.Join.coeff,`MWZ.Join.answer,`MWZ.Join.profile,`MWZ.Join.sum,`MWZ.Order.clean,
        `MWZ.Common.ctOnly,`MWZ.Common.actual,`MWZ.Common.timeIntegral,`MWZ.Tilt.leading,
        `MWZ.Trace.harmonics,`MWZ.Flux.residue,`MWZ.Spectrum.released,`MWZ.Local.printedLocal].contains u then
      throwError "Unexpected target coefficient in input {u}"
  logInfo "All join checks passed."


set_option maxHeartbeats 2100001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Sample.paper]
  for n in [`MWZ.Join.paper,`MWZ.Switch.nonlocal_check,`MWZ.Switch.zero_split,`MWZ.Common.recombine,`MWZ.Common.tail_order,
      `MWZ.Probe.Geometry.realizable,`MWZ.Local.identify,`MWZ.Common.evaluate,`MWZ.Spectrum.distinct,
      `MWZ.Sample.repeat_at, `MWZ.Sample.rescale_each, `MWZ.Sample.interpolate,
      `MWZ.Sample.baseline, `MWZ.Sample.add_local, `MWZ.Sample.wave,
      `MWZ.Sample.same, `MWZ.Sample.uniform, `MWZ.Sample.remove,
      `MWZ.Sample.stop, `MWZ.Sample.independent_off, `MWZ.Sample.regroup,
      `MWZ.Sample.anchor, `MWZ.Sample.small, `MWZ.Sample.raw,
      `MWZ.Sample.extraction, `MWZ.Sample.off, `MWZ.Sample.separate,
      `MWZ.Sample.reg, `MWZ.Sample.smaller, `MWZ.Sample.sequence_eq,
      `MWZ.Sample.block_eq, `MWZ.Sample.left_total, `MWZ.Sample.factor,
      `MWZ.Sample.forward, `MWZ.Sample.reversed, `MWZ.Sample.diagonal_soft,
      `MWZ.Sample.physical, `MWZ.Sample.exact_scan, `MWZ.Sample.four,
      `MWZ.Sample.graph_four, `MWZ.Sample.pair_step, `MWZ.Sample.piece_step,
      `MWZ.Sample.roll, `MWZ.Sample.initial, `MWZ.Sample.exact_difference,
      `MWZ.Sample.filter_congr, `MWZ.Sample.rebuild_congr, `MWZ.Sample.compare,
      `MWZ.Sample.cut, `MWZ.Sample.one, `MWZ.Sample.channel_eq,
      `MWZ.Sample.paper] do
    unless deps.contains n do throwError "Missing sample dependency {n}"
    logInfo m!"Sample paper proof depends on {n}"
  let wave ← mwzDependencies env [`MWZ.Sample.wave]
  for n in [`MWZ.Sample.exact_scan,`MWZ.Sample.physical,`MWZ.Sample.anchor,`MWZ.Sample.extraction,
      `MWZ.Sample.independent_off,`MWZ.Sample.sequence_eq,`MWZ.Sample.regroup,`MWZ.Sample.cut,
      `MWZ.Sample.block_eq,`MWZ.Sample.reversed,`MWZ.Sample.rebuild_congr,`MWZ.Join.check,
      `MWZ.Join.regroup,`MWZ.Join.actual,`MWZ.Join.scale_at,`MWZ.Join.earlier_limit,
      `MWZ.Join.single,`MWZ.Join.waveform,`MWZ.Join.normalize,`MWZ.Join.isolate,`MWZ.Join.readout,
      `MWZ.Join.restore_profile,`MWZ.Common.tail_order,`MWZ.Common.raw_input,`MWZ.Common.undo,
      `MWZ.Tilt.value_at,`MWZ.Past.all_right,`MWZ.Surface.identify,`MWZ.Mean.from_past,
      `MWZ.Flux.late,`MWZ.Local.identify,`MWZ.Join.compare] do
    unless wave.contains n do throwError "Waveform bypasses {n}"
    logInfo m!"Sample waveform reaches {n}"
  let raw ← mwzDependencies env [`MWZ.Sample.result]
  for n in [`MWZ.Join.comb,`MWZ.Join.measured,`MWZ.Sample.scan,`MWZ.Sample.sampled,
      `MWZ.Sample.read,`MWZ.Sample.channelPart,`MWZ.Sample.channel,`MWZ.Sample.graph,
      `MWZ.Sample.side,`MWZ.Sample.extra,`MWZ.Tilt.switch,`MWZ.Window.segment,`MWZ.Window.Dline,
      `MWZ.Window.weightA,`MWZ.Window.weightB,`MWZ.Window.weightC,`Clock.BD.Schlafli.mode,
      `MWZ.Probe.Geometry.quad,`Clock.Bulk.SK.observation] do
    unless raw.contains n do throwError "Missing {n} in raw integral"
  for n in raw do
    let u := privateToUserName n
    if [`MWZ.Join.integral,`MWZ.Join.packet,`MWZ.Switch.fold,`MWZ.Sample.independent,
        `MWZ.Sample.together,`MWZ.Join.read,`MWZ.Moving.out,`MWZ.Probe.printed,`MWZ.Common.terms,`MWZ.Local.edge,
        `MWZ.Tilt.momentValue,`MWZ.Tilt.error,`Clock.Paper.TeX.collapsedFinite,
        `MWZ.Join.coeff,`MWZ.Join.answer,`MWZ.Join.profile,`MWZ.Join.sum,`MWZ.Order.clean,
        `MWZ.Common.ctOnly,`MWZ.Common.actual,`MWZ.Common.timeIntegral,`MWZ.Tilt.leading,
        `MWZ.Trace.harmonics,`MWZ.Flux.residue,`MWZ.Spectrum.released,`MWZ.Local.printedLocal].contains u then
      throwError "Unexpected target coefficient in input {u}"
  logInfo "All sample checks passed."

set_option maxHeartbeats 2100002 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Replay.large]
  for n in [`MWZ.Replay.large,`MWZ.Replay.combined,`MWZ.Replay.evaluate,`MWZ.Replay.phase,
      `MWZ.Replay.repeat_phase,`MWZ.Replay.resolve,`MWZ.Spectrum.comparison,`MWZ.Spectrum.exact_scale,
      `MWZ.Sample.wave,`MWZ.Sample.baseline,`MWZ.Probe.cycles,`MWZ.Switch.nonlocal_check,
      `MWZ.Sample.extraction,`MWZ.Sample.physical,`MWZ.Join.waveform,`MWZ.Local.sum_paper] do
    unless deps.contains n do throwError "Missing replay dependency {n}"
    logInfo m!"Replay large limit reaches {n}"
  let raw ← mwzDependencies env [`MWZ.Replay.signal]
  for n in [`MWZ.Replay.localPart,`MWZ.Replay.nonlocalPart,`MWZ.Replay.sampleAt,
      `MWZ.Probe.path,`MWZ.Sample.result,`MWZ.Sample.sampled,`MWZ.Sample.graph,
      `Clock.BD.Schlafli.mode,`MWZ.Window.Dline,`MWZ.Tilt.ends] do
    unless raw.contains n do throwError "Missing replay input {n}"
  for n in raw do
    let u := privateToUserName n
    if [`MWZ.Probe.printed,`MWZ.Moving.paper,`Clock.Paper.TeX.collapsedFinite,`Clock.Paper.TeX.collapsedWave,
        `MWZ.Moving.a24,`MWZ.Local.printedLocal,`MWZ.Trace.harmonics,`MWZ.Spectrum.released,
        `MWZ.Join.integral,`MWZ.Switch.full,`MWZ.Switch.fold].contains u then
      throwError "Unexpected replay input {u}"
  logInfo "All replay checks passed."

set_option maxHeartbeats 2200001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Wedge.paper]
  for n in [`MWZ.Wedge.add, `MWZ.Wedge.surface, `MWZ.Wedge.base_end,
      `MWZ.Wedge.finite_end, `MWZ.Wedge.contrast, `MWZ.Wedge.common,
      `MWZ.Wedge.separate_arms, `MWZ.Wedge.read_edge, `MWZ.Wedge.read_direct,
      `MWZ.Wedge.spectrum, `MWZ.Wedge.total, `MWZ.Wedge.factor_eq,
      `MWZ.Wedge.sub_eq, `MWZ.Wedge.move_eq, `MWZ.Wedge.convergence,
      `MWZ.Wedge.restore, `MWZ.Wedge.attach, `MWZ.Wedge.addition,
      `MWZ.Wedge.separate, `MWZ.Wedge.original, `MWZ.Wedge.future_window,
      `MWZ.Wedge.after, `MWZ.Wedge.finish, `MWZ.Wedge.moment,
      `MWZ.Wedge.iterated, `MWZ.Wedge.cut_limit, `MWZ.Wedge.ordered,
      `MWZ.Wedge.tag, `MWZ.Wedge.split, `MWZ.Wedge.decompose,
      `MWZ.Wedge.divide, `MWZ.Wedge.limit, `MWZ.Wedge.first,
      `MWZ.Wedge.sample_mul, `MWZ.Wedge.resolve, `MWZ.Wedge.evaluate,
      `MWZ.Wedge.window_eq, `MWZ.Wedge.early, `MWZ.Wedge.ht,
      `MWZ.Wedge.bt, `MWZ.Wedge.start, `MWZ.Wedge.both,
      `MWZ.Wedge.one, `MWZ.Wedge.returned, `MWZ.Wedge.face,
      `MWZ.Wedge.envelope, `MWZ.Wedge.exists_path, `MWZ.Wedge.tends,
      `MWZ.Wedge.remove, `MWZ.Wedge.isolate_sum, `MWZ.Wedge.extract,
      `MWZ.Wedge.reconstruct, `MWZ.Wedge.measured, `MWZ.Wedge.fixed_limit,
      `MWZ.Wedge.continuous, `MWZ.Wedge.insert, `MWZ.Wedge.raw_eq,
      `MWZ.Wedge.full_window, `MWZ.Wedge.identify, `MWZ.Wedge.average,
      `MWZ.Wedge.samples, `MWZ.Wedge.later, `MWZ.Wedge.scale,
      `MWZ.Wedge.dilation, `MWZ.Wedge.compare_comb, `MWZ.Wedge.compare_diff,
      `MWZ.Wedge.compare_read, `MWZ.Wedge.linear, `MWZ.Wedge.isolate,
      `MWZ.Wedge.read_value, `MWZ.Wedge.transport, `MWZ.Wedge.faithful,
      `MWZ.Wedge.simultaneous, `MWZ.Wedge.closed_limit, `MWZ.Wedge.remainder,
      `MWZ.Wedge.silent, `MWZ.Sample.physical, `MWZ.Sample.anchor,
      `MWZ.Sample.extraction, `MWZ.Sample.regroup, `MWZ.Join.packet,
      `MWZ.Join.weighted, `MWZ.Join.scale_at, `MWZ.Switch.arm_window,
      `MWZ.Tilt.abs_moment, `MWZ.Trace.distribute, `MWZ.Trace.at_vertex,
      `MWZ.Trace.smaller, `MWZ.Flux.late, `MWZ.Mean.from_past,
      `MWZ.Common.raw_input, `MWZ.Common.tail_order, `MWZ.Join.expand,
      `MWZ.Join.isolate, `MWZ.Join.normalize, `MWZ.Join.compare,
      `MWZ.Join.regroup, `MWZ.Join.actual, `MWZ.Tilt.expansion,
      `MWZ.Local.identify, `MWZ.Past.all_right, `MWZ.Replay.combined,
      `MWZ.Replay.resolve] do
    unless deps.contains n do throwError "Missing moving-window dependence {n}"
    logInfo m!"Wedge paper reaches {n}"
  let raw ← mwzDependencies env [`MWZ.Wedge.result]
  for n in [`MWZ.Join.comb,`MWZ.Join.measured,`MWZ.Sample.scan,`MWZ.Sample.sampled,`MWZ.Wedge.recover,
    `MWZ.Sample.channelPart,`MWZ.Sample.graph,`MWZ.Window.Dline,`MWZ.Sample.extra] do
    unless raw.contains n do throwError "Missing sampled input {n}"
  for n in raw do
    let u := privateToUserName n
    if [`MWZ.Join.integral,`MWZ.Join.packet,`MWZ.Switch.fold,`MWZ.Sample.independent,
        `MWZ.Join.read,`MWZ.Moving.out,`MWZ.Order.clean,`MWZ.Common.timeIntegral,
        `MWZ.Tilt.momentValue,`MWZ.Tilt.error,`Clock.Paper.TeX.collapsedFinite,`MWZ.Wedge.coeff,
        `MWZ.Wedge.remaining,`MWZ.Wedge.Controls,`MWZ.Wedge.source,`MWZ.Wedge.answer,`MWZ.Wedge.flux,
        `MWZ.Tilt.leading,`MWZ.Trace.harmonics,`MWZ.Flux.residue,`MWZ.Spectrum.released,`MWZ.Local.printedLocal].contains u then
      throwError "Unexpected target in moving-window reader {u}"
  let other ← mwzDependencies env [`MWZ.Wedge.criterion,`MWZ.Wedge.gap,`MWZ.Wedge.equal_time,
    `MWZ.Wedge.first_read,`MWZ.Wedge.h_first]
  for n in [`MWZ.Wedge.simultaneous,`MWZ.Wedge.isolate,`MWZ.Wedge.first,`MWZ.Wedge.fixed_limit,
      `MWZ.Wedge.decompose,`MWZ.Trace.distribute,`MWZ.Trace.at_vertex] do
    unless other.contains n do throwError "Missing independent branch {n}"
  logInfo "All wedge checks passed."

set_option maxHeartbeats 2300001 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Even.paper]
  for n in [`MWZ.Even.bound, `MWZ.Even.point, `MWZ.Even.at_strip,
      `MWZ.Even.isolate_strip, `MWZ.Even.strip_test, `MWZ.Even.crop_eq,
      `MWZ.Even.finite, `MWZ.Even.common, `MWZ.Even.recover,
      `MWZ.Even.far_half, `MWZ.Even.one_far, `MWZ.Even.two_far,
      `MWZ.Even.mask_reg, `MWZ.Even.gated, `MWZ.Even.single,
      `MWZ.Even.double, `MWZ.Even.change_row, `MWZ.Even.change_tag,
      `MWZ.Even.scan, `MWZ.Even.past_ok, `MWZ.Even.trunk_norm,
      `MWZ.Even.past_limit, `MWZ.Even.parts, `MWZ.Even.separate,
      `MWZ.Even.regular_tag, `MWZ.Even.diagonal, `MWZ.Even.inner_diff,
      `MWZ.Even.strip_eq, `MWZ.Even.strip_row, `MWZ.Even.jump_eq,
      `MWZ.Even.split_none, `MWZ.Even.row_limit, `MWZ.Even.cycled,
      `MWZ.Even.past_tags, `MWZ.Even.adjust, `MWZ.Even.each,
      `MWZ.Even.away, `MWZ.Even.region_sub, `MWZ.Even.gap_zero,
      `MWZ.Even.gap_limit, `MWZ.Even.principal, `MWZ.Even.remove_cubic,
      `MWZ.Even.reduction, `MWZ.Even.isolate_jump, `MWZ.Sample.physical,
      `MWZ.Trace.smaller, `MWZ.Trace.at_vertex, `MWZ.Flux.atStart,
      `MWZ.Join.integral, `MWZ.Tilt.leading, `MWZ.Wedge.paper,
      `MWZ.Wedge.isolate, `MWZ.Wedge.decompose, `MWZ.Wedge.compare_read,
      `MWZ.Mean.separate, `MWZ.Span.pull, `MWZ.Span.zone,
      `MWZ.Wedge.remaining, `MWZ.Replay.combined] do
    unless deps.contains n do throwError "Missing joint limit dependency {n}"
    logInfo m!"Even paper reaches {n}"
  let scan ← mwzDependencies env [`MWZ.Even.scan]
  for n in [`MWZ.Even.isolate_strip,`MWZ.Even.strip_test,`MWZ.Even.strip_row,`MWZ.Even.parts,
      `MWZ.Even.one_far,`MWZ.Even.two_far,`MWZ.Even.inner_diff,`MWZ.Even.past_limit,
      `MWZ.Even.common,`MWZ.Even.diagonal,`MWZ.Even.principal,`MWZ.Wedge.isolate,`MWZ.Sample.physical] do
    unless scan.contains n do throwError "Missing independent joint limit step {n}"
  for n in [`MWZ.Wedge.paper,`MWZ.Wedge.convergence,`MWZ.Wedge.envelope,`MWZ.Wedge.Controls] do
    if scan.contains n then throwError "Unexpected speed hypothesis {n}"
  let raw ← mwzDependencies env [`MWZ.Even.stripRead]
  for n in [`MWZ.Join.measured,`MWZ.Even.stripRow,`MWZ.Trace.inner,`MWZ.Trace.contactRem,
      `MWZ.Trace.gradRem,`MWZ.Tilt.tilt,`MWZ.Window.Split.subIntegral] do
    unless raw.contains n do throwError "Missing strip integral {n}"
  for n in raw do
    let u := privateToUserName n
    if [`MWZ.Sample.scan,`MWZ.Join.integral,`MWZ.Wedge.remaining,`MWZ.Wedge.frozen,`MWZ.Even.jump,
        `MWZ.Trace.smallPart,`MWZ.Trace.finite,`MWZ.Even.val,`MWZ.Even.boundary,`MWZ.Wedge.Controls,
        `MWZ.Trace.harmonics,`MWZ.Spectrum.released,`Clock.Paper.TeX.collapsedFinite].contains u then
      throwError "Unexpected target in strip formula {u}"
  logInfo "All even checks passed."

set_option maxHeartbeats 3500000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Strip.paper]
  for n in [`MWZ.Strip.lower,
      `MWZ.Strip.upper,
      `MWZ.Strip.le,
      `MWZ.Strip.rank.add,
      `MWZ.Strip.rank.sub,
      `MWZ.Strip.rank.mul,
      `MWZ.Strip.rank.scale,
      `MWZ.Strip.rank.same,
      `MWZ.Strip.rank.weaken,
      `MWZ.Strip.lift,
      `MWZ.Strip.rankZero,
      `MWZ.Strip.power,
      `MWZ.Strip.exp4,
      `MWZ.Strip.small,
      `MWZ.Strip.leg_jet,
      `MWZ.Strip.speed_jet,
      `MWZ.Strip.density_bound,
      `MWZ.Strip.pair,
      `MWZ.Strip.packet_diff,
      `MWZ.Strip.edge,
      `MWZ.Strip.small_leg,
      `MWZ.Strip.small_sp,
      `MWZ.Strip.reg_direct,
      `MWZ.Strip.reg_slope,
      `MWZ.Strip.reg_mixed,
      `MWZ.Strip.osc_reg,
      `MWZ.Strip.product,
      `MWZ.Strip.integrand,
      `MWZ.Strip.cube_reg,
      `MWZ.Strip.cube,
      `MWZ.Strip.mag_osc,
      `MWZ.Strip.integrated,
      `MWZ.Strip.area_sub,
      `MWZ.Strip.rem_sub,
      `MWZ.Strip.direct_regular,
      `MWZ.Strip.slope_regular,
      `MWZ.Strip.both_regular,
      `MWZ.Strip.mixed_regular,
      `MWZ.Strip.direct_eq,
      `MWZ.Strip.slope_eq,
      `MWZ.Strip.exact_inner,
      `MWZ.Strip.mixed_eq,
      `MWZ.Strip.attach,
      `MWZ.Strip.piece,
      `MWZ.Strip.fourth,
      `MWZ.Strip.model_reg,
      `MWZ.Strip.scale,
      `MWZ.Strip.late_reg,
      `MWZ.Strip.kernel_reg,
      `MWZ.Strip.square,
      `MWZ.Strip.uniform,
      `MWZ.Strip.time_reg,
      `MWZ.Strip.integr_reg,
      `MWZ.Strip.prim_reg,
      `MWZ.Strip.past,
      `MWZ.Strip.future_part,
      `MWZ.Strip.each,
      `MWZ.Strip.chart,
      `MWZ.Strip.sum_signs,
      `MWZ.Strip.diameter_eq,
      `MWZ.Strip.sixth,
      `MWZ.Strip.scale_diff,
      `MWZ.Strip.scale_comb,
      `MWZ.Strip.scale_moment,
      `MWZ.Strip.stable,
      `MWZ.Strip.cancel,
      `MWZ.Strip.joint_limit,
      `MWZ.Strip.reconstruct,
      `MWZ.Strip.read_value,
      `MWZ.Strip.average,
      `MWZ.Wedge.samples,
      `MWZ.Even.isolate_strip,
      `MWZ.Replay.combined,
      `MWZ.Wedge.common,
      `MWZ.FutureRate.uniform,
      `MWZ.FutureRate.later_bound,
      `MWZ.Even.strip_eq,
      `MWZ.Wedge.raw_eq,`MWZ.Wedge.decompose,`MWZ.Trace.at_vertex,`MWZ.Even.each,`MWZ.Even.change_tag] do
    unless deps.contains n do throwError "Missing strip step {n}"
    logInfo m!"Strip waveform reaches {n}"
  for n in [`MWZ.Wedge.Controls,`MWZ.Wedge.Below,`MWZ.Wedge.envelope,`MWZ.Wedge.paper,
    `MWZ.Even.paper,`MWZ.FutureRate.allowed,`MWZ.FutureRate.paper,`MWZ.FutureRate.Valid] do
    if deps.contains n then throwError "Unexpected path condition {n}"
  let raw ← mwzDependencies env [`MWZ.Strip.signal]
  for n in [`MWZ.Sample.scan,`MWZ.Strip.adjust,`MWZ.Wedge.readAt,`MWZ.Join.measured,
    `MWZ.Replay.nonlocalPart,`MWZ.Strip.recover] do
    unless raw.contains n do throwError "Missing input {n}"
  for n in [`MWZ.Strip.model,`MWZ.Strip.moment,`MWZ.Strip.allSigns,`MWZ.Strip.coeff,
      `MWZ.Even.stripKernel,`MWZ.Even.strip,`MWZ.Wedge.frozen,`MWZ.Trace.harmonics,
      `MWZ.Spectrum.released,`Clock.Paper.TeX.collapsedFinite] do
    if raw.contains n then throwError "Unexpected answer supplied in samples {n}"
  let compat ← mwzDependencies env [`MWZ.Strip.original]
  for n in [`MWZ.Strip.nested,`MWZ.Strip.joint_limit,`MWZ.Wedge.iterated] do
    unless compat.contains n do throwError "Missing compatibility step {n}"
  logInfo "All strip checks passed."

set_option maxHeartbeats 5500000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Inner.paper]
  for n in [`MWZ.Inner.constant,
      `MWZ.Inner.has.add,
      `MWZ.Inner.has.sub,
      `MWZ.Inner.has.mul,
      `MWZ.Inner.has.scale,
      `MWZ.Inner.has.divide,
      `MWZ.Inner.has.same,
      `MWZ.Inner.has.out,
      `MWZ.Inner.plain,
      `MWZ.Inner.convolution,
      `MWZ.Inner.complete_line,
      `MWZ.Inner.packet,
      `MWZ.Inner.inner,
      `MWZ.Inner.part,
      `MWZ.Inner.rem,
      `MWZ.Inner.direct,
      `MWZ.Inner.grad,
      `MWZ.Inner.finite,
      `MWZ.Inner.small,
      `MWZ.Inner.value,
      `MWZ.Inner.common,
      `MWZ.Inner.sum,
      `MWZ.Inner.separate,
      `MWZ.Inner.regular_tag,
      `MWZ.Inner.diagonal,
      `MWZ.Inner.rest,
      `MWZ.Inner.panel,
      `MWZ.Inner.kernel,
      `MWZ.Inner.integr,
      `MWZ.Inner.oscillator,
      `MWZ.Inner.primitive,
      `MWZ.Inner.past,
      `MWZ.Inner.future_part,
      `MWZ.Inner.each,
      `MWZ.Inner.finishes.add,
      `MWZ.Inner.finishes.sub,
      `MWZ.Inner.finishes.scale,
      `MWZ.Inner.finishes.congr,
      `MWZ.Inner.combined,
      `MWZ.Inner.sum_signs,
      `MWZ.Inner.sixth,
      `MWZ.Inner.early_gap,
      `MWZ.Inner.trunk_limit,
      `MWZ.Inner.initial_tags,
      `MWZ.Inner.piece_limit,
      `MWZ.Inner.remainder,
      `MWZ.Inner.fixed,
      `MWZ.Inner.finishes.dilate,
      `MWZ.Inner.finishes.divide,
      `MWZ.Inner.combination,
      `MWZ.Inner.measurement,
      `MWZ.Inner.finishes.adjust,
      `MWZ.Inner.exact_read,
      `MWZ.Inner.endpoint,
      `MWZ.Inner.successive,
      `MWZ.Inner.reconstruct,
      `MWZ.Inner.read_value,
      `MWZ.Inner.average,
      `MWZ.Strip.nested,
      `MWZ.Strip.joint_limit,
      `MWZ.Strip.scale_moment,
      `MWZ.Wedge.iterated,
      `MWZ.Wedge.samples,
      `MWZ.Wedge.equal_time,
      `MWZ.Even.change_tag,
      `MWZ.Even.remove_cubic,
      `MWZ.Replay.combined,
      `MWZ.Strip.chart,
      `MWZ.FutureRate.uniform,
      `MWZ.Strip.uniform,
      `MWZ.Wedge.common,
      `MWZ.Trace.at_vertex] do
    unless deps.contains n do throwError "Missing inner step {n}"
    logInfo m!"Inner waveform reaches {n}"
  for n in [`MWZ.Strip.paper,`MWZ.Strip.original,`MWZ.Strip.reconstruct,`MWZ.FutureRate.allowed,
      `MWZ.Wedge.Controls,`MWZ.Even.paper] do
    if deps.contains n then throwError "Unexpected use of a previous endpoint assumption {n}"
  let raw ← mwzDependencies env [`MWZ.Inner.signal]
  for n in [`MWZ.Sample.scan,`MWZ.Strip.adjust,`MWZ.Wedge.readAt,`MWZ.Join.measured,
      `MWZ.Replay.nonlocalPart,`MWZ.Inner.recover] do
    unless raw.contains n do throwError "Missing input {n}"
  for n in [`MWZ.Strip.model,`MWZ.Strip.moment,`MWZ.Strip.allSigns,`MWZ.Strip.coeff,
      `MWZ.Even.stripKernel,`MWZ.Even.strip,`MWZ.Wedge.frozen,`MWZ.Trace.harmonics,
      `MWZ.Spectrum.released,`Clock.Paper.TeX.collapsedFinite,`MWZ.Inner.subtracted,
      `MWZ.Tilt.leading,`MWZ.Strip.recover] do
    if raw.contains n then throwError "Unexpected answer supplied in samples {n}"
  logInfo "All inner checks passed."


set_option maxHeartbeats 5800000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Incline.paper]
  for n in [`MWZ.Incline.uniform_arc,
      `MWZ.Incline.weight_diff,
      `MWZ.Incline.straighten,
      `MWZ.Incline.light_bound,
      `MWZ.Incline.arc_estimate,
      `MWZ.Incline.past_arc,
      `MWZ.Incline.time_lt,
      `MWZ.Incline.light_poly,
      `MWZ.Incline.elem,
      `MWZ.Incline.real_edge,
      `MWZ.Incline.flip_src,
      `MWZ.Incline.reverse_edge,
      `MWZ.Incline.separate,
      `MWZ.Incline.both,
      `MWZ.Incline.to_past,
      `MWZ.Incline.to_future,
      `MWZ.Incline.endpoint,
      `MWZ.Incline.error,
      `MWZ.Incline.per_source,
      `MWZ.Incline.coefficient,
      `MWZ.Incline.residue,
      `MWZ.Incline.difference,
      `MWZ.Incline.paper,
      `MWZ.Inner.paper,
      `MWZ.Inner.reconstruct,
      `MWZ.Inner.fixed,
      `MWZ.Wedge.samples,
      `MWZ.Replay.combined,
      `MWZ.Flux.eval,
      `MWZ.Flux.coeff_total,
      `MWZ.Flux.coeff_sum,
      `MWZ.Flux.answer,
      `MWZ.Flux.to_final,
      `MWZ.Flux.exact_phase,
      `MWZ.Flux.pair,
      `MWZ.Flux.transfer,
      `Clock.Bulk.SoftRetarded.moment_agreement,
      `Clock.Bulk.SoftRetarded.greenMix_eval] do
    unless deps.contains n do throwError "Missing contour step {n}"
    logInfo m!"Inclined integral reaches {n}"
  let raw ← mwzDependencies env [`MWZ.Incline.correction]
  for n in [`MWZ.Incline.path, `MWZ.Incline.raw, `MWZ.Incline.arcPart, `MWZ.Incline.weight,
      `MWZ.Incline.normal, `MWZ.Incline.main, `MWZ.Window.Split.srcCoef, `MWZ.Flux.field,
      `MWZ.Flux.spread, `MWZ.Flux.combine, `MWZ.Moving.out] do
    unless raw.contains n do throwError "Missing contour ingredient {n}"
  for n in [`MWZ.Incline.corner, `MWZ.Flux.final, `MWZ.Flux.value, `MWZ.Flux.coeffAt,
      `MWZ.Trace.harmonics, `MWZ.Flux.strength, `MWZ.Flux.residue, `MWZ.Inner.signal,
      `Clock.Paper.TeX.collapsedFinite, `Clock.BD.g] do
    if raw.contains n then throwError "Unexpected input to earlier mixing calculation {n}"
  logInfo "All inclination checks passed."


set_option maxHeartbeats 5800000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.LogPlane.paper]
  for n in [`MWZ.LogPlane.estimate,
      `MWZ.LogPlane.deriv,
      `MWZ.LogPlane.uniform,
      `MWZ.LogPlane.series,
      `MWZ.LogPlane.holomorphic,
      `MWZ.LogPlane.match_real,
      `MWZ.LogPlane.data_deriv,
      `MWZ.LogPlane.continue_real,
      `MWZ.LogPlane.pos_diff,
      `MWZ.LogPlane.neg_diff,
      `MWZ.LogPlane.pos_real,
      `MWZ.LogPlane.neg_real,
      `MWZ.LogPlane.edge_der,
      `MWZ.LogPlane.edge_time,
      `MWZ.LogPlane.edge_eta,
      `MWZ.LogPlane.Path.change_var,
      `MWZ.LogPlane.Path.regular,
      `MWZ.LogPlane.Path.ftc,
      `MWZ.LogPlane.Path.eval,
      `MWZ.LogPlane.real_bond,
      `MWZ.LogPlane.part_eval,
      `MWZ.LogPlane.kernel_entire,
      `MWZ.LogPlane.answer_diff,
      `MWZ.LogPlane.split_point,
      `MWZ.LogPlane.tie,
      `MWZ.LogPlane.leaf_eval,
      `MWZ.LogPlane.node_reg,
      `MWZ.LogPlane.bond_reg,
      `MWZ.LogPlane.two_reg,
      `MWZ.LogPlane.attach_eval,
      `MWZ.LogPlane.two_eval,
      `MWZ.LogPlane.three_eval,
      `MWZ.LogPlane.product,
      `MWZ.LogPlane.four_eval,
      `MWZ.LogPlane.phase_edge,
      `MWZ.LogPlane.interaction_diff,
      `MWZ.LogPlane.interaction_edge,
      `MWZ.LogPlane.light_diff,
      `MWZ.LogPlane.light_edge,
      `MWZ.LogPlane.vol_diff,
      `MWZ.LogPlane.vol_edge,
      `MWZ.LogPlane.pair_real,
      `MWZ.LogPlane.center_real,
      `MWZ.LogPlane.mix_real,
      `MWZ.LogPlane.deform,
      `MWZ.LogPlane.deform_channel,
      `MWZ.LogPlane.reroute,
      `MWZ.LogPlane.single_switch,
      `MWZ.LogPlane.double_switch,
      `MWZ.LogPlane.untie,
      `MWZ.LogPlane.original,
      `MWZ.LogPlane.straight_sample,
      `MWZ.LogPlane.void,
      `MWZ.LogPlane.finite,
      `MWZ.LogPlane.geometry,
      `MWZ.LogPlane.read_eq,
      `MWZ.LogPlane.portion_eq,
      `MWZ.LogPlane.scan_real,
      `MWZ.LogPlane.result_real,
      `MWZ.LogPlane.waveform,
      `MWZ.LogPlane.paper,
      `MWZ.Inner.paper,
      `MWZ.Order.under,
      `MWZ.Window.Split.two,
      `MWZ.Sample.separate,
      `MWZ.Inner.reconstruct,
      `MWZ.Wedge.samples,
      `MWZ.Flux.answer,
      `MWZ.Trace.at_vertex] do
    unless deps.contains n do throwError "Missing log-plane step {n}"
    logInfo m!"Log-plane waveform reaches {n}"
  let raw ← mwzDependencies env [`MWZ.LogPlane.graph]
  for n in [`MWZ.LogPlane.graph,
      `MWZ.LogPlane.fourBody,
      `MWZ.LogPlane.threeBody,
      `MWZ.LogPlane.twoBody,
      `MWZ.LogPlane.bond,
      `MWZ.LogPlane.pos,
      `MWZ.LogPlane.neg,
      `MWZ.LogPlane.total,
      `MWZ.LogPlane.iterate,
      `MWZ.LogPlane.interaction,
      `MWZ.LogPlane.lamp,
      `MWZ.LogPlane.volumeTerm,
      `Clock.BD.Schlafli.mode,
      `Clock.BD.Schlafli.dmode,
      `MWZ.Sample.first,
      `MWZ.Sample.last] do
    unless raw.contains n do throwError "Missing graph ingredient {n}"
  for n in [`MWZ.Trace.harmonics,
      `MWZ.Flux.strength,
      `MWZ.Inner.signal,
      `Clock.Paper.TeX.collapsedFinite,
      `MWZ.Window.approxMode,
      `MWZ.Sample.channel,
      `MWZ.LogPlane.answer,
      `MWZ.LogPlane.outer,
      `MWZ.LogPlane.straight_sample,
      `MWZ.LogPlane.deform] do
    if raw.contains n then throwError "Unexpected graph input {n}"
  logInfo "All log-plane checks passed."


set_option maxHeartbeats 5800000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Sector.diagonal]
  for n in [`MWZ.LogPlane.eqn,
      `MWZ.LogPlane.boundRate_ge,
      `MWZ.LogPlane.V_bound,
      `MWZ.LogPlane.scaled,
      `MWZ.LogPlane.radius,
      `MWZ.LogPlane.sector,
      `MWZ.LogPlane.past_bound,
      `MWZ.LogPlane.data_norm,
      `MWZ.LogPlane.bd_pos,
      `MWZ.LogPlane.both,
      `MWZ.LogPlane.damped,
      `MWZ.LogPlane.vanishing,
      `MWZ.Sector.Bdd.mul,
      `MWZ.Sector.Bdd.add,
      `MWZ.Sector.Slow.mul,
      `MWZ.Sector.Slow.add,
      `MWZ.Sector.band,
      `MWZ.Sector.cosine,
      `MWZ.Sector.sw_re,
      `MWZ.Sector.Bdd.slow,
      `MWZ.Sector.fixed,
      `MWZ.Sector.Slow.neg,
      `MWZ.Sector.Slow.pow,
      `MWZ.Sector.weakEta,
      `MWZ.Sector.amp_norm,
      `MWZ.Sector.heavy,
      `MWZ.Sector.linear,
      `MWZ.Sector.light,
      `MWZ.Sector.phase,
      `MWZ.Sector.metric,
      `MWZ.Sector.coupling,
      `MWZ.Sector.position,
      `MWZ.Sector.jac_bound,
      `MWZ.Sector.cost,
      `MWZ.Sector.pair_cost,
      `MWZ.Sector.mix_cost,
      `MWZ.Sector.center_cost,
      `MWZ.Sector.Cost.bound,
      `MWZ.Sector.link,
      `MWZ.Sector.past,
      `MWZ.Sector.pts,
      `MWZ.Sector.slope,
      `MWZ.Sector.single,
      `MWZ.Sector.line,
      `MWZ.Sector.double,
      `MWZ.Sector.lift,
      `MWZ.Sector.est2,
      `MWZ.Sector.est3,
      `MWZ.Sector.est4,
      `MWZ.Sector.two,
      `MWZ.Sector.three,
      `MWZ.Sector.four,
      `MWZ.Sector.rates_pos,
      `MWZ.Sector.term,
      `MWZ.Sector.joints,
      `MWZ.Sector.approach,
      `MWZ.Sector.three_samples,
      `MWZ.Sector.six_samples,
      `MWZ.Sector.profile,
      `MWZ.Sector.cauchy,
      `MWZ.Sector.turn,
      `MWZ.Sector.smaller,
      `MWZ.Sector.shrinking,
      `MWZ.Sector.turns,
      `MWZ.Sector.uniform,
      `MWZ.Sector.exists_target,
      `MWZ.Sector.extraction,
      `MWZ.Sector.past_first,
      `MWZ.Sector.diagonal,
      `MWZ.LogPlane.finite,
      `MWZ.LogPlane.anchors,
      `MWZ.LogPlane.deform_channel,
      `MWZ.LogPlane.four_eval,
      `MWZ.Sample.extraction,
      `MWZ.Sample.exact_difference,
      `MWZ.Sample.channel_eq,
      `MWZ.Sample.piece_step,
      `MWZ.Sample.uniform,
      `MWZ.Probe.Geometry.realizable,
      `MWZ.Tilt.diagonal_rate] do
    unless deps.contains n do throwError "Missing past-first step {n}"
    logInfo m!"Past-first limit reaches {n}"
  let raw ← mwzDependencies env [`MWZ.Sector.six]
  for n in [`MWZ.Sector.sum,
      `MWZ.Sector.full,
      `MWZ.Sector.ray,
      `MWZ.LogPlane.fourBody,
      `MWZ.LogPlane.threeBody,
      `MWZ.LogPlane.twoBody,
      `MWZ.LogPlane.bond,
      `MWZ.LogPlane.pos,
      `MWZ.LogPlane.neg,
      `MWZ.LogPlane.total,
      `MWZ.LogPlane.iterate,
      `MWZ.LogPlane.interaction,
      `MWZ.LogPlane.lamp,
      `MWZ.LogPlane.volumeTerm,
      `Clock.BD.Schlafli.mode,
      `Clock.BD.Schlafli.dmode,
      `MWZ.Sample.first,
      `MWZ.Sample.last] do
    unless raw.contains n do throwError "Missing graph ingredient {n}"
  for n in [`MWZ.Sector.target,
      `MWZ.Sector.leading,
      `MWZ.LogPlane.graph,
      `MWZ.Trace.harmonics,
      `MWZ.Flux.strength,
      `MWZ.Inner.signal,
      `Clock.Paper.TeX.collapsedFinite,
      `MWZ.Window.approxMode,
      `MWZ.Sample.channel,
      `MWZ.LogPlane.answer,
      `MWZ.LogPlane.outer,
      `MWZ.LogPlane.straight_sample,
      `MWZ.LogPlane.deform] do
    if raw.contains n then throwError "Unexpected graph input {n}"
  logInfo "All sector checks passed."


set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Rate.read]
  for n in [`MWZ.Rate.domain_ms,
      `MWZ.Rate.low_ms,
      `MWZ.Rate.restrict_pair,
      `MWZ.Rate.region,
      `MWZ.Rate.mass_pos,
      `MWZ.Rate.mass_limit,
      `MWZ.Rate.region_le,
      `MWZ.Rate.pure,
      `MWZ.Rate.gap_two,
      `MWZ.Rate.cap_bound,
      `MWZ.Rate.cap_int,
      `MWZ.Rate.cap_limit,
      `MWZ.Rate.free_ms,
      `MWZ.Rate.weights,
      `MWZ.Rate.size_rest,
      `MWZ.Rate.rest,
      `MWZ.Rate.amount_limit,
      `MWZ.Rate.bound,
      `MWZ.Rate.sliced_meas,
      `MWZ.Rate.outer_int,
      `MWZ.Rate.remote_int,
      `MWZ.Rate.pay,
      `MWZ.Rate.transfer,
      `MWZ.Rate.sequence_eq,
      `MWZ.Rate.forward,
      `MWZ.Rate.reversed,
      `MWZ.Rate.regroup,
      `MWZ.Rate.original,
      `MWZ.Rate.test_ms,
      `MWZ.Rate.inner_eq,
      `MWZ.Rate.clip_ae,
      `MWZ.Rate.inner_limit,
      `MWZ.Rate.box_limit,
      `MWZ.Rate.source_int,
      `MWZ.Rate.source_diff,
      `MWZ.Rate.tilt_reg,
      `MWZ.Rate.expand,
      `MWZ.Rate.selected,
      `MWZ.Rate.kernel,
      `MWZ.Rate.act,
      `MWZ.Rate.same,
      `MWZ.Rate.MatchesRate.add,
      `MWZ.Rate.MatchesRate.mul,
      `MWZ.Rate.sums,
      `MWZ.Rate.MatchesRate.replace,
      `MWZ.Rate.box_int,
      `MWZ.Rate.compare_box,
      `MWZ.Rate.ordered_change,
      `MWZ.Rate.one,
      `MWZ.Rate.free_change,
      `MWZ.Rate.weighted,
      `MWZ.Rate.factors_term,
      `MWZ.Rate.ordered_term,
      `MWZ.Rate.product_change,
      `MWZ.Rate.sequence_change,
      `MWZ.Rate.all,
      `MWZ.Rate.compare,
      `MWZ.Rate.read,
      `MWZ.Sector.diagonal,
      `MWZ.Sector.exists_target,
      `MWZ.Sector.past_first,
      `MWZ.Sector.profile,
      `MWZ.LogPlane.deform_channel,
      `MWZ.Sample.channel_eq,
      `MWZ.Branch.pair_eq,
      `MWZ.Branch.later_bound,
      `MWZ.Branch.double,
      `MWZ.Past.Early.vanishes,
      `MWZ.Past.Early.uniform,
      `MWZ.Past.earlier_bound,
      `MWZ.Order.jump_eq,
      `MWZ.Tilt.abs_moment] do
    unless deps.contains n do throwError "Missing switch comparison {n}"
    logInfo m!"Rate comparison reaches {n}"
  let src ← mwzDependencies env [`MWZ.Rate.anchored]
  for n in [`MWZ.Rate.localPart, `MWZ.Rate.factors, `MWZ.Rate.sequence, `MWZ.Rate.switch,
            `MWZ.Order.act, `MWZ.Order.kernel, `MWZ.Join.packet, `MWZ.Window.Split.mixed,
            `MWZ.Window.Split.direct, `MWZ.Past.simple, `MWZ.Tilt.switch] do
    unless src.contains n do throwError "Missing weight or graph {n}"
  for n in [`MWZ.Sector.six, `MWZ.Sector.target, `MWZ.Sample.independent,
            `MWZ.Trace.harmonics, `MWZ.Flux.strength, `MWZ.Rate.amount, `MWZ.Past.gap,
            `MWZ.Inner.signal, `Clock.Paper.TeX.collapsedFinite] do
    if src.contains n then throwError "Unexpected anchored input {n}"
  logInfo "All rate checks passed."

set_option maxHeartbeats 10000000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.OpenEnd.read]
  for n in [`MWZ.Past.Early.exp_bound,
      `MWZ.Past.Early.exp_tail,
      `MWZ.Past.Early.exp0,
      `MWZ.Past.Early.exp1,
      `MWZ.Past.Early.pdifferentiate,
      `MWZ.Past.Early.pU_bound,
      `MWZ.Past.Early.pV_bound,
      `MWZ.Past.Early.pcorr_le,
      `MWZ.Past.Early.phigh,
      `MWZ.Past.Early.pcm,
      `MWZ.Past.Early.pcorr_int,
      `MWZ.Past.Early.pearly_int,
      `MWZ.Past.Early.pidentity,
      `MWZ.Past.Early.converges,
      `MWZ.Past.Early.pbound,
      `MWZ.OpenEnd.gate_ms,
      `MWZ.OpenEnd.strip_ms,
      `MWZ.OpenEnd.strip_le,
      `MWZ.OpenEnd.restrict,
      `MWZ.OpenEnd.off,
      `MWZ.OpenEnd.size,
      `MWZ.OpenEnd.paid,
      `MWZ.OpenEnd.fixed,
      `MWZ.OpenEnd.Path.strip_eq,
      `MWZ.OpenEnd.Path.gate_eq,
      `MWZ.OpenEnd.Tame.add,
      `MWZ.OpenEnd.Tame.change,
      `MWZ.OpenEnd.weighted_int,
      `MWZ.OpenEnd.integrate,
      `MWZ.OpenEnd.tail_meas,
      `MWZ.OpenEnd.line_meas,
      `MWZ.OpenEnd.line_major,
      `MWZ.OpenEnd.line_int,
      `MWZ.OpenEnd.line_limit,
      `MWZ.OpenEnd.arm_eq,
      `MWZ.OpenEnd.region_limit,
      `MWZ.OpenEnd.corner_major,
      `MWZ.OpenEnd.rest_limit,
      `MWZ.OpenEnd.piece_limit,
      `MWZ.OpenEnd.Path.doubled,
      `MWZ.OpenEnd.shared,
      `MWZ.OpenEnd.sample_past,
      `MWZ.OpenEnd.sample_diff,
      `MWZ.OpenEnd.all_four,
      `MWZ.OpenEnd.tilt_open,
      `MWZ.OpenEnd.converge,
      `MWZ.OpenEnd.traced,
      `MWZ.OpenEnd.pair_order,
      `MWZ.OpenEnd.pair_order_all,
      `MWZ.OpenEnd.exhaust,
      `MWZ.OpenEnd.right_limit,
      `MWZ.OpenEnd.latter_limit,
      `MWZ.OpenEnd.to_block,
      `MWZ.OpenEnd.weighted,
      `MWZ.OpenEnd.mixed_sum,
      `MWZ.OpenEnd.earlier_ms,
      `MWZ.OpenEnd.ordered_bound,
      `MWZ.OpenEnd.major_int,
      `MWZ.OpenEnd.two_int,
      `MWZ.OpenEnd.two_open,
      `MWZ.OpenEnd.double_limit,
      `MWZ.OpenEnd.double_int,
      `MWZ.OpenEnd.select,
      `MWZ.OpenEnd.direct_fubini,
      `MWZ.OpenEnd.direct_order,
      `MWZ.OpenEnd.pi_one,
      `MWZ.OpenEnd.divide,
      `MWZ.OpenEnd.lift1,
      `MWZ.OpenEnd.missing_bound,
      `MWZ.OpenEnd.capped,
      `MWZ.OpenEnd.point,
      `MWZ.OpenEnd.short,
      `MWZ.OpenEnd.single_gap,
      `MWZ.OpenEnd.three_match,
      `MWZ.OpenEnd.three_gap,
      `MWZ.OpenEnd.subterm_cut,
      `MWZ.OpenEnd.trio_eval,
      `MWZ.OpenEnd.direct_first,
      `MWZ.OpenEnd.open_trio,
      `MWZ.OpenEnd.simple_one,
      `MWZ.OpenEnd.derive,
      `MWZ.OpenEnd.pole_past,
      `MWZ.OpenEnd.direct_open,
      `MWZ.OpenEnd.direct_weighted,
      `MWZ.OpenEnd.direct_sum,
      `MWZ.OpenEnd.regroup,
      `MWZ.OpenEnd.ledger,
      `MWZ.OpenEnd.read_inner,
      `MWZ.OpenEnd.shape,
      `MWZ.OpenEnd.anchored,
      `MWZ.OpenEnd.read,
      `MWZ.Rate.read,
      `MWZ.Rate.compare,
      `MWZ.Rate.all,
      `MWZ.Rate.sequence_change,
      `MWZ.Rate.product_change,
      `MWZ.Sector.past_first,
      `MWZ.Sector.exists_target,
      `MWZ.LogPlane.deform_channel,
      `MWZ.Sample.channel_eq,
      `MWZ.Order.jump_eq,
      `MWZ.Branch.mixed_diff,
      `MWZ.Branch.difference,
      `MWZ.Surface.limit,
      `MWZ.Branch.direct_value,
      `MWZ.Branch.direct_sample,
      `MWZ.Join.early_contact,
      `MWZ.Join.early_gradient,
      `MWZ.Past.unweight,
      `MWZ.Past.differentiable,
      `MWZ.Spectrum.single_match,
      `MWZ.Flux.residue] do
    unless deps.contains n do throwError "Missing switch limit {n}"
    logInfo m!"Common switch removal reaches {n}"
  let separate ← mwzDependencies env [`MWZ.OpenEnd.simultaneous]
  for n in [`MWZ.OpenEnd.joint, `MWZ.OpenEnd.edge_zero, `MWZ.OpenEnd.strip4_zero,
            `MWZ.OpenEnd.all_four, `MWZ.Surface.limit, `MWZ.Flux.residue] do
    unless separate.contains n do throwError "Missing simultaneous limit {n}"
  let src ← mwzDependencies env [`MWZ.OpenEnd.value]
  for n in [`MWZ.OpenEnd.directLimit, `MWZ.OpenEnd.mixedLimit, `MWZ.OpenEnd.earlier,
            `MWZ.OpenEnd.contactAt, `MWZ.OpenEnd.strip4, `MWZ.OpenEnd.edge,
            `MWZ.Flux.residue, `MWZ.Join.packet, `MWZ.Window.Split.mixed,
            `MWZ.Window.Split.direct, `MWZ.Branch.fixed, `MWZ.Tilt.switch] do
    unless src.contains n do throwError "Missing limit term {n}"
  for n in [`MWZ.Sector.six, `MWZ.Sector.target, `MWZ.Sample.independent,
            `MWZ.Rate.anchored, `MWZ.Rate.localPart, `MWZ.Inner.signal, `Clock.Paper.TeX.collapsedFinite] do
    if src.contains n then throwError "Unexpected open input {n}"
  logInfo "All common switch limit checks passed."

set_option maxHeartbeats 25000000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Tie.paper]
  for n in [`MWZ.Tie.paper,
      `MWZ.Tie.total_limit,
      `MWZ.Tie.compare,
      `MWZ.Tie.local_read,
      `MWZ.Tie.far_read,
      `MWZ.Tie.same_samples,
      `MWZ.Tie.reconstruct,
      `MWZ.Tie.full,
      `MWZ.Tie.expansion,
      `MWZ.Tie.exact_all,
      `MWZ.Tie.ordered,
      `MWZ.Tie.split_tag,
      `MWZ.Tie.row,
      `MWZ.Tie.limits,
      `MWZ.Tie.lower,
      `MWZ.Tie.actual_double,
      `MWZ.Tie.triple_int,
      `MWZ.Tie.edge_vanish,
      `MWZ.Tie.edge_bound,
      `MWZ.Tie.residue_small,
      `MWZ.Tie.charge,
      `MWZ.Tie.packet,
      `MWZ.Tie.packet_future,
      `MWZ.Tie.contact_future,
      `MWZ.Tie.mixed_future,
      `MWZ.Tie.shifted,
      `MWZ.Tie.vanishes,
      `MWZ.Tie.pull,
      `MWZ.Tie.switch_shift,
      `MWZ.Tie.scale,
      `MWZ.Tie.after,
      `MWZ.Tie.each_small,
      `MWZ.Tie.last_small,
      `MWZ.Tie.surface,
      `MWZ.Tie.release,
      `MWZ.Tie.joint,
      `MWZ.Tie.at_soft,
      `MWZ.Tie.fold_all,
      `MWZ.Tie.product,
      `MWZ.Tie.test_change,
      `MWZ.Tie.early_lim,
      `MWZ.Tie.pairs_end,
      `MWZ.Tie.equals_a24,
      `MWZ.OpenEnd.read, `MWZ.OpenEnd.ledger, `MWZ.OpenEnd.direct_sum, `MWZ.OpenEnd.mixed_sum,
      `MWZ.Rate.free_change, `MWZ.Join.contact, `MWZ.Wedge.reconstruct, `MWZ.Join.compare,
      `MWZ.Sector.six_samples, `MWZ.Flux.residue, `MWZ.Spectrum.exact_scale,
      `MWZ.Tilt.value_at, `MWZ.Past.all_right, `MWZ.Moving.both, `MWZ.Local.sum_paper] do
    unless deps.contains n do throwError "Missing shared waveform proof {n}"
    logInfo m!"Shared waveform proof reaches {n}"
  let src ← mwzDependencies env [`MWZ.Tie.total]
  for n in [`MWZ.Tie.input, `MWZ.Tie.pairRead, `MWZ.Tie.sampleAt, `MWZ.Sector.six,
            `MWZ.Sector.sum, `MWZ.Join.measured, `MWZ.Join.rebuild, `MWZ.Sector.shrink] do
    unless src.contains n do throwError "Missing sample ingredient {n}"
  for n in [`MWZ.Tie.printed, `MWZ.Tie.modes, `MWZ.OpenEnd.value, `MWZ.OpenEnd.result,
            `MWZ.Sector.target, `MWZ.Trace.harmonics, `MWZ.Spectrum.released,
            `MWZ.Flux.residue, `MWZ.Moving.a24, `MWZ.Local.printedLocal,
            `MWZ.Inner.signal, `MWZ.Join.answer, `Clock.Paper.TeX.collapsedFinite] do
    if src.contains n then throwError "Unexpected shared input {n}"
  logInfo "All shared waveform checks passed."

--- Endpoint audit
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Shore.paper]
  for n in [`MWZ.Shore.agreement,
      `MWZ.Shore.same,
      `MWZ.Shore.rebuild,
      `MWZ.Shore.tones,
      `MWZ.Shore.samples,
      `MWZ.Shore.fit,
      `MWZ.Shore.expansion,
      `MWZ.Shore.each,
      `MWZ.Shore.future_right,
      `MWZ.Shore.ordered,
      `MWZ.Shore.last,
      `MWZ.Shore.regular_tag,
      `MWZ.Shore.integrated,
      `MWZ.Shore.dominated,
      `MWZ.Shore.wing_fixed,
      `MWZ.Shore.extra_bound,
      `MWZ.Shore.half_int,
      `MWZ.Shore.bound,
      `MWZ.Shore.shells_bound,
      `MWZ.Shore.wing_norm,
      `MWZ.Shore.sharp,
      `MWZ.Shore.chart,
      `MWZ.Shore.single,
      `MWZ.Shore.part_cell,
      `MWZ.Shore.part_i,
      `MWZ.Shore.diagonal,
      `MWZ.Shore.split_row,
      `MWZ.Shore.distance,
      `MWZ.Shore.distant_int,
      `MWZ.Shore.close,
      `MWZ.Shore.jump,
      `MWZ.Shore.act,
      `MWZ.Shore.mix_eq,
      `MWZ.Shore.change,
      `MWZ.Shore.mixed,
      `MWZ.Shore.fixed_end,
      `MWZ.Shore.edge_moves,
      `MWZ.Shore.wing_moves,
      `MWZ.Shore.seven,
      `MWZ.Shore.cells,
      `MWZ.Shore.major,
      `MWZ.Shore.finite,
      `MWZ.Shore.readout,
      `MWZ.Shore.clean,
      `MWZ.Shore.successive,
      `MWZ.Tie.exact_all,
      `MWZ.Tie.shifted_right,
      `MWZ.Tie.pull,
      `MWZ.Tie.joint,
      `MWZ.Tie.packet_future,
      `MWZ.Tie.surface,
      `MWZ.Tie.paper,
      `MWZ.Tie.total_limit,
      `MWZ.Wedge.iterated,
      `MWZ.Wedge.extract,
      `MWZ.Wedge.compare_read,
      `MWZ.Strip.future_part,
      `MWZ.Inner.future_part,
      `MWZ.Inner.measurement,
      `MWZ.Tilt.value_at,
      `MWZ.OpenEnd.read,
      `MWZ.Sector.six_samples] do
    unless deps.contains n do throwError "Missing late endpoint proof {n}"
    logInfo m!"Late endpoint proof reaches {n}"
  let src ← mwzDependencies env [`MWZ.Shore.total]
  for n in [`MWZ.Shore.lateRead, `MWZ.Shore.inspect, `MWZ.Shore.side, `MWZ.Strip.adjust,
            `MWZ.Join.measured, `MWZ.Tie.input, `MWZ.Tie.pairRead, `MWZ.Tie.farRead,
            `MWZ.Sector.six, `MWZ.Sector.sum, `MWZ.Sector.shrink] do
    unless src.contains n do throwError "Missing endpoint sample operation {n}"
  for n in [`MWZ.Tie.printed, `MWZ.Tie.total, `MWZ.Tie.localRead, `MWZ.Tie.atEnd, `MWZ.Tie.modes,
            `MWZ.Shore.cubic, `MWZ.Shore.cut, `MWZ.Strip.allSigns, `MWZ.Tilt.leading,
            `MWZ.OpenEnd.value, `MWZ.OpenEnd.result, `MWZ.Sector.target, `MWZ.Trace.harmonics,
            `MWZ.Spectrum.released, `MWZ.Flux.residue, `MWZ.Moving.a24, `MWZ.Local.printedLocal,
            `MWZ.Inner.signal, `MWZ.Join.answer, `Clock.Paper.TeX.collapsedFinite] do
    if src.contains n then throwError "Unexpected endpoint input {n}"
  logInfo "All late endpoint checks passed."


set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Pure.paper]
  for n in [`MWZ.Pure.compare_total,
      `MWZ.Pure.near_read,
      `MWZ.Pure.far_read,
      `MWZ.Pure.recovers,
      `MWZ.Pure.soft,
      `MWZ.Pure.reference,
      `MWZ.Pure.cost_zero,
      `MWZ.Pure.at_ray,
      `MWZ.Pure.initial,
      `MWZ.Pure.first_three,
      `MWZ.Pure.limit,
      `MWZ.Pure.all_terms,
      `MWZ.Pure.term,
      `MWZ.Pure.two,
      `MWZ.Pure.three,
      `MWZ.Pure.four,
      `MWZ.Pure.lift,
      `MWZ.Pure.six_eq,
      `MWZ.Pure.triple_eq,
      `MWZ.Pure.physical,
      `MWZ.Pure.real,
      `MWZ.Pure.slide,
      `MWZ.Pure.six_stable,
      `MWZ.Pure.triple_stable,
      `MWZ.Pure.uniform,
      `MWZ.Pure.channel,
      `MWZ.Pure.all_signs,
      `MWZ.Pure.lips2,
      `MWZ.Pure.lips3,
      `MWZ.Pure.lips4,
      `MWZ.Pure.pairNear,
      `MWZ.Pure.midNear,
      `MWZ.Pure.endNear,
      `MWZ.Pure.damped,
      `MWZ.Pure.bondCap,
      `MWZ.Pure.compare,
      `MWZ.Pure.switches,
      `MWZ.Pure.jump_exp,
      `MWZ.Pure.line_bound,
      `MWZ.Pure.oneEnd,
      `MWZ.Pure.external,
      `MWZ.Pure.jac,
      `MWZ.Pure.chargeGrade,
      `MWZ.Ray.uniform,
      `MWZ.Ray.growth,
      `MWZ.Ray.real_both,
      `MWZ.Ray.velocity_bound,
      `MWZ.Ray.agree,
      `MWZ.Ray.reflect,
      `MWZ.LogPlane.deform_channel,
      `MWZ.Sector.same,
      `MWZ.Tie.joint,
      `MWZ.Tie.paper] do
    unless deps.contains n do throwError "Missing ray proof {n}"
    logInfo m!"Ray proof reaches {n}"
  let zero ← mwzDependencies env [`MWZ.Pure.no_switch]
  for n in [`MWZ.Pure.boundary,`MWZ.Pure.soft,`MWZ.Pure.six_stable,`MWZ.Pure.initial] do
    unless zero.contains n do throwError "Missing zero-switch proof {n}"
  let src ← mwzDependencies env [`MWZ.Pure.total]
  for n in [`MWZ.Pure.reading, `MWZ.Pure.input, `MWZ.Pure.result, `MWZ.Pure.raw, `MWZ.Pure.read,
            `MWZ.Pure.data, `MWZ.LogPlane.channel, `MWZ.LogPlane.graph, `MWZ.Sector.ray, `MWZ.LogPlane.bond,
            `MWZ.LogPlane.threeBody,`MWZ.LogPlane.fourBody,`MWZ.Join.measured,`MWZ.Sector.shrink] do
    unless src.contains n do throwError "Missing ray input {n}"
  for n in [`MWZ.Tie.printed, `MWZ.Tie.total, `MWZ.Tie.input, `MWZ.Tie.pairRead, `MWZ.Tie.sampleAt,
            `MWZ.Shore.total,`MWZ.Sector.sum,`MWZ.Sector.six,`MWZ.OpenEnd.value, `MWZ.OpenEnd.result,
            `MWZ.Sector.target,`MWZ.Trace.harmonics,`MWZ.Spectrum.released,`MWZ.Flux.residue,
            `MWZ.Moving.a24,`MWZ.Local.printedLocal,`MWZ.Inner.signal,`MWZ.Join.answer,
            `Clock.Paper.TeX.collapsedFinite] do
    if src.contains n then throwError "Unexpected ray input {n}"
  logInfo "All ray checks passed."

set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let deps ← mwzDependencies env [`MWZ.Moment.paper]
  for n in [`MWZ.Moment.limit, `MWZ.Moment.local_limit, `MWZ.Moment.admissible,
      `MWZ.Moment.remainder, `MWZ.Moment.tag, `MWZ.Moment.row,
      `MWZ.Moment.cell, `MWZ.Moment.outer, `MWZ.Moment.slow,
      `MWZ.Moment.pays, `MWZ.Moment.damped, `MWZ.Moment.mixed,
      `MWZ.Moment.corner_rate, `MWZ.Moment.cover_int, `MWZ.Moment.cover_box,
      `MWZ.Moment.direct, `MWZ.Moment.contact, `MWZ.Moment.grad, `MWZ.Moment.remStrip,
      `MWZ.Moment.observed, `MWZ.Moment.reconstruct, `MWZ.Moment.extract,
      `MWZ.Moment.onPath, `MWZ.Moment.evaluation, `MWZ.Moment.factor,
      `MWZ.Moment.recover, `MWZ.Moment.extrapolate, `MWZ.Moment.downshift,
      `MWZ.Moment.power_mesh, `MWZ.Moment.annihilate, `MWZ.Moment.bound_reading,
      `MWZ.Moment.uniform, `MWZ.Moment.scaled_vol, `MWZ.Moment.channel,
      `MWZ.Moment.graph, `MWZ.Moment.graph2, `MWZ.Moment.graph3, `MWZ.Moment.graph4,
      `MWZ.Moment.bound_integral, `MWZ.Moment.Seed.bound,
      `MWZ.Tie.exact_all, `MWZ.Tie.joint, `MWZ.Tie.current_limit, `MWZ.Tie.packet_future,
      `MWZ.Tie.pull, `MWZ.Tie.residue_eq, `MWZ.Shore.shells_bound, `MWZ.Branch.double,
      `MWZ.Pure.Far.late, `MWZ.Pure.Far.fixed, `MWZ.Pure.Far.release, `MWZ.Pure.recovers,
      `MWZ.Pure.soft, `MWZ.Pure.limit, `MWZ.Pure.two, `MWZ.Pure.three, `MWZ.Pure.four,
      `MWZ.Tie.paper, `MWZ.Tie.total_limit] do
    unless deps.contains n do throwError "Missing moment proof {n}"
    logInfo m!"Moment proof reaches {n}"
  let src ← mwzDependencies env [`MWZ.Moment.total]
  for n in [`MWZ.Moment.sample, `MWZ.Moment.entry, `MWZ.Moment.reading,
            `MWZ.Pure.result, `MWZ.Pure.raw, `MWZ.Pure.read,
            `MWZ.Pure.data, `MWZ.LogPlane.channel, `MWZ.LogPlane.graph, `MWZ.Sector.ray, `MWZ.LogPlane.bond,
            `MWZ.LogPlane.threeBody,`MWZ.LogPlane.fourBody,`MWZ.Join.measured,`MWZ.Sector.shrink] do
    unless src.contains n do throwError "Missing moment input {n}"
  for n in [`MWZ.Moment.path, `MWZ.Moment.smallOrder, `MWZ.Moment.waves, `MWZ.Moment.gone,
            `MWZ.Pure.total, `MWZ.Pure.reading, `MWZ.Tie.printed, `MWZ.Tie.total, `MWZ.Tie.input,
            `MWZ.Tie.error, `MWZ.Tie.pieces, `MWZ.Tie.sampleAt, `MWZ.Shore.total,
            `MWZ.Tilt.leading, `MWZ.OpenEnd.value, `MWZ.OpenEnd.result,
            `MWZ.Sector.target,`MWZ.Trace.harmonics,`MWZ.Spectrum.released,`MWZ.Flux.residue,
            `MWZ.Moving.a24,`MWZ.Local.printedLocal,`MWZ.Inner.signal,`MWZ.Join.answer,
            `Clock.Paper.TeX.collapsedFinite] do
    if src.contains n then throwError "Unexpected moment input {n}"
  logInfo "All moment checks passed."

set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let dep ← mwzDependencies env [`MWZ.Rim.fixed_tones]
  for a in [`MWZ.Rim.close, `MWZ.Rim.high, `MWZ.Rim.recover, `MWZ.Rim.past, `MWZ.Rim.finite, `MWZ.Rim.part, `MWZ.Rim.second, `MWZ.Rim.slab_est, `MWZ.Rim.basic, `MWZ.Rim.boundary, `MWZ.Rim.uniform, `MWZ.Rim.graphs, `MWZ.Rim.kernelA, `MWZ.Rim.kernelB, `MWZ.Rim.kernelC, `MWZ.Rim.weighted, `MWZ.Rim.outer, `MWZ.Rim.grid, `MWZ.Rim.scale_mass, `MWZ.Rim.scene, `MWZ.Moment.channel, `MWZ.Moment.graph2, `MWZ.Moment.graph3, `MWZ.Moment.graph4, `MWZ.Moment.seed_node, `MWZ.Moment.Scene.selected, `MWZ.Moment.sub_int, `MWZ.Sector.real_limit, `MWZ.Pure.real, `MWZ.Rim.chain, `MWZ.Rim.all_cuts, `MWZ.Rim.samples_to_signal, `MWZ.Pure.soft, `MWZ.Pure.no_switch, `MWZ.Pure.recovers, `MWZ.Pure.at_ray, `MWZ.Rim.six, `MWZ.Rim.three, `MWZ.Rim.finish_second, `MWZ.Rim.fixed, `MWZ.Rim.control, `MWZ.Shore.tones, `MWZ.Inner.measurement] do
    unless dep.contains a do throwError "Missing fixed_tones proof {a}"
    logInfo m!"Rim fixed_tones proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Rim.recover_tone]
  for a in [`MWZ.Rim.close, `MWZ.Rim.high, `MWZ.Rim.recover, `MWZ.Rim.past, `MWZ.Rim.finite, `MWZ.Rim.part, `MWZ.Rim.second, `MWZ.Rim.slab_est, `MWZ.Rim.basic, `MWZ.Rim.boundary, `MWZ.Rim.uniform, `MWZ.Rim.graphs, `MWZ.Rim.kernelA, `MWZ.Rim.kernelB, `MWZ.Rim.kernelC, `MWZ.Rim.weighted, `MWZ.Rim.outer, `MWZ.Rim.grid, `MWZ.Rim.scale_mass, `MWZ.Rim.scene, `MWZ.Moment.channel, `MWZ.Moment.graph2, `MWZ.Moment.graph3, `MWZ.Moment.graph4, `MWZ.Moment.seed_node, `MWZ.Moment.Scene.selected, `MWZ.Moment.sub_int, `MWZ.Sector.real_limit, `MWZ.Pure.real, `MWZ.Rim.chain, `MWZ.Rim.all_cuts, `MWZ.Rim.samples_to_signal, `MWZ.Pure.soft, `MWZ.Pure.no_switch, `MWZ.Pure.recovers, `MWZ.Pure.at_ray, `MWZ.Rim.six, `MWZ.Rim.three, `MWZ.Rim.small_step, `MWZ.Rim.filter_diff, `MWZ.Rim.extrapolate, `MWZ.Rim.Normal.test, `MWZ.Rim.raise_order, `MWZ.Rim.tail, `MWZ.Rim.remainder] do
    unless dep.contains a do throwError "Missing recover_tone proof {a}"
    logInfo m!"Rim recover_tone proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Rim.reverse]
  for a in [`MWZ.Rim.fixed_tones, `MWZ.Rim.recover_tone, `MWZ.Rim.along.compare, `MWZ.Rim.along.test_limit, `MWZ.Rim.clean, `MWZ.Wedge.iterated] do
    unless dep.contains a do throwError "Missing reverse proof {a}"
    logInfo m!"Rim reverse proof reaches {a}"
  let src ← mwzDependencies env [`MWZ.Rim.direct]
  for a in [`MWZ.Rim.signal, `MWZ.Pure.result, `MWZ.Pure.raw, `MWZ.Pure.read, `MWZ.Pure.data,
      `MWZ.LogPlane.channel, `MWZ.LogPlane.graph, `MWZ.Sector.ray, `MWZ.LogPlane.bond,
      `MWZ.LogPlane.threeBody, `MWZ.LogPlane.fourBody, `MWZ.Sector.shrink] do
    unless src.contains a do throwError "Missing source {a}"
  for a in [`MWZ.Rim.along, `MWZ.Moment.path, `MWZ.Rim.loss, `MWZ.Shore.inspect,
            `MWZ.Pure.total, `MWZ.Pure.reading, `MWZ.Tie.printed, `MWZ.Tie.total, `MWZ.Tie.input,
            `MWZ.Tie.error, `MWZ.Tie.pieces, `MWZ.Tie.sampleAt, `MWZ.Shore.total, `MWZ.Shore.side,
            `MWZ.Tilt.leading, `MWZ.OpenEnd.value, `MWZ.OpenEnd.result, `MWZ.Sector.target,
            `MWZ.Trace.harmonics, `MWZ.Spectrum.released, `MWZ.Flux.residue, `MWZ.Moving.a24,
            `MWZ.Local.printedLocal, `MWZ.Inner.signal, `MWZ.Join.answer, `Clock.Paper.TeX.collapsedFinite] do
    if src.contains a then throwError "Unexpected input {a}"
  logInfo "All rim checks passed."

set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let dep ← mwzDependencies env [`MWZ.Cross.tones]
  for a in [`MWZ.Cross.along, `MWZ.Cross.actual, `MWZ.Cross.expansion, `MWZ.Cross.each, `MWZ.Cross.second, `MWZ.Cross.mix_end, `MWZ.Cross.direct_end, `MWZ.Cross.compensate, `MWZ.Cross.block_limit, `MWZ.Cross.end_difference, `MWZ.Cross.signs, `MWZ.Cross.ordered, `MWZ.Cross.last, `MWZ.Cross.single, `MWZ.Cross.regular_tag, `MWZ.Cross.seven, `MWZ.Cross.major, `MWZ.Cross.small, `MWZ.Cross.far, `MWZ.Cross.future_part, `MWZ.Cross.integrated, `MWZ.OpenEnd.sample_diff, `MWZ.OpenEnd.edge_zero, `MWZ.Rate.amount_limit, `MWZ.Rate.bound, `MWZ.Tie.exact_all, `MWZ.Tie.packet_future, `MWZ.Tie.joint, `MWZ.Pure.recovers, `MWZ.Past.all_right, `MWZ.Rim.reverse, `MWZ.Rim.fixed_tones, `MWZ.Rim.recover_tone, `MWZ.Rim.control, `MWZ.Rim.remainder, `MWZ.Rim.basic, `MWZ.Rim.graphs, `MWZ.Rim.finite, `MWZ.Rim.past, `MWZ.Rim.six, `MWZ.Moment.graph2, `MWZ.Moment.graph3, `MWZ.Moment.graph4, `MWZ.Pure.no_switch, `MWZ.Pure.soft, `MWZ.Wedge.iterated] do
    unless dep.contains a do throwError "Missing tones proof {a}"
    logInfo m!"Cross tones proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Cross.agreement]
  for a in [`MWZ.Cross.tones, `MWZ.Cross.rebuild, `MWZ.Cross.local_agreement, `MWZ.Moment.local_limit, `MWZ.Pure.Far.late] do
    unless dep.contains a do throwError "Missing agreement proof {a}"
    logInfo m!"Cross agreement proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Cross.paper]
  for a in [`MWZ.Cross.agreement, `MWZ.Cross.tones, `MWZ.Moment.limit, `MWZ.Tie.paper] do
    unless dep.contains a do throwError "Missing paper proof {a}"
    logInfo m!"Cross paper proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Cross.sectors]
  for a in [`MWZ.Cross.tones, `MWZ.Cross.rebuild, `MWZ.Pure.Far.late, `MWZ.Join.compare, `MWZ.Spectrum.exact_scale] do
    unless dep.contains a do throwError "Missing sectors proof {a}"
    logInfo m!"Cross sectors proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Cross.interior]
  for a in [`MWZ.Cross.tones, `MWZ.Cross.same, `MWZ.Trace.nonzero, `MWZ.Spectrum.restore] do
    unless dep.contains a do throwError "Missing interior proof {a}"
    logInfo m!"Cross interior proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Cross.large]
  for a in [`MWZ.Cross.tones, `MWZ.Cross.shore, `MWZ.Shore.large, `MWZ.Spectrum.comparison] do
    unless dep.contains a do throwError "Missing large proof {a}"
    logInfo m!"Cross large proof reaches {a}"
  let src ← mwzDependencies env [`MWZ.Cross.waveform]
  for a in [`MWZ.Cross.lateRead, `MWZ.Rim.direct, `MWZ.Shore.inspect, `MWZ.Join.measured, `MWZ.Strip.adjust, `MWZ.Rim.signal, `MWZ.Pure.result, `MWZ.Pure.raw, `MWZ.Pure.read, `MWZ.Pure.data,
      `MWZ.LogPlane.channel, `MWZ.LogPlane.graph, `MWZ.Sector.ray, `MWZ.LogPlane.bond,
      `MWZ.LogPlane.threeBody, `MWZ.LogPlane.fourBody, `MWZ.Sector.shrink] do
    unless src.contains a do throwError "Missing source {a}"
  for a in [`MWZ.Cross.along, `MWZ.Cross.amplitudes, `MWZ.Cross.paper, `MWZ.Moment.total, `MWZ.Rim.along, `MWZ.Moment.path, `MWZ.Rim.loss,
            `MWZ.Pure.total, `MWZ.Pure.reading, `MWZ.Tie.printed, `MWZ.Tie.total, `MWZ.Tie.input,
            `MWZ.Tie.error, `MWZ.Tie.pieces, `MWZ.Tie.sampleAt, `MWZ.Shore.total, `MWZ.Shore.side,
            `MWZ.Tilt.leading, `MWZ.OpenEnd.value, `MWZ.OpenEnd.result, `MWZ.Sector.target,
            `MWZ.Trace.harmonics, `MWZ.Spectrum.released, `MWZ.Flux.residue, `MWZ.Moving.a24,
            `MWZ.Local.printedLocal, `MWZ.Inner.signal, `MWZ.Join.answer, `Clock.Paper.TeX.collapsedFinite] do
    if src.contains a then throwError "Unexpected input {a}"
  logInfo "All joint checks passed."

set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let dep ← mwzDependencies env [`MWZ.Arm.filtered]
  for a in [`MWZ.Arm.both, `MWZ.Arm.earlier, `MWZ.Arm.later, `MWZ.Arm.full_arm, `MWZ.Arm.wronskian, `MWZ.Arm.read, `MWZ.Arm.diagonal, `MWZ.Arm.companion, `MWZ.Flux.jump, `MWZ.Cross.tones, `MWZ.Cross.along, `MWZ.Cross.actual, `MWZ.Cross.ordered, `MWZ.Cross.seven, `MWZ.Cross.second, `MWZ.Cross.mix_end, `MWZ.Rim.finite, `MWZ.Pure.soft, `MWZ.Tie.joint, `MWZ.Tie.exact_all] do
    unless dep.contains a do throwError "Missing Arm.filtered proof {a}"
    logInfo m!"Arm filtered proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Arm.observed]
  for a in [`MWZ.Arm.measured, `MWZ.Arm.other, `MWZ.Arm.decomposition, `MWZ.Arm.shift, `MWZ.Arm.paired, `MWZ.Arm.log_wave, `MWZ.Spectrum.to_three, `MWZ.Cross.sectors, `MWZ.Cross.tones, `MWZ.Cross.rebuild, `MWZ.Join.compare, `MWZ.Pure.Far.late] do
    unless dep.contains a do throwError "Missing Arm.observed proof {a}"
    logInfo m!"Arm observed proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Arm.real_integrals]
  for a in [`MWZ.Join.weighted, `MWZ.Arm.earlier, `MWZ.Arm.wronskian, `MWZ.Flux.jump, `MWZ.Flux.past, `MWZ.Flux.eval, `MWZ.Flux.last_value, `MWZ.Flux.finite_value] do
    unless dep.contains a do throwError "Missing Arm.real_integrals proof {a}"
    logInfo m!"Arm real_integrals proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Arm.separate]
  for a in [`MWZ.Arm.middle_small, `MWZ.Arm.low_limit, `MWZ.Arm.high_rate, `MWZ.Arm.rate_positive, `MWZ.Arm.plus_vertex, `MWZ.Arm.printed_high, `MWZ.Arm.scaled_extra, `MWZ.Arm.extinguish, `MWZ.Arm.fast, `MWZ.Spectrum.residue_rate, `MWZ.Spectrum.diff_decay] do
    unless dep.contains a do throwError "Missing Arm.separate proof {a}"
    logInfo m!"Arm separate proof reaches {a}"
  let dep ← mwzDependencies env [`MWZ.Arm.endpoints]
  for a in [`MWZ.Arm.finite, `MWZ.Arm.high, `MWZ.Arm.low, `MWZ.Arm.middle] do
    unless dep.contains a do throwError "Missing Arm.endpoints proof {a}"
    logInfo m!"Arm endpoints proof reaches {a}"
  let src ← mwzDependencies env [`MWZ.Cross.waveform]
  for a in [`MWZ.Pure.raw, `MWZ.Pure.data, `MWZ.LogPlane.channel, `MWZ.LogPlane.graph, `MWZ.Shore.inspect, `MWZ.Rim.direct] do
    unless src.contains a do throwError "Missing source {a}"
  for a in [`MWZ.Arm.localWave, `MWZ.Arm.nonlocalWave, `MWZ.Arm.insertion, `MWZ.Arm.low, `MWZ.Arm.high, `MWZ.Arm.homogeneous,
      `MWZ.Spectrum.extra, `MWZ.Trace.harmonics, `MWZ.Moving.a24, `MWZ.Tie.printed, `MWZ.Local.printedLocal, `MWZ.Join.answer,
      `Clock.AppendixA.plus, `Clock.AppendixA.minus, `Clock.AppendixA.mixed, `Clock.BD.g, `Clock.Paper.AppendixC.coef] do
    if src.contains a then throwError "Unexpected input {a}"
  logInfo "All arm checks passed."



set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let d ← mwzDependencies env [`MWZ.Fields.measured]
  for a in [`MWZ.Fields.unit_c, `MWZ.Fields.account, `MWZ.Fields.endpoints, `MWZ.Fields.seven, `MWZ.Fields.same_line, `MWZ.Fields.integral, `MWZ.Fields.derivative, `MWZ.Fields.identity, `MWZ.Fields.both, `MWZ.Fields.lower, `MWZ.Fields.no_start, `MWZ.Fields.early_leg, `MWZ.Fields.subtract, `MWZ.Fields.pulse_C, `MWZ.Fields.read_packet, `MWZ.Fields.packet_zero, `MWZ.Fields.upper, `MWZ.Fields.counter, `MWZ.Fields.surface_eq, `MWZ.Fields.residue_end, `MWZ.Fields.weighted, `MWZ.Fields.extra_eq, `MWZ.Join.actual, `MWZ.Flux.eval, `MWZ.Window.Split.ordered_line, `MWZ.Window.Split.direct_three, `MWZ.Join.past_branch, `MWZ.Flux.finite_value, `MWZ.Flux.jump] do
    unless d.contains a do throwError "Missing Fields.measured proof {a}"
    logInfo m!"Field measured proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Fields.matched]
  for a in [`MWZ.Fields.local_coeff, `MWZ.Fields.two_choices, `MWZ.Fields.weighted, `MWZ.Arm.both] do
    unless d.contains a do throwError "Missing Fields.matched proof {a}"
    logInfo m!"Field matched proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Fields.insert_later]
  for a in [`MWZ.Fields.through_mix, `MWZ.Fields.inserted_eq, `MWZ.Dyson.insertion, `MWZ.Dyson.contour_solve, `MWZ.Action.cubic, `MWZ.Action.quartic] do
    unless d.contains a do throwError "Missing Fields.insert_later proof {a}"
    logInfo m!"Field insert_later proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Fields.fixed_mixing]
  for a in [`MWZ.Fields.isolated, `MWZ.Fields.read_packet, `MWZ.Moving.end_edge] do
    unless d.contains a do throwError "Missing Fields.fixed_mixing proof {a}"
    logInfo m!"Field fixed_mixing proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Fields.equation]
  for a in [`MWZ.Fields.shifted_eq, `MWZ.Fields.alpha_eq] do
    unless d.contains a do throwError "Missing Fields.equation proof {a}"
    logInfo m!"Field equation proof reaches {a}"
  let raw ← mwzDependencies env [`MWZ.Fields.exchange, `MWZ.Fields.changed, `MWZ.Fields.inserted, `MWZ.Fields.propagated]
  for a in [`MWZ.Arm.homogeneous, `MWZ.Flux.final, `MWZ.Flux.value, `MWZ.Common.arm, `MWZ.Cross.amplitudes, `MWZ.Moving.out, `MWZ.Moving.a24, `MWZ.Tie.printed, `Clock.BD.g, `MWZ.Fields.shiftAt, `MWZ.Fields.extra] do
    if raw.contains a then throwError "Unexpected field input {a}"
  logInfo "All field checks passed."



set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let d ← mwzDependencies env [`MWZ.Pulse.measured]
  for a in [`MWZ.Pulse.branch, `MWZ.Pulse.initial_limit, `MWZ.Pulse.on_front, `MWZ.Pulse.read_subtracted, `MWZ.Pulse.expansion, `MWZ.Pulse.single, `MWZ.Pulse.bracket, `MWZ.Pulse.merge, `MWZ.Pulse.slow, `MWZ.Pulse.small, `MWZ.Pulse.decay, `MWZ.Pulse.products, `MWZ.Pulse.reflected, `Clock.Bulk.SK.Initial.reverse_decay, `MWZ.Pulse.tail_read, `MWZ.Pulse.fast, `MWZ.Pulse.average_tone, `MWZ.Pulse.damped, `MWZ.Pulse.safe_pair, `MWZ.Fields.account, `MWZ.Fields.endpoints, `MWZ.Fields.seven, `MWZ.Fields.integral, `MWZ.Fields.lower, `MWZ.Fields.upper, `MWZ.Fields.weighted, `MWZ.Join.actual, `MWZ.Window.Split.ordered_line, `MWZ.Flux.jump, `MWZ.Pulse.weight] do
    unless d.contains a do throwError "Missing Pulse.measured proof {a}"
    logInfo m!"Pulse measured proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Pulse.sharp_local]
  for a in [`MWZ.Pulse.measured, `MWZ.Pulse.uncorrected, `MWZ.Pulse.no_first, `MWZ.Pulse.impossible, `MWZ.Pulse.to_zero, `MWZ.Pulse.growth, `MWZ.Pulse.average_tone, `MWZ.Pulse.nonzero, `MWZ.Pulse.explicit_residue, `Clock.InIn.time_limit] do
    unless d.contains a do throwError "Missing Pulse.sharp_local proof {a}"
    logInfo m!"Pulse sharp_local proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Pulse.sharp_branch]
  for a in [`MWZ.Pulse.branch, `MWZ.Pulse.uncorrected, `MWZ.Pulse.nonzero] do
    unless d.contains a do throwError "Missing Pulse.sharp_branch proof {a}"
    logInfo m!"Pulse sharp_branch proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Pulse.equal_weights]
  for a in [`MWZ.Pulse.branch, `MWZ.Pulse.initial_limit, `MWZ.Fields.unweighted] do
    unless d.contains a do throwError "Missing Pulse.equal_weights proof {a}"
    logInfo m!"Pulse equal_weights proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Pulse.unique]
  for a in [`MWZ.Pulse.measured, `MWZ.Pulse.no_first, `MWZ.Pulse.impossible] do
    unless d.contains a do throwError "Missing Pulse.unique proof {a}"
    logInfo m!"Pulse unique proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Pulse.switched_local]
  for a in [`MWZ.Pulse.regulated, `MWZ.Pulse.off_initial, `MWZ.Pulse.off_front, `MWZ.Pulse.off, `MWZ.Pulse.safe_pair, `MWZ.Moving.edge_bounded, `MWZ.Fields.account, `MWZ.Fields.weighted, `MWZ.Fields.pulse_bound] do
    unless d.contains a do throwError "Missing Pulse.switched_local proof {a}"
    logInfo m!"Pulse switched_local proof reaches {a}"
  let raw ← mwzDependencies env [`MWZ.Pulse.raw, `MWZ.Fields.initial, `MWZ.Pulse.switched]
  for a in [`MWZ.Arm.homogeneous, `MWZ.Flux.final, `MWZ.Flux.value, `MWZ.Common.arm, `MWZ.Cross.amplitudes, `MWZ.Moving.out, `MWZ.Moving.a24, `MWZ.Tie.printed, `Clock.BD.g, `MWZ.Fields.shiftAt, `MWZ.Fields.extra, `MWZ.Pulse.surfacePower, `MWZ.Pulse.pole, `MWZ.Pulse.residue, `MWZ.Pulse.normPair, `MWZ.Pulse.moment] do
    if raw.contains a then throwError "Unexpected early input {a}"
  logInfo "All pulse checks passed."



set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let d ← mwzDependencies env [`MWZ.Switching.independent]
  for a in [`MWZ.Switching.bd_limit, `MWZ.Switching.remaining, `MWZ.Switching.remove, `MWZ.Switching.estimate, `MWZ.Switching.balance, `MWZ.Switching.boundary_der, `MWZ.Switching.modified, `MWZ.Switching.core_der, `MWZ.Switching.driven, `MWZ.Switching.on_source, `MWZ.Switching.eq_add, `MWZ.Switching.answer_eq, `MWZ.Switching.action, `MWZ.Switching.pos_ode, `MWZ.Switching.neg_ode, `MWZ.Switching.jump, `MWZ.LogPlane.eqn, `Clock.Bulk.Vacuum.wronskian, `MWZ.Fields.identity, `MWZ.Fields.mass, `MWZ.Switching.terminal_limit, `MWZ.Switching.read_one, `MWZ.Switching.body_uniform, `MWZ.Switching.at_end, `MWZ.Switching.terminal, `MWZ.Switching.chain_slope, `MWZ.Switching.no_initial, `MWZ.Switching.early_estimate, `MWZ.Switching.past_wave, `MWZ.Switching.past_child, `MWZ.Switching.initial_integral, `MWZ.Switching.early, `MWZ.Switching.start_mode, `MWZ.Switching.circle, `MWZ.Switching.cauchy, `MWZ.Switching.bad_bound, `MWZ.Switching.wave_bound, `MWZ.Switching.child_bound, `MWZ.Switching.by_parts, `MWZ.Switching.cover_der, `MWZ.Switching.identity, `MWZ.Switching.light_der, `MWZ.Switching.uniform, `MWZ.Switching.uniform_source, `MWZ.Switching.drive_grade, `MWZ.Pure.exp_gap, `MWZ.LogPlane.leaf_eval, `MWZ.Pure.line_bound, `MWZ.Ray.uniform, `MWZ.Ray.out_bound, `MWZ.Pure.lamp, `MWZ.Pure.last] do
    unless d.contains a do throwError "Missing Switching.independent proof {a}"
    logInfo m!"Switching independent proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Switching.real_check]
  for a in [`MWZ.Switching.balance, `MWZ.Switching.change_real, `MWZ.Switching.derivative_real, `MWZ.Switching.surface_real, `MWZ.Switching.velocity_real, `MWZ.Switching.wave_real, `MWZ.Switching.child_real, `MWZ.Switching.power_real, `MWZ.Switching.factor_real, `MWZ.Switching.K_real, `MWZ.Window.Split.contracted, `MWZ.LogPlane.real_bond, `MWZ.LogPlane.mix_real, `MWZ.LogPlane.light_edge, `MWZ.Fields.original, `MWZ.Fields.rotated, `MWZ.Fields.surface] do
    unless d.contains a do throwError "Missing Switching.real_check proof {a}"
    logInfo m!"Switching real_check proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Switching.vanish]
  for a in [`MWZ.Switching.uniform, `MWZ.Switching.body_grade, `MWZ.Switching.end_grade, `MWZ.Switching.jac_grade, `MWZ.Switching.by_parts, `MWZ.Switching.child_bound] do
    unless d.contains a do throwError "Missing Switching.vanish proof {a}"
    logInfo m!"Switching vanish proof reaches {a}"
  let d ← mwzDependencies env [`MWZ.Switching.bd_limit]
  for a in [`MWZ.Sector.ray, `MWZ.LogPlane.mix, `MWZ.LogPlane.lamp, `MWZ.LogPlane.answer, `MWZ.Fields.diff, `MWZ.Fields.drive, `MWZ.Fields.rot, `MWZ.Fields.orig] do
    unless d.contains a do throwError "Missing Switching.bd_limit proof {a}"
    logInfo m!"Switching bd_limit proof reaches {a}"
  let raw ← mwzDependencies env [`MWZ.Switching.change, `MWZ.Switching.correction, `MWZ.Switching.wave]
  for a in [`MWZ.Arm.homogeneous, `MWZ.Flux.final, `MWZ.Flux.value, `MWZ.Common.arm, `MWZ.Cross.amplitudes, `MWZ.Moving.out, `MWZ.Moving.a24, `MWZ.Tie.printed, `Clock.BD.g, `MWZ.Fields.shiftAt, `MWZ.Fields.extra, `MWZ.Pulse.pole, `MWZ.Pulse.surfacePower, `MWZ.Switching.full, `MWZ.Switching.finalValue, `MWZ.Switching.combine, `MWZ.Switching.projection] do
    if raw.contains a then throwError "Unexpected upper surface input {a}"
  logInfo "All switching checks passed."



set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  let d ← mwzDependencies env [`MWZ.Return.scan]
  for a in [`MWZ.Return.identity, `MWZ.Return.measured_mode, `MWZ.Return.match_change, `MWZ.Return.unequal, `MWZ.Return.result, `MWZ.Return.past_change, `MWZ.Switching.bd_limit, `MWZ.Return.late_bd, `MWZ.Return.finite, `MWZ.Return.exchange, `MWZ.Return.real_past, `MWZ.Return.arc_vanish, `MWZ.Return.arc_bound, `MWZ.Return.late_row, `MWZ.Return.ratio, `MWZ.Return.source_ratio, `MWZ.Flux.exact_phase, `MWZ.Cross.paper] do
    unless d.contains a do throwError "Return.scan missing {a}"
  let d ← mwzDependencies env [`MWZ.Return.mismatch]
  for a in [`MWZ.Return.match_change, `MWZ.Return.reduced, `MWZ.Return.distinct, `MWZ.Return.radial, `MWZ.Trace.nonzero, `MWZ.Arm.both, `MWZ.Return.ratio] do
    unless d.contains a do throwError "Return.mismatch missing {a}"
  let d ← mwzDependencies env [`MWZ.Return.joint_read]
  for a in [`MWZ.Return.joint_unequal, `MWZ.Return.joint, `MWZ.Return.upper, `MWZ.Return.lower, `MWZ.Return.move, `MWZ.Return.diagonal, `MWZ.Return.positive, `MWZ.Return.negative, `MWZ.Return.negligible, `MWZ.Return.start_wave, `MWZ.Return.total_rate, `MWZ.Return.paired_finite, `MWZ.Return.cap_primitive, `MWZ.Return.ray_moment, `MWZ.Return.reverse_bound, `MWZ.Return.segment, `MWZ.Return.lamp_rate, `MWZ.Return.strong_plane, `MWZ.Return.massive_rate, `MWZ.Return.Rate.vanish, `MWZ.Switching.balance, `MWZ.Switching.circle, `MWZ.Switching.early, `MWZ.Switching.at_end, `MWZ.Return.packet_value, `MWZ.Return.match_change] do
    unless d.contains a do throwError "Return.joint_read missing {a}"
  let d ← mwzDependencies env [`MWZ.Return.joint_equal]
  for a in [`MWZ.Return.joint, `MWZ.Fields.flip] do
    unless d.contains a do throwError "Return.joint_equal missing {a}"
  let d ← mwzDependencies env [`MWZ.Return.orders]
  for a in [`MWZ.Return.result, `MWZ.Fields.upper] do
    unless d.contains a do throwError "Return.orders missing {a}"
  let d ← mwzDependencies env [`MWZ.Return.sample, `MWZ.Return.integral, `MWZ.Return.block]
  for a in [`MWZ.Fields.extra, `MWZ.Fields.shiftAt, `MWZ.Return.adjustment, `MWZ.Trace.mode, `MWZ.Return.result, `MWZ.Return.upper, `MWZ.Arm.homogeneous, `MWZ.Moving.out, `MWZ.Cross.waveform, `MWZ.Tie.printed, `MWZ.Switching.finalValue] do
    if d.contains a then throwError "Return.sample Return.integral Return.block unexpectedly depends on {a}"
  let d ← mwzDependencies env [`MWZ.Return.measured, `MWZ.Return.readout]
  for a in [`MWZ.Fields.shiftAt, `MWZ.Fields.extra, `MWZ.Return.adjustment, `MWZ.Return.ratio, `MWZ.Trace.mode, `MWZ.Cross.waveform, `MWZ.Tie.printed, `MWZ.Cross.amplitudes] do
    if d.contains a then throwError "Return.measured Return.readout unexpectedly depends on {a}"
  logInfo "All return checks passed."

set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  let d ← mwzDependencies env [`MWZ.Quartic.with_exchange]
  for a in [`MWZ.Cross.paper, `MWZ.Cross.agreement, `MWZ.Quartic.compose, `MWZ.Quartic.scaled, `MWZ.Quartic.scale_mode, `MWZ.Quartic.mode, `MWZ.Quartic.adjustment, `MWZ.Return.ratio, `MWZ.Quartic.from_wick, `MWZ.Quartic.endpoint_limit, `MWZ.Quartic.past, `MWZ.Quartic.recovered, `MWZ.Quartic.probe, `MWZ.Quartic.physical_expansion, `MWZ.Quartic.graph_eq, `MWZ.Quartic.packet_limit, `MWZ.Quartic.leg_limit, `MWZ.Attach.reduceD, `MWZ.Window.diagramD, `MWZ.External.produce, `MWZ.Quartic.sum_split, `MWZ.Quartic.integrate_split, `MWZ.Quartic.split, `MWZ.Quartic.past_error, `MWZ.Quartic.under, `MWZ.Quartic.major, `MWZ.Quartic.err_zero, `MWZ.Quartic.err_family, `MWZ.Quartic.E_family, `MWZ.Quartic.D_bound, `MWZ.Quartic.L_error, `MWZ.Quartic.half_plane, `MWZ.Triad.identify, `MWZ.Quartic.pole_limit, `MWZ.Quartic.pole_eq, `MWZ.Quartic.env_eq, `MWZ.Quartic.single, `MWZ.OpenEnd.open_trio, `MWZ.OpenEnd.derive, `MWZ.Past.unweight, `MWZ.Quartic.future_limit, `MWZ.Tie.contact_future, `MWZ.Quartic.closed, `MWZ.Flux.y_eq] do
    unless d.contains a do throwError "Quartic.with_exchange missing {a}"
  let d ← mwzDependencies env [`MWZ.Quartic.both_charges]
  for a in [`MWZ.Quartic.graph_reverse, `MWZ.Quartic.reverse_limit, `MWZ.Quartic.reversed, `MWZ.Attach.reverseD, `MWZ.Quartic.graph_eq, `MWZ.Quartic.sum_error, `MWZ.Quartic.sum_split] do
    unless d.contains a do throwError "Quartic.both_charges missing {a}"
  let d ← mwzDependencies env [`MWZ.Quartic.exists_integral]
  for a in [`MWZ.Quartic.kernel_family, `MWZ.Quartic.Family.integrable, `MWZ.Quartic.packet_limit, `MWZ.Quartic.reverse_limit] do
    unless d.contains a do throwError "Quartic.exists_integral missing {a}"
  let d ← mwzDependencies env [`MWZ.Quartic.not_multiple]
  for a in [`MWZ.Quartic.survives, `MWZ.Quartic.not_real, `MWZ.Quartic.phase_pos, `MWZ.Quartic.relative_phase, `MWZ.Quartic.algebra, `MWZ.Quartic.gap, `MWZ.Quartic.from_wick, `MWZ.Quartic.scaled, `MWZ.Return.ratio] do
    unless d.contains a do throwError "Quartic.not_multiple missing {a}"
  let d ← mwzDependencies env [`MWZ.Quartic.one]
  for a in [`MWZ.Quartic.survives, `MWZ.Quartic.from_wick, `MWZ.Quartic.adjustment, `MWZ.Quartic.at_one] do
    unless d.contains a do throwError "Quartic.one missing {a}"
  let d ← mwzDependencies env [`MWZ.Quartic.result, `MWZ.Quartic.residual, `MWZ.Quartic.graph]
  for a in [`MWZ.Quartic.value, `MWZ.Quartic.surface, `MWZ.Quartic.coeff, `MWZ.Quartic.kernel, `MWZ.Quartic.base, `MWZ.Quartic.err, `MWZ.Quartic.env, `MWZ.Quartic.plain, `MWZ.Triad.physical, `MWZ.External.measured, `MWZ.External.channel, `MWZ.Fields.shiftAt, `MWZ.Return.adjustment, `MWZ.Trace.mode, `MWZ.Moving.out, `MWZ.Tie.printed, `MWZ.Cross.waveform, `MWZ.Cross.amplitudes, `MWZ.Quartic.dressing, `MWZ.Quartic.ratio] do
    if d.contains a then throwError "Quartic.result Quartic.residual Quartic.graph unexpectedly depends on {a}"
  let d ← mwzDependencies env [`MWZ.Quartic.from_wick]
  for a in [`MWZ.Quartic.ratio, `MWZ.Return.adjustment, `MWZ.Trace.mode, `MWZ.Cross.amplitudes, `MWZ.Cross.waveform, `MWZ.Tie.printed] do
    if d.contains a then throwError "Quartic.from_wick unexpectedly depends on {a}"
  logInfo "All quartic checks passed."
