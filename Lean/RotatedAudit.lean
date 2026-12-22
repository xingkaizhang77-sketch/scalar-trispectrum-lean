module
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
import all MWZ.BackgroundSolution
import all MWZ.Principles
import all MWZ.Classification
import all MWZ.WindowSection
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
import Lean

/-! Audit the proof terms. The gate below also checks the separate Dyson input. -/
open Lean Elab Command

private def dependencies (env : Environment) (roots : List Name) : CommandElabM NameSet := do
  let mut todo := roots
  let mut seen : NameSet := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    let k := privateToUserName n
    unless (`MWZ).isPrefixOf k || (`Clock).isPrefixOf k || (`QFT).isPrefixOf k do continue
    seen := seen.insert n
    if (`QFT).isPrefixOf k then continue
    let some info := env.checked.get.find? n | throwError "Unknown constant {n}"
    if let some v := info.value? true then todo := v.getUsedConstants.toList ++ todo
    todo := info.type.getUsedConstants.toList ++ todo
  return seen


run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut mods : NameSet := {}
  for (n, info) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless m.toString.startsWith "MWZ.Rot" || m.toString.startsWith "MWZ.Link" do continue
    if info.isUnsafe && !(n.toString.endsWith ".ctorIdx._impl") then
      throwError "Unsafe declaration {n}"
    for ax in ← collectAxioms n do
      unless [`propext,`Quot.sound,`Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
    count := count + 1
    mods := mods.insert m
  unless mods.toList.length == 31 do throwError "Unexpected set of modules {mods.toList}"
  logInfo m!"Axiom audit passed on {count} declarations in {mods.toList.length} extension modules"

run_cmd do
  let env ← getEnv
  let proof ← dependencies env [`MWZ.Link.certificate]
  let lhs ← dependencies env [`MWZ.Link.dyson4]
  let core ← dependencies env [`MWZ.Link.finite_bridge]
  let need := [`MWZ.Window.from_action, `MWZ.Classification.exchanges,
     `MWZ.Action.vertices_of_euler, `MWZ.Window.reconstruct,
     `MWZ.Link.all_labels, `MWZ.Link.section62, `MWZ.Window.assemble, `MWZ.Link.both_channels,
     `MWZ.Link.collapsed_part, `MWZ.Link.single_part, `MWZ.Link.two_ledgers,
     `MWZ.Link.finite_bridge, `MWZ.Link.dyson_limit, `MWZ.Late.numerator_order,
     `MWZ.Late.sum_before_limit, `MWZ.Late.branch_difference, `MWZ.Late.late_time,
     `MWZ.Late.ordinary_integrable]
  for n in need do
    unless proof.contains n do throwError "Certificate missing {n}"
  let steps := [`MWZ.Window.order_to_sk, `MWZ.Window.entry_ok,
    `QFT.InIn.Expansion.order, `QFT.Wick.PairingRule.select, `MWZ.Link.valid4,
    `MWZ.Late.pure_contact, `MWZ.Link.fourth_eq, `MWZ.Link.four_read,
    `MWZ.Link.bothC, `MWZ.Link.latest, `MWZ.Link.distinct_times,
    `MWZ.Link.sk_latest, `MWZ.Link.regroup, `MWZ.Link.solve_join,
    `MWZ.Link.read1, `MWZ.Link.read2, `MWZ.Link.read3, `MWZ.Link.collect,
    `MWZ.Link.classA, `MWZ.Link.classB, `MWZ.Link.classC, `MWZ.Link.classD, `MWZ.Link.classE,
    `MWZ.Window.diagramA, `MWZ.Window.diagramB, `MWZ.Window.diagramC,
    `MWZ.Window.diagramD, `MWZ.Window.diagramE]
  for n in steps do
    unless core.contains n && proof.contains n do throwError "Finite bridge missing {n}"
  for n in [`MWZ.Window.orders, `MWZ.Window.dyson, `MWZ.Link.fourth,
      `MWZ.Action.perturbed, `MWZ.Window.sample, `QFT.InIn.Expansion.order] do
    unless lhs.contains n do throwError "Dyson input missing {n}"
  for n in [`MWZ.Window.rhsA, `MWZ.Window.rhsB, `MWZ.Window.rhsC, `MWZ.Window.rhsD,
      `MWZ.Window.rhsE, `MWZ.Window.reading, `MWZ.Late.treeBD, `MWZ.Link.mixedV,
      `MWZ.Late.onBranch, `MWZ.Late.closedNumerator, `MWZ.Late.allTrees] do
    if lhs.contains n then throwError "Target used by the input: {n}"
  logInfo m!"Checked certificate ({need.length} dependencies), finite bridge ({steps.length} dependencies), and independence of the Dyson input"



open MWZ.Late
#print axioms MWZ.Late.pure_contact
#print axioms MWZ.Late.line_sk
#print axioms MWZ.Late.graft_agrees
#print axioms MWZ.Late.branch_difference
#print axioms MWZ.Late.sum_before_limit
#print axioms MWZ.Late.common_future
#print axioms MWZ.Late.without_contact
#print axioms MWZ.Late.background_factor
#print axioms MWZ.Late.late_time
#check MWZ.Late.late_time
#check MWZ.Late.common_future
#check MWZ.Late.without_contact
#print axioms MWZ.Link.tree_counts
#print axioms MWZ.Link.enumerate
#print axioms MWZ.Link.inventory
#print axioms MWZ.Link.inventory_full
#print axioms MWZ.Link.both_channels
#print axioms MWZ.Link.finite_bridge
#print axioms MWZ.Link.dyson_limit
#print axioms MWZ.Link.certificate
#check MWZ.Link.all_labels
#check MWZ.Link.inventory
#check MWZ.Link.inventory_full
#check MWZ.Link.both_channels
#check MWZ.Link.finite_bridge
#check MWZ.Link.dyson_limit
#check MWZ.Link.certificate

