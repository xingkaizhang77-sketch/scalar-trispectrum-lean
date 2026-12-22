module
public import MWZ.PulseBranch
/-! Weight the branches before reading. For the local packet, the
Wronskian jump multiplies, but does not eliminate, the surface power. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Fields
variable (p : Model) {i j : Vec} (hj : 0<mag j) {z : ℝ} (hz : z^2=p.m^2)

def raw (u : Bool) (w : Cutoffs) :=
  Join.packet p u (fun b _ => exchange p hj (Flux.index_sq u p) b w)

def jump (p : Model) (u : Bool) := -1 / (2*(index p.m u:ℂ)) * scaleF p true

lemma weight (u : Bool) :
    Join.packet p u (fun b _ => scaleF p b) = jump p u := by
  have t : scaleF p false = -scaleF p true := by simp [scaleF,Moving.phase,MWZ.sign,neg_div]
  rw [jump,← Flux.jump u (show 0 < p.m from Action.mu_pos p.principal)]
  simp only [Join.packet,Fintype.sum_bool,deltaWeight,FiniteCollapsed.entry,QFT.Wightman.modeSum,
    Fintype.sum_unique,amp,Bool.not_not,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
    ite_false,t]
  ring

theorem measured (eq : mag i = mag j) (opp : i+j=0) (hl : 0<p.l) (u : Bool) :
    Join.First (fun w => raw p hj u w +
      jump p u * surfacePower p (mag j) (index p.m u) (-w.a))
      (Join.packet p u (Common.arm p j false) + shiftAt p (mag j) (index p.m u)) := by
  rw [← Fields.weighted,← weight]
  let W := fun b : Bool => amp 1 p.m b u * amp 1 p.m (!b) (!u)
  have g := ((branch p hj eq opp hl u (!true)).scale (W true)).add
    ((branch p hj eq opp hl u (!false)).scale (W false))
  simp only [raw,Join.packet,Fintype.sum_bool]
  apply g.change
  intro w _
  unfold W
  ring

theorem sharp_local (eq : mag i = mag j) (opp : i+j=0) (hl : 0<p.l)
    (ha : p.α≠0) (hc : p.c≠1) (u : Bool) (x : ℂ) : ¬ Join.First (raw p hj u) x := by
  have g := measured p hj eq opp hl u
  simp only [surfacePower,← mul_assoc] at g
  have n := ofReal_ne_zero.mpr (Moving.ne p (Flux.index_sq u p))
  have a := ofReal_ne_zero.mpr p.scale_pos.ne'
  have h : jump p u ≠ 0 := by simp [jump,n,scaleF,Moving.phase,MWZ.sign,a]
  exact uncorrected (by norm_num [Δ,ix]) (mul_ne_zero h (nonzero p hj hl ha hc)) g x

end MWZ.Pulse
