module
public import MWZ.PulseSwitch
/-! Agreement and uniqueness of the subtraction for the early boundary
of one arm. Holding a finite window fixed gives back the unmodified test. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pulse
open Clock.Bulk.SK.Initial MWZ.Original.Bridge.Past MWZ.Moving
variable {k m s : ℝ} {u du v dv : Wave}
set_option maxHeartbeats 2000000
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Fields
variable (p : Model) {i j : Vec} (hj : 0<mag j) {z : ℝ} (hz : z^2=p.m^2)

def adjusted (a d : ℝ) (u b : Bool) (w : Cutoffs) :=
  exchange p hj (Flux.index_sq u p) b w + scaleF p b *
    ((1 - switchOn a w.a * switchOn d w.a) * Fields.initial p hj (Flux.index_sq u p) b w)

def switched (a d : ℝ) (u : Bool) (w : Cutoffs) :=
  Join.packet p u (fun b _ => adjusted p hj a d u b w)

lemma regulated {a d : ℝ} (h : 0<a+d) (eq : mag i = mag j) (opp : i+j=0)
    (hl : 0<p.l) (u b : Bool) :
    Join.First (adjusted p hj a d u b) (converted p j b (index p.m u)) := by
  have g := (account p hj b eq opp hl u).sub
    ((off_initial p hj (Flux.index_sq u p) h b).scale (scaleF p b))
  rw [mul_zero,sub_zero] at g
  apply g.change
  intro w _
  unfold adjusted
  ring

theorem switched_local {a d : ℝ} (h : 0<a+d) (eq : mag i = mag j) (opp : i+j=0)
    (hl : 0<p.l) (u : Bool) :
    Join.First (fun w => switched p hj a d u w)
      (Join.packet p u (Common.arm p j false) + shiftAt p (mag j) (index p.m u)) := by
  rw [← Fields.weighted]
  simp only [switched,Join.packet,Fintype.sum_bool]
  exact ((regulated p hj h eq opp hl u (!true)).scale _).add
    ((regulated p hj h eq opp hl u (!false)).scale _)

theorem finite_window (r t : ℝ) (u : Bool) (w : Cutoffs) :
    Tendsto (fun e => switched p hj (e*r) (e*t) u w) (𝓝[>] 0) (𝓝 (raw p hj u w)) := by
  let f := fun e => switched p hj (e*r) (e*t) u w
  have c : Continuous f := by
    simp only [f,switched,Join.packet,Fintype.sum_bool,adjusted,switchOn]
    fun_prop
  have n : f 0 = raw p hj u w := by
    simp [f,switched,raw,Join.packet,adjusted,switchOn]
  rw [← n]
  exact (c.tendsto 0).mono_left nhdsWithin_le_nhds

theorem unique (eq : mag i = mag j) (opp : i+j=0) (hl : 0<p.l) (u : Bool)
    (C y : ℂ) (r : Join.First (fun w => raw p hj u w +
      C * tone (Δ (index p.m u + -p.l)-1) 0 (-w.a)) y) :
    C = jump p u * residue p (mag j) ∧
    y = Join.packet p u (Common.arm p j false) + shiftAt p (mag j) (index p.m u) := by
  have g := measured p hj eq opp hl u
  simp only [surfacePower,← mul_assoc] at g
  have e : C = jump p u * residue p (mag j) := by
    by_contra n
    apply no_first (z:=Δ (index p.m u + -p.l)-1) (by norm_num [Δ,ix]) (sub_ne_zero.mpr n)
      (y-(Join.packet p u (Common.arm p j false) + shiftAt p (mag j) (index p.m u)))
    apply (r.sub g).change
    intro w _
    ring
  rw [e] at r
  exact ⟨e,r.earlier.unique g.earlier⟩

end MWZ.Pulse
