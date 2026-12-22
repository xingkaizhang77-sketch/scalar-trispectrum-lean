module
public import MWZ.QuarticRatio
/-! Compare per signed frequency. Equal mass labels on the two sets of unit reference momenta do not set the hierarchy variable to one. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}

open MWZ.FiniteCollapsed
variable {g : Action.Grad} {pot f u : Wave} (h : EOM p g pot f u)
    (hl : 0<p.l) {i : ℝ → Vec} {j : Vec} (hi : ∀ k:ℝ, 0<k → mag (i k)=k)
    (hj : mag j=1)

def ref : Mom := Probe.Geometry.quad 1 1 0
lemma lengths : mag (ref 1)=1 ∧ mag (ref 3)=1 := by
  obtain ⟨_,_,_,_,_,_,_,r,s⟩ := Tie.quad one_pos one_pos
  exact ⟨r,s⟩

lemma adjustment (b : Bool) (ha : p.α≠0) :
    Return.adjustment p ref b =
      dressing p (index p.m (!b)) * value p (index p.m (!b)) := by
  rw [Return.adjustment,Return.later,Flux.y_eq,Ray.bulk_coeff p ha (Flux.index_sq (!b) p),
    lengths.1,lengths.2,value,Flux.index_not,neg_neg]
  simp only [dressing,plainCoef,ofReal_neg,ofReal_div,ofReal_pow]
  ring

lemma mode (b : Bool) (ha : p.α≠0) :
    Trace.mode p ref b = ratio p (index p.m (!b)) * value p (index p.m (!b)) := by
  have m := Return.ratio p ref b (lengths.1.trans_gt one_pos) (lengths.2.trans_gt one_pos)
  rw [adjustment b ha] at m
  rw [ratio,show -index p.m (!b) = index p.m b by rw [Flux.index_not,neg_neg]]
  apply mul_left_cancel₀ (delta_ne (index p.m b))
  rw [m]
  field_simp [delta_ne]

include h hl hi hj
theorem gap (b : Bool) (ha : p.α≠0) :
    Trace.mode p ref b = ratio p (index p.m (!b)) * result p (f 0) i j (index p.m (!b)) := by
  rw [from_wick h hl hi hj (Flux.index_sq (!b) p),mode b ha]

theorem mismatch (b : Bool) (ha : p.α≠0) (hc : 0<p.c) (hn : p.c<1) (x : ℝ) :
    Cross.amplitudes p ref false b + x * result p (f 0) i j (index p.m (!b)) ≠
      Join.packet p b (Moving.out p (ref 1) false) * Return.later p ref b := by
  have m := Return.reduced p ref b (lengths.1.trans_gt one_pos) (lengths.2.trans_gt one_pos)
  intro y
  rw [← y,add_sub_cancel_left,gap h hl hi hj b ha,from_wick h hl hi hj (Flux.index_sq (!b) p)] at m
  exact not_real _ _ hl hc hn x (mul_right_cancel₀ (survives p hl ha hc.ne' b) m.symm)

theorem one (b : Bool) (ha : p.α≠0) (hc : p.c=1) :
    Trace.mode p ref b = 0 ∧ result p (f 0) i j (index p.m (!b)) ≠ 0 ∧
      result p (f 0) i j (index p.m (!b)) = Return.adjustment p ref b := by
  rw [mode b ha,at_one _ _ hc,zero_mul,from_wick h hl hi hj (Flux.index_sq (!b) p),adjustment b ha]
  exact ⟨rfl,survives p hl ha (by simp [hc]) b, by simp [dressing,hc,Clock.V]⟩
end MWZ.Quartic
