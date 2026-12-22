module
public import MWZ.ReturnReverse
/-! Subexponential bounds along the simultaneous cutoff limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Return
open MWZ.LogPlane MWZ.Window MWZ.Pure MWZ.Sector MWZ.Switching
set_option maxHeartbeats 1500000
variable {θ φ t x y : ℝ} {w : Cutoffs} {j : Vec}


open MWZ.Window.Late
variable {ι : Type} {l : Filter ι} {W : ι → Cutoffs} 
  (hp : Tendsto (fun i => (W i).a) l atBot)
  (ht : Tendsto (fun i => (W i).b) l future)
  (hθ : θ ∈ Ioc (0:ℝ) 1)

def T (w : Cutoffs) := -w.a
def Y (θ : ℝ) (w : Cutoffs) := θ*(1-w.b/w.a)
include hp ht hθ in
theorem angles : ∀ᶠ i in l, 1 ≤ T (W i) ∧ θ/2 ≤ Y θ (W i) ∧ Y θ (W i) ≤ 1 := by
  filter_upwards [hp.eventually (eventually_le_atBot (-2)),
    ht.eventually (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (-1:ℝ)<0 by norm_num)))]
    with i hi hj
  let w := W i
  have z : w.b/w.a ≤ 1/2 := (div_le_iff_of_neg w.ha).mpr (by
    change w.a ≤ -2 at hi
    have g : -1 < w.b := mem_Ioi.mp hj
    linarith)
  exact ⟨by unfold T; linarith, by unfold Y; nlinarith [hθ.1],
    (mul_le_of_le_one_right hθ.1.le
      (sub_le_self _ (div_nonneg_of_nonpos w.hb.le w.ha.le))).trans hθ.2⟩

def Rate (l : Filter ι) (W : ι → Cutoffs) (θ r : ℝ) (F : ι → ℂ) : Prop :=
  ∃ g : ℝ → ℝ, ExpTail g ∧ ∀ᶠ i in l, ‖F i‖ ≤ g (T (W i)) * Real.exp (r*(T (W i)*Y θ (W i)))

variable {F G : ι → ℂ} {r s : ℝ}

lemma Rate.const (z : ℂ) : Rate l W θ 0 (fun _ => z) :=
  ⟨_,ExpTail.const ‖z‖,by simp⟩

lemma Rate.add (f : Rate l W θ r F) (g : Rate l W θ r G) :
    Rate l W θ r (fun i => F i + G i) := by
  obtain ⟨_,x,a⟩ := f
  obtain ⟨_,y,b⟩ := g
  refine ⟨_,x.add y,?_⟩
  filter_upwards [a,b] with i p q
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add p q)

lemma Rate.mul (f : Rate l W θ r F) (g : Rate l W θ s G) :
    Rate l W θ (r+s) (fun i => F i * G i) := by
  obtain ⟨_,x,a⟩ := f
  obtain ⟨_,y,b⟩ := g
  refine ⟨_,x.mul y,?_⟩
  filter_upwards [a,b] with i p q
  rw [norm_mul,add_mul,Real.exp_add,mul_mul_mul_comm]
  exact mul_le_mul p q (norm_nonneg _) ((norm_nonneg _).trans p)

lemma Rate.sub (f : Rate l W θ r F) (g : Rate l W θ r G) :
    Rate l W θ r (fun i => F i - G i) := by
  simpa only [zero_add,neg_one_mul,← sub_eq_add_neg] using
    f.add (show Rate l W θ r (fun i => -1*G i) from by simpa only [zero_add] using (Rate.const (-1)).mul g)

include hp ht hθ in
lemma Rate.vanish (f : Rate l W θ r F) (hr : r<0) : Tendsto F l (𝓝 0) := by
  obtain ⟨g,x,a⟩ := f
  have t : Tendsto (fun i => T (W i)) l atTop := tendsto_neg_atBot_atTop.comp hp
  apply squeeze_zero_norm' _ ((x (-(r*(θ/2))) (neg_pos.mpr (mul_neg_of_neg_of_pos hr
    (half_pos hθ.1)))).comp t)
  filter_upwards [a,angles hp ht hθ] with i p q
  apply p.trans
  have n : 0≤g (T (W i)) := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans p) (Real.exp_pos _)
  apply mul_le_mul_of_nonneg_left _ n
  rw [Real.exp_le_exp,neg_neg,mul_assoc r,mul_comm (θ/2)]
  exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left q.2.1 (zero_le_one.trans q.1)) hr.le
end MWZ.Return
