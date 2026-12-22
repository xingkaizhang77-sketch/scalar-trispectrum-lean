module
public import MWZ.QuarticBound
/-! Abel-regulated time integration on an unbounded negative interval. Only the final surface stays fixed here. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}


open Asymptotics

variable {F G : ℝ → Wave} (he : 0<e) (hb : B<0)

def damp (e t : ℝ) := exp ((e:ℂ)*t)
def val (e B : ℝ) (H : Wave) := ∫ t in Iic B, damp e t * H t

include he hb in
lemma major {g : ℝ → ℝ} (h : ExpTail g) (u : ContinuousOn g (Ioi 0)) :
    IntegrableOn (fun t => ‖damp e t‖ * g (-t)) (Iic B) := by
  have c : ContinuousOn (fun t => ‖damp e t‖ * g (-t)) (Iic B) :=
    (show Continuous (fun t => ‖damp e t‖) by unfold damp; fun_prop).continuousOn.mul
      (u.comp continuous_neg.continuousOn (fun _ ht => neg_pos.mpr ((mem_Iic.mp ht).trans_lt hb)))
  have f : IntegrableAtFilter (fun t : ℝ => exp (↑(e/2:ℝ)*t)) atBot volume :=
    ⟨Iic B,Iic_mem_atBot B,integrableOn_exp_mul_complex_Iic
      (by rw [ofReal_re];exact half_pos he) B⟩
  apply c.locallyIntegrableOn measurableSet_Iic |>.integrableOn_of_isBigO_atBot _ f
  apply IsBigO.of_bound 1
  have j := (h _ (half_pos he)).comp tendsto_neg_atBot_atTop
  filter_upwards [j.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℝ)‖ < 1))] with t ht
  simp only [Function.comp_apply,neg_mul_neg,norm_mul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at ht
  simp only [damp,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_exp,←ofReal_mul,ofReal_re,one_mul]
  rw [show e*t=e/2*t+e/2*t by ring, Real.exp_add,mul_assoc,mul_comm (Real.exp _) |g _|]
  exact mul_le_of_le_one_right (Real.exp_pos _).le ht.le

include he hb in
lemma Family.integrable (f : Family F) (hk : k ∈ small) :
    IntegrableOn (fun t => damp e t * F k t) (Iic B) := by
  obtain ⟨_,p,r,b⟩ := f.dom
  have u : Continuous (damp e) := by unfold damp; fun_prop
  apply (major he hb p r).mono'
    ((u.continuousOn.mul ((f.reg k hk).mono (Iic_subset_Iio.mpr hb))).aestronglyMeasurable measurableSet_Iic)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (b k hk t ((mem_Iic.mp ht).trans_lt hb)) (norm_nonneg _)

include he hb in
lemma under (f : Family F) (hf : ∀ t:ℝ, t<0 → Tendsto (fun k => F k t) pos0 (𝓝 0)) :
    Tendsto (fun k => val e B (F k)) pos0 (𝓝 0) := by
  obtain ⟨g,p,r,b⟩ := f.dom
  have m (k : ℝ) (hk : k ∈ small) : ∀ᵐ t ∂volume.restrict (Iic B), ‖damp e t*F k t‖ ≤
      ‖damp e t‖*g (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (b k hk t ((mem_Iic.mp ht).trans_lt hb)) (norm_nonneg _)
  have x : ∀ᵐ t ∂volume.restrict (Iic B), Tendsto (fun k => damp e t*F k t) pos0 (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simpa using (hf t ((mem_Iic.mp ht).trans_lt hb)).const_mul (damp e t)
  simpa only [val,integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖damp e t‖ * g (-t)) (eventually_small.mono fun _ hk =>
      (f.integrable he hb hk).aestronglyMeasurable)
    (eventually_small.mono m) (major he hb p r) x
end MWZ.Quartic
