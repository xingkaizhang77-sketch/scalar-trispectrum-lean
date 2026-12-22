module
public import MWZ.SpectrumRead
/-! A character at an isolated, nonzero frequency cannot hide in a
sum with a finite limit. Other frequencies may coincide or vanish. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
def tone (r h : ℝ) := (h:ℂ)^ix r

lemma dist {r s : ℝ} (g : r ≠ s) : ∃ t : ℝ, 0<t ∧ tone r t ≠ tone s t := by
  let t := Real.exp (Real.pi/(r-s))
  have a : 0<t := Real.exp_pos _
  have b : tone (r-s) t = -1 := by
    rw [tone,cpow_def_of_ne_zero (ofReal_ne_zero.mpr a.ne'),← ofReal_log a.le,
      ix,← mul_assoc,← ofReal_mul,show Real.log t * (r-s) = Real.pi by
        rw [show Real.log t = _ from Real.log_exp _,div_mul_cancel₀ _ (sub_ne_zero.mpr g)],
      exp_pi_mul_I]
  refine ⟨t,a,fun e => ?_⟩
  rw [tone,show ix (r-s) = ix r - ix s by simp [ix,sub_mul],
    cpow_sub _ _ (ofReal_ne_zero.mpr a.ne')] at b
  unfold tone at e
  rw [e,div_self (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr a.ne')))] at b
  norm_num at b

lemma shrink {t : ℝ} (ht : 0<t) :
    Tendsto (fun h : ℝ => t*h) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul t
  · filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos ht hh

lemma step {t : ℝ} (ht : 0<t) {h : ℝ} (hh : 0<h) (r : ℝ) :
    tone r (t*h) = tone r t * tone r h := by
  rw [tone,ofReal_mul,mul_cpow_ofReal_nonneg ht.le hh.le];rfl

lemma alone {r : ℝ} (hr : r ≠ 0) {b z : ℂ}
    (H : Tendsto (fun h => tone r h * b) (𝓝[>] 0) (𝓝 z)) : b = 0 := by
  obtain ⟨t,ht,d⟩ := dist hr
  have a : tone r t ≠ 1 := by simpa [tone,ix] using d
  have e := (H.comp (shrink ht)).sub H
  rw [sub_self] at e
  have j : Tendsto (fun _ : ℝ => ‖(tone r t - 1)*b‖) (𝓝[>] 0) (𝓝 0) := by
    have c := e.norm
    rw [norm_zero] at c
    apply c.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have u : ‖tone r h‖ = 1 := by rw [tone,norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hh)];simp [ix]
    rw [Function.comp_apply,step ht hh,show tone r t * tone r h * b - tone r h * b =
      tone r h * ((tone r t - 1)*b) by ring,norm_mul,u,one_mul]
  exact (mul_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds j))).resolve_left
    (sub_ne_zero.mpr a)

theorem unique_tone {ι : Type} [DecidableEq ι] (f : ι → ℝ) (r : ℝ) (hr : r ≠ 0)
    (S : Finset ι) (hf : ∀ i ∈ S, r ≠ f i) (A : ι → ℂ) (b z : ℂ)
    (H : Tendsto (fun h => tone r h * b + ∑ i ∈ S, tone (f i) h * A i) (𝓝[>] 0) (𝓝 z)) :
    b = 0 := by
  induction S using Finset.induction_on generalizing A b z with
  | empty => exact alone hr (z := z) (by simpa using H)
  | @insert i S hi ih =>
    obtain ⟨t,ht,m⟩ := dist (hf i (Finset.mem_insert_self _ _))
    have e := (H.comp (shrink ht)).sub (H.const_mul (tone (f i) t))
    apply (mul_eq_zero.mp (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j => (tone (f j) t - tone (f i) t)*A j) ((tone r t - tone (f i) t)*b)
      (z-tone (f i) t*z) ?_)).resolve_left (sub_ne_zero.mpr m)
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Function.comp_apply,Finset.sum_insert hi,step ht (mem_Ioi.mp hh)]
    rw [mul_add,mul_add,Finset.mul_sum]
    have g : (∑ j ∈ S, tone (f j) h * ((tone (f j) t - tone (f i) t) * A j)) =
        (∑ j ∈ S, tone (f j) t * tone (f j) h * A j) -
          ∑ j ∈ S, tone (f i) t * (tone (f j) h * A j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [g]
    ring
end MWZ.Spectrum
