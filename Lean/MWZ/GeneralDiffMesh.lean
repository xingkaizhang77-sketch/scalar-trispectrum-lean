module
public import MWZ.GeneralDiffShift
public import MWZ.ExchangeSurfaceShift
/-! A common bound on the closing shell for strictly positive damping.
The shift ensures the mesh never samples the unknown undamped value. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.Window MWZ.Spectrum MWZ.ExchangeDiff

variable {M : ℕ} {s x y A B : ℝ}

def Positive (F : ℝ → ℂ) (M : ℕ) (B x : ℝ) :=
  ∀ a e : ℝ, 0<a → 0≤e → a+M*e≤1 → ‖diff e F M a‖ ≤ B*((2*e)^M/x^12)

lemma mesh {F : ℝ → ℂ} (h : Positive F M B x) (hb : 0≤B) (a : ℝ) (ha : 0<a)
    (hA : a≤1/2) (e : ℝ) (he : 0≤e) (hm : M*e≤1) :
    ‖diff e (fun t => F (a+t/2)) M 0‖ ≤ B*((2*e)^M/x^12) := by
  rw [half_diff,zero_div,add_zero]
  apply (h a (e/2) ha (by positivity) (by linarith)).trans
  apply mul_le_mul_of_nonneg_left _ hb
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) M)
    (by positivity)

lemma shell_stable {F G : ℝ → ℂ} (hM : M=192*12+1) (h : 0≤A) (b : 0≤B)
    (hs : 0<s) (hs' : s≤1) (hy : 0<y) (hyx : y≤x) (hxy : x≤2*y) (hx : x≤1)
    (u : ∀ e : ℝ, 0<e → e≤1 → ‖F e - G e‖ ≤ A*Tilt.rate s e*x^((1:ℝ)/8))
    (f : Positive F M B x) (g : Positive G M B y) (a : ℝ) (ha : 0<a) (hA : a≤1/2) :
    ‖F a-G a‖ ≤ costBound M (A*2^23) B*x^((1:ℝ)/192) := by
  have t := two_surface hM (show 0≤A*2^23 by positivity) b hs hs' hy hyx hxy hx
    (fun e => F (a+e/2)) (fun e => G (a+e/2)) (fun e he le => by
      apply (u _ (by positivity) (by linarith)).trans
      rw [mul_assoc A (2^23)]
      have q : 0<x := hy.trans_le hyx
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (half_rate_bound ha.le he) h)
        (by positivity)) (mesh f b a ha hA) (mesh g b a ha hA)
  simpa only [zero_div,add_zero] using t

lemma first_bound {F : ℝ → ℂ} (f : Positive F 1 B x) (hb : 0≤B) :
    Tendsto F pos0 (𝓝 (limUnder pos0 F)) ∧
    ∀ a, 0<a → a≤1 → ‖limUnder pos0 F - F a‖ ≤ B*(2*a/x^12) := by
  have j (a y : ℝ) (hy : 0<y) (h : y≤a) (ha : a≤1) :
      ‖F y - F a‖ ≤ B*(2*a/x^12) := by
    have k := f y (a-y) hy (sub_nonneg.mpr h) (by push_cast; linarith)
    rw [diff,diff,diff,pow_one,add_sub_cancel] at k
    exact k.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) hb)
  have u : Tendsto (fun a : ℝ => B*(2*a/x^12)) pos0 (𝓝 0) := by
    simpa using (((show Tendsto (fun a : ℝ => a) pos0 (𝓝 0) from nhdsWithin_le_nhds).const_mul 2).div_const
      (x^12)).const_mul B
  have c : Cauchy (map F pos0) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    let T := {a : ℝ | a ∈ Ioo (0:ℝ) 1 ∧ B*(2*a/x^12)<ε}
    have t : T ∈ pos0 := inter_mem (Ioo_mem_nhdsGT one_pos) (u.eventually (gt_mem_nhds hε))
    refine ⟨F '' T,image_mem_map t,?_⟩
    rintro _ ⟨e,⟨he,se⟩,rfl⟩ _ ⟨d,⟨hd,sd⟩,rfl⟩
    rw [dist_eq_norm]
    rcases le_total e d with l|l
    · exact (j d e he.1 l hd.2.le).trans_lt sd
    rw [norm_sub_rev]
    exact (j e d hd.1 l he.2.le).trans_lt se
  obtain ⟨z,hz⟩ := cauchy_iff_exists_le_nhds.mp c
  have l : Tendsto F pos0 (𝓝 z) := hz
  rw [l.limUnder_eq]
  refine ⟨l,fun a ha ha' => le_of_tendsto (l.sub_const _).norm ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ha] with y hy using j a y hy.1 hy.2.le ha'

end MWZ.GeneralDiff
