module
public import Clock.Hankel
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.BD

def denom (s : ℂ) (m : ℝ) := s^2+(m:ℂ)^2
lemma fact (s : ℂ) (m : ℝ) : denom s m = (s+ix m)*(s-ix m) := by
  unfold denom
  rw [← sq_sub_sq,phase_sq]
  ring
lemma nonzero {s : ℂ} (hs : 0 < s.re) (m : ℝ) : denom s m ≠ 0 := by
  rw [fact]
  apply mul_ne_zero <;> apply ne_of_apply_ne Complex.re <;> simp [ix,hs.ne']
lemma rec_moment {s : ℂ} (hs : 0 < s.re) (m : ℝ) :
    (2*s+1)*moment (s+1) m = denom s m*moment s m := by
  have h1 : 0 < (s+1/2).re := by simp;linarith
  have h2 : s+1/2 ≠ 0 := ne_of_apply_ne Complex.re (by simpa using h1.ne')
  have hh := fact s m
  have p := (mul_ne_zero_iff.mp (hh ▸ nonzero hs m))
  rw [mellin (by simp;linarith : 0 < (s+1).re) m, mellin hs m,
    show s+1+ix m = s+ix m+1 by ring,show s+1-ix m=s-ix m+1 by ring,
    show s+1+1/2=s+1/2+1 by ring, Gamma_add_one _ p.1,Gamma_add_one _ p.2,
    Gamma_add_one _ h2,cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),cpow_one,hh,
    show 2*s+1=2*(s+1/2) by ring]
  generalize (2:ℂ)^s = a
  generalize Gamma (s+1/2) = b
  generalize s+1/2 = c at h2 ⊢
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

/-- Continue the sum as a whole. The integral in the shifted moment
converges on the entire open half-plane Re s > -2. -/
def cont (s : ℂ) (m : ℝ) := (2*s+3)*moment (s+2) m / denom s m
lemma continues {s : ℂ} (hs : 0 < s.re) (m : ℝ) :
    cont s m = moment s m + moment (s+1) m := by
  have e := rec_moment (by simp;linarith : 0 < (s+1).re) m
  rw [show s+1+1=s+2 by ring,show 2*(s+1)+1=2*s+3 by ring] at e
  rw [cont,div_eq_iff (nonzero hs m),e]
  have k := rec_moment hs m
  unfold denom at *
  linear_combination k

lemma holomorphic {s : ℂ} (hs : -2 < s.re) (m : ℝ) (hn : denom s m ≠ 0) :
    DifferentiableAt ℂ (fun z => cont z m) s := by
  have he : (fun z => cont z m) =ᶠ[𝓝 s]
      fun z => (2*z+3)*(↑(Real.sqrt Real.pi)*Gamma (z+2+ix m)*Gamma (z+2-ix m) /
        ((2:ℂ)^(z+2)*Gamma (z+2+1/2))) / denom z m := by
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds hs)] with z hz
    change -2 < z.re at hz
    rw [cont,mellin (by simp;linarith : 0 < (z+2).re)]
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  have dg (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z := by
    apply differentiableAt_Gamma
    intro n h
    rw [h] at hz
    simp at hz
    exact (Nat.cast_nonneg n).not_gt hz
  have d (f : ℂ → ℂ) (df : DifferentiableAt ℂ f s) (hf : 0 < (f s).re) :=
    (dg _ hf).comp s df
  apply DifferentiableAt.fun_div
  · apply DifferentiableAt.fun_mul (by fun_prop)
    apply DifferentiableAt.fun_div
    · apply DifferentiableAt.fun_mul
      · apply DifferentiableAt.fun_mul (differentiableAt_const _)
        exact d (fun z => z+2+ix m) (by fun_prop) (by simp [ix];linarith)
      · exact d (fun z => z+2-ix m) (by fun_prop) (by simp [ix];linarith)
    · apply DifferentiableAt.fun_mul
      · fun_prop (disch := norm_num [mem_slitPlane_iff])
      · exact d (fun z => z+2+1/2) (by fun_prop) (by simp; linarith)
    · exact mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (by norm_num))) (Gamma_ne_zero_of_re_pos (by simp;linarith))
  · unfold denom;fun_prop
  · exact hn
end Clock.BD
