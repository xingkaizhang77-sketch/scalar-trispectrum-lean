module
public import Clock.InIn
/-! The soft in-in vertex (B.1) with Abel damping.
Use the Schläfli integral for exp(-x) K_{iμ}(x), in t/(1-t) coordinates.
Fubini applies in the convergence half-plane. BDModeUnique and SoftRetardedMatch
identify the kernel and its continuation from the free BD data. -/
open Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.BD

def scale (t : ℝ) := 2*t*(1-t)
def weight (m t : ℝ) := (t:ℂ)^(ix m-1)*(1-(t:ℂ))^(-ix m-1)
def radial (m x : ℝ) :=
  (1/2:ℂ)*∫ t in Ioo (0:ℝ) 1, weight m t * Complex.exp (-(↑((scale t)⁻¹)*x))
def moment (s : ℂ) (m : ℝ) :=
  ∫ x in Ioi (0:ℝ), (x:ℂ)^(s-1)*radial m x
def ker (s : ℂ) (m : ℝ) (z : ℂ) (t x : ℝ) :=
  weight m t * InIn.M s (↑((scale t)⁻¹)*z) x

lemma pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < scale t :=
  mul_pos (mul_pos two_pos ht.1) (sub_pos.mpr ht.2)
lemma tilt_pos {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < (↑((scale t)⁻¹)*z).re := by simpa using mul_pos (inv_pos.mpr (pos ht)) hz

lemma inner {s : ℂ} (hs : 0 < s.re) (m : ℝ) {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x in Ioi (0:ℝ), ker s m z t x) =
      z^(-s) * ((2:ℂ)^s * Gamma s)*((t:ℂ)^(s+ix m-1)*(1-(t:ℂ))^(s-ix m-1)) := by
  have h := pos ht
  unfold ker InIn.M
  have he := InIn.laplace hs (tilt_pos hz ht)
  unfold InIn.ray InIn.M at he
  have ar : (↑((scale t)⁻¹):ℂ).arg + z.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_ofReal_of_nonneg (inv_pos.mpr h).le,zero_add]
    exact ⟨neg_pi_lt_arg _,arg_le_pi _⟩
  rw [integral_const_mul,he,mul_cpow ar,ofReal_inv,inv_cpow_eq_ite,
    ite_eq_right (by rw [arg_ofReal_of_nonneg h.le]; exact Real.pi_pos.ne),cpow_neg,inv_inv]
  have ht' := sub_pos.mpr ht.2
  unfold scale weight
  rw [ofReal_mul, mul_cpow_ofReal_nonneg (mul_pos two_pos ht.1).le ht'.le,
    ofReal_mul, mul_cpow_ofReal_nonneg zero_le_two ht.1.le,ofReal_ofNat,ofReal_sub,ofReal_one,
    show s+ix m-1=s+(ix m-1) by ring,show s-ix m-1=s+(-ix m-1) by ring,
    cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'),
    cpow_add _ _ (show 1-(t:ℂ) ≠ 0 by exact_mod_cast ht'.ne')]
  ring

lemma abs_inner {s : ℂ} (hs : 0 < s.re) (m : ℝ) {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x in Ioi (0:ℝ), ‖ker s m z t x‖) =
      ‖(z.re:ℂ)^(-(s.re:ℂ)) * ((2:ℂ)^(s.re:ℂ) * Gamma (s.re:ℂ))*
        ((t:ℂ)^((s.re:ℂ)-1)*(1-(t:ℂ))^((s.re:ℂ)-1))‖ := by
  have h : (∫ x in Ioi (0:ℝ), ker (s.re:ℂ) 0 (z.re:ℂ) t x) = ↑(∫ x in Ioi (0:ℝ), ‖ker s m z t x‖) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' := mem_Ioi.mp hx
    have ht' := sub_pos.mpr ht.2
    simp only [ker,weight,InIn.M,norm_mul,norm_exp,← show ↑(1-t:ℝ) = 1-(t:ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos ht.1,norm_cpow_eq_rpow_re_of_pos ht',
      norm_cpow_eq_rpow_re_of_pos hx',ofReal_mul,ofReal_cpow ht.1.le,ofReal_cpow ht'.le,
      ofReal_cpow hx'.le,ofReal_exp]
    simp [ix]
  rw [inner (s := (s.re:ℂ)) hs 0 (show 0 < (z.re:ℂ).re from hz) ht] at h
  simp only [ix,ofReal_zero,zero_mul,add_zero,sub_zero] at h
  rw [h,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

lemma fubini {s : ℂ} (hs : 0 < s.re) (m : ℝ) {z : ℂ} (hz : 0 < z.re) :
    Integrable (Function.uncurry (ker s m z))
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioi 0))) := by
  have meas : AEStronglyMeasurable (Function.uncurry (ker s m z))
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioo.prod measurableSet_Ioi)
    intro p hp
    have h₁ : 0 < p.1 := hp.1.1
    have h₂ : 0 < 1-p.1 := sub_pos.mpr hp.1.2
    have h₃ : 0 < p.2 := hp.2
    have h₄ := pos hp.1
    apply ContinuousAt.continuousWithinAt
    unfold Function.uncurry ker weight InIn.M
    apply ContinuousAt.mul
    · apply ContinuousAt.mul
      · exact (continuous_ofReal.comp continuous_fst).continuousAt.cpow continuousAt_const
          (mem_slitPlane_iff.mpr (.inl h₁))
      · exact (continuousAt_const.sub (continuous_ofReal.comp continuous_fst).continuousAt).cpow
          continuousAt_const (mem_slitPlane_iff.mpr (.inl (by simpa using h₂)))
    · apply ContinuousAt.mul
      · exact (continuous_ofReal.comp continuous_snd).continuousAt.cpow continuousAt_const
          (mem_slitPlane_iff.mpr (.inl h₃))
      · have c : Continuous scale := by unfold scale; fun_prop
        fun_prop (disch := first | exact ofReal_ne_zero.mpr h₄.ne' | exact h₄.ne')
  apply (integrable_prod_iff meas).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (InIn.Mint hs (tilt_pos hz ht)).const_mul (weight m t)
  · have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (betaIntegral_convergent (u := (s.re:ℂ)) (v := (s.re:ℂ)) hs hs)
    apply (((h.mono_set Ioo_subset_Ioc_self).const_mul
      ((z.re:ℂ)^(-(s.re:ℂ)) * ((2:ℂ)^(s.re:ℂ)*Gamma (s.re:ℂ)))).norm).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (abs_inner hs m hz ht).symm

lemma mellin {s : ℂ} (hs : 0 < s.re) (m : ℝ) :
    moment s m = ↑(Real.sqrt Real.pi) * Gamma (s+ix m)*Gamma (s-ix m) /
      ((2:ℂ)^s * Gamma (s+1/2)) := by
  have h : moment s m = (1/2:ℂ) * ∫ t in Ioo (0:ℝ) 1, ∫ x in Ioi (0:ℝ), ker s m 1 t x := by
    rw [integral_integral_swap (fubini hs m (show 0 < (1:ℂ).re by simp)),← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp only [radial,ker,mul_one,InIn.M,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    ring
  have e : (∫ t in Ioo (0:ℝ) 1, ∫ x in Ioi (0:ℝ), ker s m 1 t x) =
      ((2:ℂ)^s*Gamma s)*betaIntegral (s+ix m) (s-ix m) := by
    rw [betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo (fun _ ht => by simpa using inner hs m (show 0 < (1:ℂ).re by simp) ht)
  have hn : 0 < (2*s).re := by simp;linarith
  have hd : 0 < (s+1/2).re := by simp;linarith
  have h2 : (2:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  rw [h,e,betaIntegral_eq_Gamma_mul_div _ _ (by simpa [ix]) (by simpa [ix]),
    show s+ix m+(s-ix m) = 2*s by ring]
  have dup := Gamma_mul_Gamma_add_half s
  rw [cpow_sub _ _ (by norm_num : (2:ℂ) ≠ 0),cpow_one,two_mul,cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),
    ← two_mul s] at dup
  apply (eq_div_iff (mul_ne_zero h2 (Gamma_ne_zero_of_re_pos hd))).mpr
  have dd : Gamma s * Gamma (s+1/2)*((2:ℂ)^s*2^s) = Gamma (2*s)*↑(Real.sqrt Real.pi)*2 := by
    rw [dup]
    generalize (2:ℂ)^s = p at h2 ⊢
    field_simp
  generalize (2:ℂ)^s = p at dd ⊢
  generalize Gamma (s+1/2) = D at dd ⊢
  have hne := Gamma_ne_zero_of_re_pos hn
  generalize Gamma (2*s) = G at dd hne ⊢
  field_simp
  linear_combination Gamma (s+ix m)*Gamma (s-ix m)*dd
end Clock.BD
