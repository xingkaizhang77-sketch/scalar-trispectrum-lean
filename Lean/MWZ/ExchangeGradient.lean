module
public import MWZ.ExchangeSqueezedPathWhole
public import MWZ.ExchangeAbelReconstruct

/-! The derivative vertices of Appendix C have at least two powers of
the hard time before applying the common scale-factor measure. Their
Abel boundary values are computed from unsubtracted Fourier moments. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeGradient
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeAbel MWZ.ExchangeLate
open Clock.Bulk.SoftRetarded (softError)

def test (p : Model) (n : ℕ) (K : ℂ) (e x : ℝ) :=
  Bulk.power (ix p.l) x * (InIn.damping e (-x) * exp (K*x) * (x:ℂ)^n) / (x:ℂ)^4

variable {p : Model} {P : Bool → Wave} {a : Bool} {x e : ℝ} {n : ℕ} {k : ℂ} {K : Wave}

lemma reg (p : Model) (n : ℕ) (k : ℂ) (e : ℝ) : Reg (test p n k e) := by
  have j : Continuous (fun t : ℝ => InIn.damping e (-t) * exp (k*t) * (t:ℂ)^n) := by
    unfold InIn.damping; fun_prop
  exact ((regPow _).mul j.continuousOn).div (continuous_ofReal.pow _).continuousOn
    (fun _ ht => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp ht).ne))

lemma local_bound (p : Model) (hn : 2≤n) (hk : k.re=0) (he : 0≤e) (hx : x ∈ late) :
    ‖test p n k e x * Bulk.power (3/2) x‖ ≤ (1+e)*profile x := by
  apply local_power hx
  have b : ‖x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_neg hx.2]; linarith [hx.1]
  have w : ‖exp (k*x)‖ = 1 := by simp [norm_exp,hk]
  have d : ‖InIn.damping e (-x)‖ ≤ 1+e := by
    rw [InIn.damping,norm_mul,norm_exp,neg_mul,neg_re,mul_re,
      ofReal_re,ofReal_im,zero_mul,sub_zero]
    apply (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg he (neg_pos.mpr hx.2).le)))).trans
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul,norm_real,norm_real,norm_neg,Real.norm_eq_abs e,abs_of_nonneg he]
    exact add_le_add le_rfl (mul_le_of_le_one_right he b)
  rw [norm_mul,norm_mul,w,mul_one,norm_pow,norm_real]
  exact mul_le_mul d (pow_le_pow_of_le_one (norm_nonneg _) b hn)
    (by positivity) (by positivity)

lemma tests (p : Model) (hn : 2≤n) (hK : ∀ q, (K q).re=0)
    (d : Tendsto K pos0 (𝓝 k)) {E : ℝ → ℝ} (de : Tendsto E pos0 (𝓝 0))
    (hs : ∀ᶠ q in pos0, 0≤E q) :
    Tests (fun q => test p n (K q) (E q)) (test p n k 0) := by
  refine ⟨⟨2,?_⟩,?_,fun _ => reg _ _ _ _⟩
  · filter_upwards [hs,de.eventually (gt_mem_nhds one_pos)] with q a b
    intro x hx
    exact (local_bound p hn (hK q) a hx).trans (mul_le_mul_of_nonneg_right
      (by linarith : 1+E q≤2) (Real.rpow_nonneg (neg_pos.mpr hx.2).le _))
  intro x _
  exact ((((dampMoves de x).mul (d.mul_const (x:ℂ)).cexp).mul_const ((x:ℂ)^n)).const_mul
    (Bulk.power (ix p.l) x)).div_const _

lemma expand (p : Model) (n : ℕ) (k : ℂ) (e : ℝ) (U : Wave) (x : ℝ) :
    test p n k e x * U x =
      entry n (ix p.l) (↑e+k) U x - (e:ℂ)*entry (n+1) (ix p.l) (↑e+k) U x := by
  simp only [test,ExchangeAbel.entry,pw,InIn.damping,ofReal_neg,neg_mul,mul_neg,neg_neg,pow_succ,
    add_mul,exp_add]
  ring

lemma integrable (p : Model) (hn : 2≤n) (hk : k.re=0) (he : 0<e) :
    IntegrableOn (fun x => test p n k e x * Bulk.power (3/2) x) (Iio 0) := by
  have s : Iic (-1:ℝ) ∪ late = Iio 0 := by
    ext x
    simp only [late,mem_union,mem_Iic,mem_Ioo,mem_Iio]
    constructor
    · rintro (h|h)
      · linarith
      exact h.2
    intro h
    rcases le_or_gt x (-1) with g|g
    · exact Or.inl g
    exact Or.inr ⟨g,h⟩
  rw [← s]
  apply IntegrableOn.union
  · have d : Growth (Bulk.power (3/2)) (3/2) 1 := by
      refine ⟨regPow _,zero_le_one,fun x hx => ?_⟩
      rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (ExchangeAbel.neg hx))]
      norm_num
    have h : 0 < ((e:ℂ)+k).re := by simpa [hk] using he
    simp_rw [expand]
    exact (d.integrable n _ h).sub ((d.integrable (n+1) _ h).const_mul _)
  apply (area.const_mul (1+e)).mono'
  · exact (((reg _ _ _ _).mul (regPow _)).mono Ioo_subset_Iio_self).aestronglyMeasurable
      measurableSet_Ioo
  exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ hx => local_bound p hn hk he.le hx)

lemma early_term (hp : Physical p P) (pr : Prepared p P) (a : Bool) (n : ℕ)
    (hK : ∀ q, (K q).re=0) (d : Tendsto K pos0 (𝓝 k)) (hk : k ≠ 0) :
    Early p P a (fun q => test p n (K q))
      (fun w => Triad.factor p w * plain n (ix p.l+Δ w) k) := by
  constructor
  · have t := (pr n a K k hK d hk).sub (ExchangeAbel.damp.mul (pr (n+1) a K k hK d hk))
    rw [mul_zero,sub_zero] at t
    apply t.congr
    filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [self_mem_nhdsWithin] with e he
    have i := soft_int hp a hq n (freq_pos hK q he)
    have j := soft_int hp a hq (n+1) (freq_pos hK q he)
    simp only [tail,expand]
    unfold ExchangeAbel.freq at i j
    rw [integral_sub i (j.const_mul _),integral_const_mul]
    rfl
  intro w
  let z := ix p.l+Δ w
  have hz : z.re < 3 := by norm_num [z,ix,Δ]
  have t := (plain_reads n z hz hK d hk).sub
    (ExchangeAbel.damp.mul (plain_reads (n+1) z hz hK d hk))
  rw [zero_mul,sub_zero] at t
  apply ((ExchangeAbel.const (Triad.factor p w)).mul t).congr
  filter_upwards with q
  filter_upwards [self_mem_nhdsWithin] with e he
  have i := low_const.integrable n z (freq_pos hK q he)
  have j := low_const.integrable (n+1) z (freq_pos hK q he)
  rw [tail,ExchangeAbel.moment,ExchangeAbel.moment,← integral_const_mul,
    ← integral_sub i (j.const_mul _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  rw [expand]
  unfold Attach.wave
  simp only [ExchangeAbel.entry,pw,z,ExchangeAbel.freq,Bulk.power,cpow_add _ _
    (ofReal_ne_zero.mpr (neg_pos.mpr (ExchangeAbel.neg hx)).ne')]
  ring

end MWZ.ExchangeGradient
