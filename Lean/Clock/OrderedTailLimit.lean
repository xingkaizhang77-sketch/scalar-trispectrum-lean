module
public import Clock.OrderedTailKernel
/-! The Taylor remainder of the A.12 correction after both integrations
and the real-time Abel limit. Each order n removes a finite polynomial
of degree n+4 in 1/R and is evaluated without time cutoffs. -/
open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn.Ordered

def jet (w : ℝ) (i j k : ℕ) (z : ℂ) (h v y : ℝ) :=
  weight w v y * (h*v*y:ℝ)^i * (y:ℂ)^j * poly k (-z*(h*v*y:ℝ)) * exp (-z*y)

/-- The removed piece involves only powers h^i through h^(i+k). -/
lemma jet_eq (w : ℝ) (i j k : ℕ) (z : ℂ) (h v y : ℝ) :
    jet w i j k z h v y =
      ∑ d ∈ Finset.range (k+1), (h:ℂ)^(i+d) *
        (weight w v y * ((v:ℂ)*y)^i * (y:ℂ)^j * (-z*v*y)^d / d.factorial * exp (-z*y)) := by
  unfold jet poly
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  push_cast
  ring_nf

def scale (n j k : ℕ) (z : ℂ) :=
  (-z)^(k+1)/k.factorial * ((n+j+1).factorial:ℂ)/z^((n+j+1)+1)

def piece (w : ℝ) (n j k : ℕ) (z : ℂ) (h : ℝ) :=
  (h:ℂ)^(n+5) * scale n j k z * angular w n (n+j+1) k h

private lemma pointwise_tail (w : ℝ) (i j k n : ℕ) (z : ℂ) (h : ℝ) {v y : ℝ}
    (hv : 0 < v) (hy : 0 < y) (hi : i+k = n+4) :
    mono w i j z h v y - jet w i j k z h v y =
      (h:ℂ)^(n+5) * ((-z)^(k+1)/k.factorial) * (v:ℂ)^(s w+4+n) *
        (radial (n+j+1) z y * E k (-z*↑(h*v)*y)) := by
  have vn := ofReal_ne_zero.mpr hv.ne'
  have yn := ofReal_ne_zero.mpr hy.ne'
  have e : (v:ℂ)^(s w+4+n) = (v:ℂ)^(s w-1)*(v:ℂ)^(n+5) := by
    rw [← cpow_natCast,← cpow_add _ _ vn];push_cast;ring_nf
  unfold mono jet
  rw [remainder k (-z*↑(h*v*y)),e,weight,radial,ofReal_mul (h*v),
    ← mul_assoc (-z) (↑(h*v):ℂ) ↑y]
  push_cast
  have s' : n+5=i+k+1 := by omega
  have ypow : (y:ℂ)^(n+j+1) = (y:ℂ)^(i+k+1)*(y:ℂ)^j/(y:ℂ)^4 := by
    apply (eq_div_iff (pow_ne_zero _ yn)).mpr
    rw [← pow_add,← pow_add,show n+j+1+4=i+k+1+j by omega]
  rw [ypow,s']
  ring_nf

/-- No regulator cutoff in v or y. First take the radial integral, then
the angular integral. Fubini with the Taylor parameter is proved in
`tilted_int`. -/
def residual (w : ℝ) (i j k : ℕ) (z : ℂ) (h : ℝ) :=
  ∫ v in Ioc (0:ℝ) 1, ∫ y in Ioi (0:ℝ), mono w i j z h v y - jet w i j k z h v y

theorem evaluate (w : ℝ) (i j k n : ℕ) {z : ℂ} {h : ℝ} (hz : 0 < z.re)
    (hh : 0 ≤ h) (hi : i+k=n+4) :
    residual w i j k z h = piece w n j k z h := by
  unfold residual piece angular
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have e := integral_congr_ae (μ := volume.restrict (Ioi (0:ℝ)))
    (f := fun y => mono w i j z h v y - jet w i j k z h v y)
    (g := fun y => (h:ℂ)^(n+5) * ((-z)^(k+1)/k.factorial) * (v:ℂ)^(s w+4+n) *
        (radial (n+j+1) z y * E k (-z*↑(h*v)*y)))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using
          pointwise_tail w i j k n z h hv.1 hy hi)
  rw [e, integral_const_mul,radial_tail _ _ hz (mul_nonneg hh hv.1.le)]
  unfold scale
  ring_nf

lemma piece_cont (w : ℝ) (n j k : ℕ) (h : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun b => piece w n j k b h) z := by
  unfold piece scale
  fun_prop (disch := exact pow_ne_zero _ hz)

theorem piece_bound (w : ℝ) (n j k : ℕ) (z : ℂ) {h : ℝ} (hh : 0 ≤ h) :
    ‖piece w n j k z h‖ ≤ ‖scale n j k z‖*h^(n+5) := by
  unfold piece
  rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg hh,mul_comm _ (h^_)]
  exact mul_le_of_le_one_right (by positivity) (angular_bound w n (n+j+1) k hh)

lemma E_bound (k : ℕ) {w : ℂ} (hw : w.re ≤ 0) : ‖E k w‖ ≤ 1 := by
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) interval := integrable_const _
  have eq : (∫ _v in Ioc (0:ℝ) 1, (1:ℝ)) = 1 := by simp [Real.volume_real_Ioc]
  unfold E
  refine (norm_integral_le_of_norm_le hi ?_).trans eq.le
  filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
  rw [norm_mul,norm_pow,← ofReal_one,←ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2)]
  apply (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1]))).trans
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  simpa using mul_nonpos_of_nonpos_of_nonneg hw ht.1.le

def planeMeasure := interval.prod (volume.restrict (Ioi (0:ℝ)))

def delta (w : ℝ) (i j k : ℕ) (z : ℂ) (h : ℝ) (p : ℝ × ℝ) :=
  mono w i j z h p.1 p.2 - jet w i j k z h p.1 p.2

lemma int_delta (w : ℝ) (i j k n : ℕ) {z : ℂ} {h : ℝ} (hz : 0 < z.re)
    (hh : 0 ≤ h) (hi : i+k=n+4) :
    Integrable (delta w i j k z h) planeMeasure := by
  have hg : IntegrableOn (radial (n+j+1) z) (Ioi 0) := by
    rw [radial_eq]; exact Mint (by simp; positivity) hz
  let c := (h:ℂ)^(n+5) * ((-z)^(k+1)/k.factorial)
  apply ((hg.norm.comp_snd interval).const_mul ‖c‖).mono'
  · unfold interval
    rw [Measure.prod_restrict]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioc.prod measurableSet_Ioi)
    intro p hp
    have hp₁ := hp.1.1
    have hp₂ := hp.2
    have hc : ContinuousAt (fun x : ℝ × ℝ => (x.1:ℂ)^(s w-1)) p :=
      (continuous_ofReal.comp continuous_fst).continuousAt.cpow continuousAt_const
        (mem_slitPlane_iff.mpr (.inl hp₁))
    have he := pow_ne_zero 4 (ofReal_ne_zero.mpr (mem_Ioi.mp hp₂).ne')
    apply ContinuousAt.continuousWithinAt
    unfold delta mono jet poly weight
    fun_prop (disch := first | exact he | exact mem_slitPlane_iff.mpr (.inl hp₁))
  unfold interval
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
  have hv := hp.1.1
  have hy := mem_Ioi.mp hp.2
  have he : (-z*↑(h*p.1)*↑p.2).re ≤ 0 := by
    simp only [mul_re,ofReal_im,ofReal_re,neg_re,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hh hv.le)) hy.le
  rw [delta,pointwise_tail _ _ _ _ _ _ _ hv hy hi,norm_mul,norm_mul,norm_mul (radial _ _ _),
    norm_cpow_eq_rpow_re_of_pos hv]
  apply mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one hv.le hp.1.2
    (by norm_num [s,ix]; linarith [Nat.cast_nonneg (α := ℝ) n])))
    (mul_le_of_le_one_right (norm_nonneg _) (E_bound k he)) (by positivity) (norm_nonneg _)


def mulCoeff (p : End) (z : ℂ) (i j : ℕ) := coeff p z i * conj (coeff p (conj z) j)
def jetSum (p : End) (n : ℕ) (z : ℂ) (h v y : ℝ) :=
  ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
    mulCoeff p z i j * jet p.w i j (n+4-i) z h v y

def rest (p : End) (n : ℕ) (z : ℂ) (h : ℝ) (t : ℝ × ℝ) :=
  sector p z h t.1 t.2 - jetSum p n z h t.1 t.2

def value (p : End) (n : ℕ) (z : ℂ) (h : ℝ) :=
  ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
    mulCoeff p z i j * piece p.w n j (n+4-i) z h

theorem rest_integral (p : End) (n : ℕ) {z : ℂ} {h : ℝ} (hz : 0 < z.re)
    (hh : 0 ≤ h) :
    Integrable (rest p n z h) planeMeasure ∧
    ∫ t, rest p n z h t ∂planeMeasure = value p n z h := by
  have h₁ : rest p n z h = fun t => ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
      mulCoeff p z i j * delta p.w i j (n+4-i) z h t := by
    ext t : 1
    simp only [rest,sector,jetSum,mulCoeff,delta,mul_sub,Finset.sum_sub_distrib]
  have g (i : ℕ) (hi : i ∈ Finset.range 5) (j : ℕ) (_ : j ∈ Finset.range 5) :
      Integrable (fun t => mulCoeff p z i j * delta p.w i j (n+4-i) z h t) planeMeasure :=
    (int_delta _ _ _ _ n hz hh (by rw [Finset.mem_range] at hi;omega)).const_mul _
  have f (i : ℕ) (hi : i ∈ Finset.range 5) := integrable_finsetSum _ (g i hi)
  rw [h₁]
  refine ⟨integrable_finsetSum _ f,?_⟩
  rw [integral_finsetSum _ f,value]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (g i hi)]
  apply Finset.sum_congr rfl
  intro j _
  have h' : i+(n+4-i)=n+4 := by rw [Finset.mem_range] at hi;omega
  have h₀ := int_delta p.w i j _ n hz hh h'
  rw [integral_const_mul,←evaluate _ i j _ n hz hh h']
  unfold planeMeasure
  rw [integral_prod _ h₀]
  rfl

theorem value_cont (p : End) (n : ℕ) (h : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun b => value p n b h) z := by
  have hc (i : ℕ) : Continuous (fun b => coeff p b i) := by
    match i with
    | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [coeff];fun_prop
  unfold value
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  have f : Continuous (fun b => mulCoeff p b i j) := by unfold mulCoeff; fun_prop
  exact (f.tendsto z).mul (piece_cont _ _ _ _ _ hz)

theorem value_bound (p : End) (n : ℕ) (z : ℂ) :
    (fun h => value p n z h) =O[𝓝[>] (0:ℝ)] fun h => h^(n+5) := by
  have b (i j : ℕ) :
      (fun h => mulCoeff p z i j * piece p.w n j (n+4-i) z h) =O[𝓝[>] (0:ℝ)]
        fun h => h^(n+5) := by
    apply IsBigO.const_mul_left
    apply IsBigO.of_bound ‖scale n j (n+4-i) z‖
    filter_upwards [self_mem_nhdsWithin] with h hh
    simpa [Real.norm_eq_abs,abs_of_pos (mem_Ioi.mp hh)] using
      piece_bound p.w n j (n+4-i) z (mem_Ioi.mp hh).le
  have a (i : ℕ) (_ : i ∈ Finset.range 5) :=
    IsBigO.sum (s := Finset.range 5) (fun j _ => b i j)
  apply (IsBigO.sum a).congr_left
  intro x
  simp only [value,Finset.sum_apply]


/-- The ordered integral at h=1/R. The Taylor jet is a polynomial
in h at fixed (v,y), v = x/(hy). It multiplies the reciprocal
Jacobian here because the integral is in (x,y). -/
def subtracted (p : End) (n : ℕ) (a b e h x y : ℝ) :=
  (↑(h^((3:ℝ)/2)):ℂ) * cis (p.w*Real.log (1/h)) * commutator p p (1/h) a b e x y -
    ((b:ℂ)-a) * (jetSum p n (tilt (-I) e) h (x/(h*y)) y -
      jetSum p n (tilt I e) h (x/(h*y)) y)/↑(h*y)

def physical (p : End) (n : ℕ) (a b e h : ℝ) :=
  ∫ y in Ioi (0:ℝ), ∫ x in (0:ℝ)..h*y, subtracted p n a b e h x y

def result (p : End) (n : ℕ) (a b e h : ℝ) :=
  ((b:ℂ)-a) * (value p n (tilt (-I) e) h - value p n (tilt I e) h)

theorem physical_eval (p : End) (n : ℕ) (a b : ℝ) {e h : ℝ} (he : 0 < e) (hh : 0 < h) :
    physical p n a b e h = result p n a b e h := by
  obtain ⟨h₁,v₁⟩ := rest_integral p n (show 0 < (tilt (-I) e).re by simpa [tilt]) hh.le
  obtain ⟨h₂,v₂⟩ := rest_integral p n (show 0 < (tilt I e).re by simpa [tilt]) hh.le
  let f := fun u => ((b:ℂ)-a) * (rest p n (tilt (-I) e) h u - rest p n (tilt I e) h u)
  have hi : Integrable f planeMeasure := (h₁.sub h₂).const_mul _
  have eq : result p n a b e h = ∫ t, f t ∂planeMeasure := by
    unfold f result
    rw [integral_const_mul,integral_sub h₁ h₂,v₁,v₂]
  rw [eq,planeMeasure,integral_prod_symm _ hi]
  unfold physical
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have p₀ := mul_pos hh (mem_Ioi.mp hy)
  have s := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun x => subtracted p n a b e h x y) p₀.ne'
  rw [mul_zero,mul_one] at s
  rw [← smul_inv_smul₀ p₀.ne' (∫ x in (0:ℝ)..h*y, subtracted p n a b e h x y),←s,
    Complex.real_smul,intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
  unfold interval
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have c := commutator_eq p a b e hh hv.1 hv.2 hy
  simp only [f,rest,subtracted,show h*y*v=h*v*y by ring_nf,
    show h*v*y/(h*y)=v by rw [mul_right_comm,mul_div_cancel_left₀ _ p₀.ne']]
  have nn := ofReal_ne_zero.mpr p₀.ne'
  linear_combination (norm := (field_simp; ring_nf)) c

/-- For each subtraction order, take the Abel limit first, then h→0⁺.
After including the external clock phase and multiplying by h^(3/2),
the remainder is O(h^(n+5)). -/
theorem no_clock (p : End) (n : ℕ) (a b : ℝ) :
    (∀ h : ℝ, 0 < h → Tendsto (fun e => physical p n a b e h)
      (𝓝[>] 0) (𝓝 (result p n a b 0 h))) ∧
    (fun h => result p n a b 0 h) =O[𝓝[>] (0:ℝ)] fun h => h^(n+5) := by
  constructor
  · intro h hh
    have k (z : ℂ) (hz : z ≠ 0) :
        Tendsto (fun e => value p n (tilt z e) h) (𝓝[>] 0) (𝓝 (value p n (tilt z 0) h)) := by
      apply (value_cont p n h (show tilt z 0 ≠ 0 by simpa [tilt])).tendsto.comp
      exact (((continuous_ofReal.add continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds)
    apply (((k (-I) (neg_ne_zero.mpr I_ne_zero)).sub (k I I_ne_zero)).const_mul
      ((b:ℂ)-a)).congr'
    filter_upwards [self_mem_nhdsWithin] with e he using (physical_eval p n a b he hh).symm
  · exact ((value_bound p n (tilt (-I) 0)).sub (value_bound p n (tilt I 0))).const_mul_left _

end Clock.InIn.Ordered
