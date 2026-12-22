module
public import Clock.SharedWave
public import Clock.CollapsedEndpoints

/-! Appendix A. Both diagonal and both off-diagonal powers of the
late-time Wightman kernel in a collapsed pair channel. The input is the
projected exchange, with the ordered commutator removed as in InIn.inin.
The momentum factors are for the equal-leg hard vertices of that limit.
The finite expressions do not compare λ and μ. -/
open Complex Filter
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Clock.AppendixA
open InIn

def legs (α Λ k₁ k₂ k₃ k₄ : ℝ) :=
  (α/Λ^2)^2 * (Bulk.extNorm k₁).re * (Bulk.extNorm k₂).re *
    (Bulk.extNorm k₃).re * (Bulk.extNorm k₄).re * ((k₁+k₂)*(k₃+k₄))^(3/2:ℝ)

/-- The two factors of the soft momentum at the separate hard vertices. -/
def mixedPower (m K L ks : ℝ) :=
  (↑(ks/K):ℂ)^ix m * (↑(ks/L):ℂ)^ix m

/-- The two mixing weights at each hard vertex are determined by
the signed hard graphs before the final exchange integral is evaluated. -/
def integral (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) : Reg := fun e a =>
  let K := k₁+k₂
  let L := k₃+k₄
  ↑(legs α Λ k₁ k₂ k₃ k₄) * exchangeFromGraphs α c l m |Real.log (L/K)|
    (mixedPower m K L ks) e a

/-- (A.7), with the thermal denominator. -/
def prefactor (α Λ m k₁ k₂ k₃ k₄ : ℝ) :=
  α^2 * ((k₁+k₂)*(k₃+k₄))^(3/2:ℝ) /
    (32*m*Λ^4*(k₁*k₂*k₃*k₄)^3 * (1-Real.exp (-2*Real.pi*m)))

def vertex (c l y : ℝ) : ℂ :=
  c * (1 + 2*(1-(c:ℂ))*(l:ℂ)^2 / (Δ y * (Δ y-ix l)))

def opposite (l m : ℝ) := Real.exp (Real.pi*(l-m)) + Real.exp (-(Real.pi*(l+m)))
def same (m : ℝ) := 1 - Real.exp (-2*Real.pi*m)

/-- (A.23). The sine terms reverse signs between the two frequencies. -/
def localSignal (N c l m R : ℝ) :=
  2*N * (normSq (vertex c l (-m) * J (l-m)) *
    (opposite l m * Real.cos ((l-m)*Real.log R) - same m * Real.sin ((l-m)*|Real.log R|)) +
    normSq (vertex c l m * J (l+m)) *
    (opposite l m * Real.cos ((l+m)*Real.log R) + same m * Real.sin ((l+m)*|Real.log R|)))

/-- (A.24). Keep the full complex interference phase. -/
def nonlocalSignal (N c l m R X : ℝ) :=
  4*N * (((opposite l m:ℂ) + I * same m) * vertex c l m *
    conj (vertex c l (-m)) * cross l m * (X:ℂ)^ix m).re * Real.cos (l*Real.log R)

def signal (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) :=
  let N := prefactor α Λ m k₁ k₂ k₃ k₄
  let K := k₁+k₂
  let L := k₃+k₄
  localSignal N c l m (L/K) + nonlocalSignal N c l m (L/K) (ks^2/(K*L))

lemma same_eq (m : ℝ) : same m = 1 - decay m^2 := by
  rw [same,decay,pow_two,← Real.exp_add]
  congr 2
  ring

lemma same_pos {m : ℝ} (hm : 0 < m) : 0 < same m := by
  rw [same,sub_pos,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hm

lemma vertex_eq (c l y : ℝ) : vertex c l y = V (↑(1-c:ℝ)) (ix l) (Δ y) := by
  rw [vertex,V,phase_sq]
  push_cast
  ring

lemma normalization (α Λ m k₁ k₂ k₃ k₄ : ℝ) (hΛ : 0 < Λ) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) :
    legs α Λ k₁ k₂ k₃ k₄ * BD.thermal m = prefactor α Λ m k₁ k₂ k₃ k₄ := by
  have hp := same_pos hm
  simp only [legs, (Paper.external_factor _).1, BD.thermal, prefactor, ← same_eq, show 1 - Real.exp (-2*Real.pi*m) = same m from rfl]
  field_simp
  ring

lemma mixedPower_eq (m K L ks : ℝ) (hk : 0 < K) (hj : 0 < L) (hs : 0 < ks) :
    mixedPower m K L ks = (↑(ks^2/(K*L)):ℂ)^ix m := by
  rw [mixedPower,← mul_cpow_ofReal_nonneg (div_pos hs hk).le (div_pos hs hj).le,
    ← ofReal_mul,div_mul_div_comm,← pow_two]

private lemma cos_abs (w x : ℝ) : Real.cos (w*|x|) = Real.cos (w*x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,mul_neg,Real.cos_neg]

lemma assemble (N c l m R X : ℝ) :
    N * clockSum l m |Real.log R| ((X:ℂ)^ix m) (V (↑(1-c:ℝ)) (ix l) (Δ (-m)))
      (V (↑(1-c:ℝ)) (ix l) (Δ m)) =
    localSignal N c l m R + nonlocalSignal N c l m R X := by
  rw [← vertex_eq,← vertex_eq,clockSum,summed,localSignal,nonlocalSignal,same_eq]
  rw [show opposite l m = E l m from rfl,cos_abs,cos_abs,cos_abs]
  rw [show ∀ z a b y : ℂ, z*a*b*y*((X:ℂ)^ix m) = z*(a*b*(y*(X:ℂ)^ix m)) by
    intros;ring]
  simp only [mul_re,add_re,ofReal_re,ofReal_im,mul_im,add_im,I_re,I_im]
  ring

/-- The complete finite-parameter real signal in the projected sector,
including μ = λ. -/
theorem finite (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ)
    (_hl : 0 < l) (hm : 0 < m) (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (hs : 0 < ks) :
    Evaluates (integral α Λ c l m k₁ k₂ k₃ k₄ ks)
      (↑(signal α Λ c l m k₁ k₂ k₃ k₄ ks) : ℂ) := by
  unfold integral
  simp only [exchangeFromGraphs_eq α c l m _ _ ha hm,signal,← assemble,← normalization α Λ m k₁ k₂ k₃ k₄ hΛ hm h₁ h₂ h₃ h₄,
    mixedPower_eq m _ _ ks (add_pos h₁ h₂) (add_pos h₃ h₄) hs,ofReal_mul,mul_assoc]
  exact (BD.exchangeSK_eval α (1-c) l m _ _ ha hm).scale _

/-- Complex coefficients with the normalization included. The two local
basis waves use the orientation in which the energy ratio is at least one. -/
def minus (N c l m : ℝ) :=
  ↑(2*N) * coeff l m * (normSq (vertex c l (-m) * J (l-m)):ℂ)

def plus (N c l m : ℝ) :=
  ↑(2*N) * conj (coeff l m) * (normSq (vertex c l m * J (l+m)):ℂ)

def mixed (N c l m : ℝ) :=
  ↑(2*N) * coeff l m * vertex c l m * conj (vertex c l (-m)) * cross l m

lemma local_components (N c l m R : ℝ) :
    localSignal N c l m R =
      (minus N c l m * cis ((l-m)*|Real.log R|)).re +
      (plus N c l m * cis ((l+m)*|Real.log R|)).re := by
  simp only [localSignal,minus,plus,coeff,same_eq,show opposite l m = E l m from rfl,
    mul_re,add_re,ofReal_re,ofReal_im,mul_im,add_im,I_re,I_im,conj_re,conj_im,cis,cos_abs]
  ring

lemma nonlocal_components (N c l m R X : ℝ) (hX : 0 < X) :
    nonlocalSignal N c l m R X =
      (mixed N c l m * (X:ℂ)^ix m * cis (l*Real.log R)).re +
      (conj (mixed N c l m) * (X:ℂ)^(-ix m) * cis (l*Real.log R)).re := by
  have h : (X:ℂ)^(-ix m) = conj ((X:ℂ)^ix m) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hX.ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hX.ne'),← exp_conj,← ofReal_log hX.le]
    simp [ix]
  have e (z : ℂ) (θ : ℝ) :
      (z*cis θ).re + (conj z*cis θ).re = 2*z.re*Real.cos θ := by simp [cis];ring
  rw [h,← map_mul,e,mixed,nonlocalSignal,same_eq,show opposite l m = E l m from rfl,← coeff,
    mul_assoc (↑(2*N):ℂ),mul_assoc (↑(2*N):ℂ),mul_assoc (↑(2*N):ℂ),mul_assoc (↑(2*N):ℂ),
    mul_re (↑(2*N):ℂ),ofReal_re,ofReal_im]
  ring

/-- Exact arithmetic of the four amplitudes on either side of resonance,
including zeros. Each mixed amplitude equals the geometric mean. -/
theorem geometric (N c l m : ℝ) (hm : 0 < m) :
    ‖conj (mixed N c l m)‖ = ‖mixed N c l m‖ ∧
    ‖mixed N c l m‖ = Real.sqrt (‖minus N c l m‖ * ‖plus N c l m‖) := by
  refine ⟨norm_conj _,?_⟩
  have h : ‖mixed N c l m‖ ^ 2 = ‖minus N c l m‖ * ‖plus N c l m‖ := by
    rw [← normSq_eq_norm_sq]
    simp only [mixed,normSq_mul,normSq_conj,cross_norm l m hm]
    have k (z : ℂ) : ‖(normSq z:ℂ)‖ = normSq z := by
      rw [norm_real,Real.norm_of_nonneg (normSq_nonneg _)]
    simp only [minus,plus,norm_mul,norm_conj,k]
    simp only [normSq_eq_norm_sq,norm_mul]
    ring
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

private lemma vertex_plus_limit (c l m : ℝ) (hm : 0 < m) (hl : m < l) :
    ∃ z : ℂ, Tendsto (fun n : ℝ => vertex c (n*l) (n*m)) atTop (𝓝 z) := by
  let d := fun x : ℝ => (3:ℂ)/2*x + ix m
  let v := fun x : ℝ => (c:ℂ)*(1 + 2*(1-(c:ℂ))*(l:ℂ)^2/(d x*(d x-ix l)))
  have h₁ : d 0 ≠ 0 := by
    intro e
    have g := congrArg im e
    simp [d,ix,hm.ne'] at g
  have h₂ : d 0 - ix l ≠ 0 := by
    intro e
    have g := congrArg im e
    simp [d,ix] at g
    linarith
  have hd : Continuous d := by unfold d; fun_prop
  have hv : ContinuousAt v 0 := by unfold v; fun_prop (disch := exact mul_ne_zero h₁ h₂)
  refine ⟨v 0,(hv.tendsto.comp tendsto_inv_atTop_zero).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' := ofReal_ne_zero.mpr hn.ne'
  have e : Δ (n*m) = n*d n⁻¹ := by
    simp only [Δ,d,ix,ofReal_inv,ofReal_mul]
    field_simp
  rw [Function.comp_apply,vertex,e,ofReal_mul,show ix (n*l) = n*ix l by simp [ix,mul_assoc],
    ← mul_sub,show (n:ℂ)*d n⁻¹*(n*(d n⁻¹-ix l)) = (n:ℂ)^2*(d n⁻¹*(d n⁻¹-ix l)) by ring,
    mul_pow,← mul_assoc, mul_comm _ ((n:ℂ)^2), mul_assoc ((n:ℂ)^2),
    mul_div_mul_left _ _ (pow_ne_zero 2 hn')]

private lemma same_limit {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n : ℝ => same (n*m)) atTop (𝓝 1) := by
  simp only [same_eq]
  simpa using ((BD.damp hm).const_sub 1)

private lemma opposite_limits (l m : ℝ) (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => E (n*l) (n*m) * normSq (J (n*l-n*m))) atTop (𝓝 (Real.pi/8)) ∧
    Tendsto (fun n : ℝ => E (n*l) (n*m) * normSq (J (n*l+n*m))) atTop (𝓝 0) := by
  have a := (BD.damp (hm.trans hl)).const_add 1
  have p := (BD.damp hm).mul a
  have down := a.mul (scaled_limit.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hl)))
  have up := p.mul (scaled_limit.comp (tendsto_id.atTop_mul_const (add_pos (hm.trans hl) hm)))
  norm_num at down up
  constructor
  · apply down.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [Function.comp_apply,mul_sub] using ((weights (n*l) (n*m) (mul_pos hn hm)).1).symm
  · apply up.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [Function.comp_apply,mul_add] using ((weights (n*l) (n*m) (mul_pos hn hm)).2.1).symm

private lemma J_zero {w : ℝ} (hw : 0 < w) :
    Tendsto (fun n : ℝ => normSq (J (n*w))) atTop (𝓝 0) := by
  have p := tendsto_id.atTop_mul_const hw (l := atTop)
  have h := (decay_zero.comp p).mul (scaled_limit.comp p)
  rw [zero_mul] at h
  exact h.congr fun n => (unscale _).symm

private lemma weighted (l m w : ℝ) :
    coeff l m * (normSq (J w) : ℂ) =
      ↑(E l m * normSq (J w)) + I * ↑(same m * normSq (J w)) := by
  rw [coeff,same_eq,ofReal_mul,ofReal_mul]
  ring

private lemma weighted_limits (l m : ℝ) (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => coeff (n*l) (n*m) * (normSq (J (n*l-n*m)):ℂ))
      atTop (𝓝 (↑(Real.pi/8:ℝ):ℂ)) ∧
    Tendsto (fun n : ℝ => conj (coeff (n*l) (n*m)) * (normSq (J (n*l+n*m)):ℂ))
      atTop (𝓝 0) := by
  obtain ⟨u,v⟩ := opposite_limits l m hm hl
  have q := u.ofReal.add (((same_limit hm).mul (J_zero (sub_pos.mpr hl))).ofReal.const_mul I)
  have r := v.ofReal.add (((same_limit hm).mul
    (J_zero (add_pos (hm.trans hl) hm))).ofReal.const_mul I)
  rw [mul_zero,ofReal_zero,mul_zero,add_zero] at q
  rw [mul_zero,ofReal_zero,mul_zero,add_zero] at r
  constructor
  · apply q.congr
    intro n
    rw [weighted,mul_sub]
  · have h : Tendsto (fun n : ℝ => conj (↑(E (n*l) (n*m)*normSq (J (n*l+n*m))) +
        I * ↑(same (n*m) * normSq (J (n*(l+m)))) : ℂ)) atTop (𝓝 (conj (0:ℂ))) :=
      continuous_star.continuousAt.tendsto.comp r
    rw [map_zero] at h
    apply h.congr
    intro n
    rw [mul_add,← weighted,map_mul,conj_ofReal]

/-- Scale out the common leading order of the prefactor. The upper-frequency
local term and both nonlocal terms disappear even before taking real parts. -/
theorem component_limits (c l m : ℝ) (hm : 0 < m) (hl : m < l) (N : ℝ → ℝ) {b : ℝ}
    (hn : Tendsto (fun n => n*N n) atTop (𝓝 b)) :
    Tendsto (fun n : ℝ => (n:ℂ)*minus (N n) c (n*l) (n*m)) atTop
      (𝓝 (↑(b*(Real.pi/4)*amplitude (1-c) l m ^ 2:ℝ):ℂ)) ∧
    Tendsto (fun n : ℝ => (n:ℂ)*plus (N n) c (n*l) (n*m)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℝ => (n:ℂ)*mixed (N n) c (n*l) (n*m)) atTop (𝓝 0) := by
  obtain ⟨wm,wp⟩ := weighted_limits l m hm hl
  obtain ⟨z,hz⟩ := vertex_plus_limit c l m hm hl
  have vm := continuous_normSq.continuousAt.tendsto.comp (vertexLimit (1-c) l m hm hl)
  have vp := continuous_normSq.continuousAt.tendsto.comp hz
  have down : Tendsto (fun n : ℝ => (n:ℂ)*minus (N n) c (n*l) (n*m)) atTop
      (𝓝 (↑(b*(Real.pi/4)*amplitude (1-c) l m ^ 2:ℝ):ℂ)) := by
    have h := (((hn.ofReal.const_mul 2).mul wm).mul vm.ofReal)
    rw [normSq_ofReal,← pow_two,show 2*(b:ℂ)*↑(Real.pi/8:ℝ)*↑(amplitude (1-c) l m ^ 2) =
      (↑(b*(Real.pi/4)*amplitude (1-c) l m ^ 2:ℝ):ℂ) by push_cast;ring] at h
    apply h.congr
    intro n
    simp only [minus,vertex_eq,normSq_mul,Function.comp_apply,ofReal_mul,ofReal_ofNat]
    ring
  have up : Tendsto (fun n : ℝ => (n:ℂ)*plus (N n) c (n*l) (n*m)) atTop (𝓝 0) := by
    have h := (((hn.ofReal.const_mul 2).mul wp).mul vp.ofReal)
    rw [mul_zero,zero_mul] at h
    apply h.congr
    intro n
    simp only [plus,normSq_mul,Function.comp_apply,ofReal_mul,ofReal_ofNat]
    ring
  refine ⟨down,up,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (down.norm.mul up.norm)
  rw [norm_zero,mul_zero,Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hp
  dsimp only [Function.comp_apply]
  have e := (geometric (n*N n) c (n*l) (n*m) (mul_pos hp hm)).2.symm
  simp only [mixed,minus,plus,ofReal_mul,ofReal_ofNat,mul_assoc,mul_left_comm,mul_comm] at e ⊢
  exact e

private lemma read_component {F P : Wave} {b : ℝ}
    (h : Tendsto (fun n : ℝ => (n:ℂ)*F n) atTop (𝓝 (b:ℂ)))
    (hu : ∀ n, ‖P n‖ = 1) :
    Tendsto (fun n => n * (F n*P n).re - b*(P n).re) atTop (𝓝 0) := by
  have e : Tendsto (fun n : ℝ => ((n:ℂ)*F n-b)*P n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have g := h.sub_const (b:ℂ)
    rw [sub_self] at g
    apply (tendsto_zero_iff_norm_tendsto_zero.mp g).congr
    intro n
    rw [norm_mul,hu,mul_one]
  have r := continuous_re.continuousAt.tendsto.comp e
  rw [zero_re] at r
  apply r.congr
  intro n
  simp [sub_mul,mul_assoc]

private lemma norm_cis (x : ℝ) : ‖cis x‖ = 1 := by
  have e : cis x = exp (ix x) := by apply Complex.ext <;> simp [cis,ix,exp_re,exp_im]
  simp [e,ix,Complex.norm_exp]

lemma prefactor_limit (α Λ m k₁ k₂ k₃ k₄ : ℝ) (hΛ : 0 < Λ) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) :
    Tendsto (fun n : ℝ => n * prefactor α Λ (n*m) k₁ k₂ k₃ k₄) atTop
      (𝓝 (Paper.collapsedNorm α Λ m k₁ k₂ k₃ k₄ * (4/Real.pi))) := by
  let C := Paper.collapsedNorm α Λ m k₁ k₂ k₃ k₄
  have h := (tendsto_const_nhds (x:=C*(4/Real.pi))).div (same_limit hm) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [C,Pi.div_apply]
  rw [Paper.collapsed_norm _ _ _ _ _ _ _ hΛ hm h₁ h₂ h₃ h₄,prefactor,← show
    same (n*m) = 1 - Real.exp (-2*Real.pi*(n*m)) from rfl]
  have p := same_pos (mul_pos hn hm)
  field_simp [Real.pi_ne_zero]
  ring

/-- All four waves enter this limit. No division by a cosine or a vertex is
needed. Only this asymptotic comparison assumes λ > μ. -/
theorem leading (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) (hΛ : 0 < Λ) (hm : 0 < m) (hl : m < l)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) :
    Tendsto (fun n : ℝ => n * (signal α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ ks -
      TeX.collapsedWave α Λ c (n*l) (n*m) (k₁+k₂) (k₃+k₄) (k₁*k₂*k₃*k₄))) atTop (𝓝 0) := by
  let N := fun n : ℝ => prefactor α Λ (n*m) k₁ k₂ k₃ k₄
  let R := (k₃+k₄)/(k₁+k₂)
  let X := ks^2/((k₁+k₂)*(k₃+k₄))
  have hX : 0 < X := by unfold X; positivity
  obtain ⟨hd,hu,hz⟩ := component_limits c l m hm hl N
    (prefactor_limit α Λ m k₁ k₂ k₃ k₄ hΛ hm h₁ h₂ h₃ h₄)
  have hz' : Tendsto (fun n : ℝ => conj ((n:ℂ)*mixed (N n) c (n*l) (n*m))) atTop (𝓝 (conj (0:ℂ))) :=
    continuous_star.continuousAt.tendsto.comp hz
  simp only [map_mul,conj_ofReal,map_zero] at hz'
  have d := read_component (P:=fun n => cis ((n*l-n*m)*|Real.log R|)) hd (fun _ => norm_cis _)
  have u := read_component (b:=0) (P:=fun n => cis ((n*l+n*m)*|Real.log R|))
    (by rw [ofReal_zero]; exact hu) (fun _ => norm_cis _)
  have z := read_component (b:=0) (P:=fun n => (X:ℂ)^ix (n*m)*cis (n*l*Real.log R))
    (by rw [ofReal_zero]; exact hz) (fun _ => by
      simp [norm_cis,norm_cpow_eq_rpow_re_of_pos hX,ix])
  have z' := read_component (b:=0) (P:=fun n => (X:ℂ)^(-ix (n*m))*cis (n*l*Real.log R))
    (by rw [ofReal_zero]; exact hz') (fun _ => by
      simp [norm_cis,norm_cpow_eq_rpow_re_of_pos hX,ix])
  have h := (d.add u).add (z.add z')
  simp only [add_zero,zero_mul,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold N R X
  unfold X at hX
  simp only [signal,local_components,nonlocal_components _ _ _ _ _ _ hX,
    Paper.match_collapsed _ _ _ _ _ _ _ _ _ hn hm hl,
    Paper.collapsed_norm _ _ _ _ _ _ _ hΛ hm h₁ h₂ h₃ h₄,
    show ∀ a : ℝ, (cis a).re = Real.cos a from fun _ => rfl,cos_abs,
    mul_assoc (mixed _ _ _ _),mul_assoc (conj (mixed _ _ _ _))]
  field_simp [Real.pi_ne_zero]
  ring

end Clock.AppendixA
