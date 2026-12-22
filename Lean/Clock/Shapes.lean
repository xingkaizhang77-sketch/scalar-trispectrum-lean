module
public import Clock.AppendixA
public import Clock.ExternalLimit
public import Clock.Normalize

/-! Curvature shapes and the amplitudes of the mass scans. At leading
soft order use the sum of hard energies in the external-soft shape.
The exact total-energy normalization is also given separately. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock
open InIn

def curvatureShape (v prodK kT : ℝ) (F : Reg) : Reg := fun e a =>
  ↑(shape4 v prodK kT (F e a).re)

lemma shape_eval {F : Reg} {x : ℝ} (h : Evaluates F (x:ℂ)) (v prodK kT : ℝ) :
    Evaluates (curvatureShape v prodK kT F) (shape4 v prodK kT x) :=
  h.map (fun z => ↑(shape4 v prodK kT z.re)) (by unfold shape4;fun_prop)

lemma shape_factor (v prodK kT x : ℝ) (hv : 0 < v) (hp : 0 < prodK) (ht : 0 < kT) :
    shape4 v prodK kT x = 64*v^2*prodK^3/kT^3*x := by
  unfold shape4
  field_simp [Real.pi_ne_zero]
  ring

variable {α Λ c l m k₁ k₂ k₃ k₄ ks k q r t u : ℝ}

namespace Paper.AppendixB

def tOsc (α Λ c l m j r t u : ℝ) :=
  16*l^2*(α/Λ)^2*r*t*u*‖coef c l m j r t u‖

def component (α Λ c l m j r t u P : ℝ) :=
  tOsc α Λ c l m j r t u * P^(-(3/2:ℝ)) *
    Real.cos ((l-j)*Real.log P - (coef c l m j r t u).arg)

def shapeSignal (α Λ c l m r t u P : ℝ) :=
  component α Λ c l m m r t u P + component α Λ c l m (-m) r t u P

lemma shape_signal (hΛ : 0 < Λ) (hl : 0 < l) (h₁ : 0 < k₁) (h₂ : 0 < k₂)
    (h₃ : 0 < k₃) (h₄ : 0 < k₄) :
    let K := k₁+k₂+k₃
    shape4 (l*Λ) (k₁*k₂*k₃*k₄) K (signal α Λ c l m k₁ k₂ k₃ k₄) =
      shapeSignal α Λ c l m (k₁/K) (k₂/K) (k₃/K) (K/k₄) := by
  intro K
  have hp : 0 < K := by unfold K;positivity
  rw [shape_factor _ _ _ _ (mul_pos hl hΛ) (by positivity) hp]
  simp only [shapeSignal,component,tOsc,signal,AppendixC.oscillatory,sub_neg_eq_add]
  unfold K at hp ⊢
  field_simp
  ring

theorem curvature (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (ar : 2*(k₁/(k₁+k₂+k₃)) < 1) (at' : 2*(k₂/(k₁+k₂+k₃)) < 1)
    (au : 2*(k₃/(k₁+k₂+k₃)) < 1) :
    let K := k₁+k₂+k₃
    Evaluates (curvatureShape (l*Λ) (k₁*k₂*k₃*k₄) K (kernels α Λ c l m k₁ k₂ k₃ k₄))
      (shapeSignal α Λ c l m (k₁/K) (k₂/K) (k₃/K) (K/k₄)) := by
  intro K
  rw [← shape_signal hΛ hl h₁ h₂ h₃ h₄]
  exact shape_eval (finite ha hΛ hl hm h₁ h₂ h₃ h₄ ar at' au) _ _ _

/-- The factor due to retaining k₄ in kT, for the same projected
signal. This identity does not include finite-momentum corrections
to the dynamics. -/
lemma total_energy (F : Reg) {v prodK K : ℝ} (hv : 0 < v) (hp : 0 < prodK)
    (hK : 0 < K) (hq : 0 < q) (e a : ℝ) :
    let P := K/q
    curvatureShape v prodK (K+q) F e a =
      ↑((P/(1+P))^3:ℝ) * curvatureShape v prodK K F e a := by
  intro P
  unfold curvatureShape
  rw [shape_factor _ _ _ _ hv hp (add_pos hK hq),shape_factor _ _ _ _ hv hp hK,
    ← ofReal_mul]
  congr 1
  unfold P
  rw [show K/q/(1+K/q) = K/(K+q) by field_simp; ring]
  field_simp

lemma equal_ratios (hk : 0 < k) : k/(k+k+k) = 1/3 := by field_simp;ring

theorem curvature_equal (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (hk : 0 < k) (hq : 0 < q) :
    Evaluates (curvatureShape (l*Λ) (k^3*q) (3*k) (kernels α Λ c l m k k k q))
      (shapeSignal α Λ c l m (1/3) (1/3) (1/3) (3*k/q)) := by
  have h : 2*(k/(k+k+k)) < 1 := by rw [equal_ratios hk];norm_num
  simpa only [show k/(3*k)=1/3 by field_simp,show k+k+k=3*k by ring,show k*k*k=k^3 by ring]
    using curvature (c := c) ha hΛ hl hm hk hk hk hq h h h

theorem triangle_limit (α Λ c : ℝ) (hl : m < l) (hm : 0 < m)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Tendsto (fun n : ℝ => tOsc α Λ c (n*l) (n*m) (n*m) r t u / n) atTop
      (𝓝 (16*l^2*(α/Λ)^2*r*t*u *
        |Real.pi * Real.sqrt (l/m) / (l+m) * total (1-c) l m (shape l m r t u)|)) := by
  obtain ⟨_,resp,G,_⟩ := physical_coefficients 1 c l m one_ne_zero hm hl r t u hr ht hu hs ar at' au
  have b := (sum_complex one_ne_zero hm hl hs ar at' au G resp).norm.const_mul
    (16*l^2*(α/Λ)^2*r*t*u)
  rw [norm_real,Real.norm_eq_abs] at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : graphSum 1 c l m r t u n = coef c (n*l) (n*m) (n*m) r t u := graphSum_eq one_ne_zero G hn
  rw [e,norm_div,BD.turn_norm,div_one,norm_mul,norm_real,Real.norm_of_nonneg hn.le,tOsc]
  field_simp

/-- The equilateral approximation to the amplitude, with the absolute
value applied after summing all four graphs. -/
theorem tOsc_limit (α Λ c : ℝ) (hl : m < l) (hm : 0 < m) :
    Tendsto (fun n : ℝ => tOsc α Λ c (n*l) (n*m) (n*m) (1/3) (1/3) (1/3) / n) atTop
      (𝓝 (16*Real.pi*c^2*l^2/(27*(l+m))*(α/Λ)^2*Real.sqrt (l/m)*|eqBracket (1-c) l m|)) := by
  have ht : 0 < (1/3:ℝ) := by norm_num
  have hw : 2*(1/3:ℝ) < 1 := by norm_num
  convert triangle_limit α Λ c hl hm ht ht ht (by norm_num) hw hw hw using 2
  have hp := hm.trans hl
  rw [← triangle _ _ _ _ hl hm (by norm_num) hw.le hw.le hw.le,
    equilateral _ hl hm,sub_sub_cancel,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg c),
    abs_of_nonneg (by positivity : 0 ≤ Real.pi*Real.sqrt (l/m)/(l+m))]
  unfold eqBracket
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Paper.AppendixB

namespace AppendixA

def envelope (R : ℝ) := 8*R^(3/2:ℝ)/(1+R)^3
def reduced (α Λ l m : ℝ) := l^2*(α/Λ)^2/(4*m*same m)

def shapeSignal (α Λ c l m R X : ℝ) :=
  let N := reduced α Λ l m
  envelope R * (localSignal N c l m R + nonlocalSignal N c l m R X)

lemma common_power {K L : ℝ} (hk : 0 < K) (hl : 0 < L) :
    (K*L)^(3/2:ℝ)/(K+L)^3 = envelope (L/K) / 8 := by
  have hp : (K*L)^(3/2:ℝ) = K^3*(L/K)^(3/2:ℝ) := by
    rw [show K*L=K^2*(L/K) by field_simp,Real.mul_rpow (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast_mul hk.le]
    norm_num
  rw [hp,show K+L=K*(1+L/K) by field_simp,envelope]
  field_simp

lemma shape_signal (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) :
    let K := k₁+k₂
    let L := k₃+k₄
    shape4 (l*Λ) (k₁*k₂*k₃*k₄) (K+L) (signal α Λ c l m k₁ k₂ k₃ k₄ ks) =
      shapeSignal α Λ c l m (L/K) (ks^2/(K*L)) := by
  intro K L
  have hk := add_pos h₁ h₂
  have hj := add_pos h₃ h₄
  rw [shape_factor _ _ _ _ (mul_pos hl hΛ) (by positivity) (add_pos hk hj)]
  simp only [signal,shapeSignal,← assemble,← mul_assoc]
  congr 1
  have hp := same_pos hm
  unfold K L
  rw [prefactor,reduced,← show same m = 1-Real.exp (-2*Real.pi*m) from rfl,
    show envelope ((k₃+k₄)/(k₁+k₂)) = 8*(((k₁+k₂)*(k₃+k₄))^(3/2:ℝ)/
      ((k₁+k₂)+(k₃+k₄))^3) by rw [common_power hk hj];ring]
  field_simp
  ring

theorem curvature (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄) (hs : 0 < ks) :
    let K := k₁+k₂
    let L := k₃+k₄
    Evaluates (curvatureShape (l*Λ) (k₁*k₂*k₃*k₄) (K+L) (integral α Λ c l m k₁ k₂ k₃ k₄ ks))
      (shapeSignal α Λ c l m (L/K) (ks^2/(K*L))) := by
  intro K L
  rw [← shape_signal hΛ hl hm h₁ h₂ h₃ h₄]
  exact shape_eval (finite _ _ _ _ _ _ _ _ _ _ ha hΛ hl hm h₁ h₂ h₃ h₄ hs) _ _ _

def tOsc (α Λ c l m : ℝ) := ‖minus (reduced α Λ l m) c l m‖

private lemma read_wave (A : ℂ) (θ : ℝ) :
    (A * cis θ).re = ‖A‖ * Real.cos (θ + A.arg) := by
  rw [Real.cos_add,mul_sub,mul_left_comm _ _ (Real.cos _),norm_mul_cos_arg,
    mul_left_comm ‖A‖ _ (Real.sin _),norm_mul_sin_arg]
  simp [cis]
  ring

private lemma phase_shift {X : ℝ} (hx : 0 < X) (m θ : ℝ) :
    (X:ℂ)^ix m * cis θ = cis (θ + m*Real.log X) := by
  have e (x : ℝ) : cis x = exp (ix x) := by
    apply Complex.ext <;> simp [exp_re,exp_im,ix,cis]
  rw [e,e,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),← exp_add,← ofReal_log hx.le]
  congr 1
  simp only [ix,ofReal_add,ofReal_mul]
  ring

/-- All four amplitudes after removing 8R^(3/2)/(1+R)^3. The mixed
waves have equal amplitudes, with opposite internal phases. -/
theorem components (α Λ c l m R : ℝ) {X : ℝ} (hx : 0 < X) :
    let N := reduced α Λ l m
    let A := minus N c l m
    let B := plus N c l m
    let C := mixed N c l m
    shapeSignal α Λ c l m R X = envelope R *
      (tOsc α Λ c l m * Real.cos ((l-m)*|Real.log R| + A.arg) +
       ‖B‖ * Real.cos ((l+m)*|Real.log R| + B.arg) +
       (‖C‖ * Real.cos (l*Real.log R + m*Real.log X + C.arg) +
        ‖C‖ * Real.cos (l*Real.log R + (-m)*Real.log X + (conj C).arg))) := by
  intro N A B C
  unfold shapeSignal
  dsimp only
  rw [local_components,nonlocal_components _ _ _ _ _ _ hx,read_wave,read_wave,
    mul_assoc (mixed _ _ _ _),mul_assoc (conj (mixed _ _ _ _)),phase_shift hx,
    ← show ix (-m) = -ix m by simp [ix],phase_shift hx,read_wave,read_wave,norm_conj]
  rfl

/-- Fixed-ratio mass scan of the finite-mass local difference
amplitude. Its linear growth comes from the conversion to curvature. -/
theorem tOsc_limit (α Λ c : ℝ) (hl : m < l) (hm : 0 < m) :
    Tendsto (fun n : ℝ => tOsc α Λ c (n*l) (n*m) / n) atTop
      (𝓝 (Real.pi*c^2*l^2/(16*m)*(α/Λ)^2*(1-2*(1-c)*l^2/(m*(l+m)))^2)) := by
  let b := l^2*(α/Λ)^2/(4*m)
  let N := fun n => reduced α Λ l (n*m)
  have lim : Tendsto (fun n => n*N n) atTop (𝓝 b) := by
    have h := (tendsto_const_nhds (x := b)).div ((BD.damp hm).const_sub 1) (by norm_num)
    rw [sub_zero,div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply,b,N,reduced,same_eq,div_eq_mul_inv,mul_inv]
    field_simp
  have d := (component_limits c l m hm hl N lim).1.norm
  have hb : 0 ≤ b := by unfold b;positivity
  rw [norm_real,Real.norm_of_nonneg (by positivity :
      0 ≤ b*(Real.pi/4)*amplitude (1-c) l m^2),
      show b*(Real.pi/4)*amplitude (1-c) l m^2 =
        Real.pi*c^2*l^2/(16*m)*(α/Λ)^2*(1-2*(1-c)*l^2/(m*(l+m)))^2 by
          rw [amplitude,sub_sub_cancel];unfold b;field_simp;ring] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [tOsc,show reduced α Λ (n*l) (n*m)=n^2*N n by unfold N reduced;ring,
    minus,minus,show 2*(n^2*N n)=n^2*(2*N n) by ring]
  simp only [ofReal_mul,ofReal_pow,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hn.le]
  field_simp

end AppendixA
end Clock
