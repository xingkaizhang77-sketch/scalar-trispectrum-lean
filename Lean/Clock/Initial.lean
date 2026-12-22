module
public import Clock.Vacuum
public import Clock.HardTailFuture
/-! Homogeneous data at the initial time. Both SK branches involve the
same difference of external legs, taken before the future limit. -/
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

def source (l r : ℝ) : Wave :=
  phaseSource l r (-1) (by norm_num) - phaseSource l r 1 (by norm_num)

def integrand (l r : ℝ) (u : Wave) : Wave := density u (source l r)
def C (l r : ℝ) (u : Wave) (a b : ℝ) := ∫ x in a..b, integrand l r u x

private lemma phaseContinuous (l r : ℝ) (s : ℂ) (hs : s^2 = 1) :
    Bulk.Reg (phaseSource l r s hs) :=
  ccharge ((⟨-1,-1,by norm_num,by norm_num⟩ : Cutoffs).window l 1) (external r s hs)

variable (l p q : ℝ) {r m : ℝ} (L : Kernel r (Δ m)) (c : Cutoffs)

theorem plus_data :
    let A := plus l p q L c
    A.G.f c.a = L.v c.a * C l r L.u c.a c.b ∧
    A.G.v c.a = L.dv c.a * C l r L.u c.a c.b := by
  have i (s : ℂ) (hs : s^2 = 1) :=
    ((density_cont L.hu (phaseContinuous l r s hs)).mono
      (negInterval c.ha c.hb)).intervalIntegrable (μ := volume)
  have d : integrand l r L.u = fun x => density L.u (phaseSource l r (-1) (by norm_num)) x -
      density L.u (phaseSource l r 1 (by norm_num)) x := by
    ext x : 1
    simp only [integrand,density,source,Pi.sub_apply,mul_sub,sub_div]
  rw [C,d,intervalIntegral.integral_sub (i _ _) (i _ _)]
  simp only [plus,Sample.G,Sample.U,bare,Window.solve,forward,combine,left,right,
    intervalIntegral.integral_same,Cutoffs.window,charge,phaseSource,external]
  constructor <;> ring

theorem minus_data :
    let B := minus l p q L c
    B.G.f c.a = L.u c.a * C l r L.v c.a c.b ∧
    B.G.v c.a = L.du c.a * C l r L.v c.a c.b := by
  have i (s : ℂ) (hs : s^2 = 1) :=
    ((density_cont L.hv (phaseContinuous l r s hs)).mono
      (negInterval c.ha c.hb)).intervalIntegrable (μ := volume)
  have d : integrand l r L.v = fun x => density L.v (phaseSource l r (-1) (by norm_num)) x -
      density L.v (phaseSource l r 1 (by norm_num)) x := by
    ext x : 1
    simp only [integrand,density,source,Pi.sub_apply,mul_sub,sub_div]
  rw [C,d,intervalIntegral.integral_sub (i _ _) (i _ _)]
  simp only [minus,Sample.G,Sample.U,bare,Window.solve,backward,combine,left,right,
    intervalIntegral.integral_same,Cutoffs.window,charge,phaseSource,external]
  simp only [density,neg_mul,neg_div,intervalIntegral.integral_neg]
  constructor <;> ring

/-- Signed homogeneous wave in the concomitant, without its coefficient. -/
def edge (m : ℝ) (s : ℂ) (j : ℕ) (u v : Wave) (x : ℝ) :=
  power (Δ m) x * (s*x)^j * plane p s (extNorm p) x * plane q s (extNorm q) x *
    (u x * (Δ m + ↑j - I*((p:ℂ)+q)*(s*x)) - x*v x) / (x:ℂ)^3

theorem initialMoment_eq (j : ℕ) :
    initialMoment l p q L c j =
      edge p q m (-1) j L.v L.dv c.a * C l r L.u c.a c.b -
      edge p q m 1 j L.u L.du c.a * C l r L.v c.a c.b := by
  obtain ⟨a,b⟩ := plus_data l p q L c
  obtain ⟨d,e⟩ := minus_data l p q L c
  unfold initialMoment Sample.concomitant
  rw [a,b,d,e]
  simp only [edge,Sample.weight,Sample.logSlope,Sample.E,Sample.F,plus,minus,Cutoffs.window]
  ring

private lemma phase_norm (l x : ℝ) (hx : x < 0) : ‖power (ix l) x‖ = 1 := by
  rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx)]
  simp [ix]

private lemma source_norm (l r x : ℝ) (hx : x < 0) :
    ‖source l r x‖ =
      ‖(external r (-1) (by norm_num)).f x - (external r 1 (by norm_num)).f x‖ := by
  simp only [source,phaseSource,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    ← mul_sub,norm_mul,norm_neg,norm_I,phase_norm l x hx,one_mul]

theorem near_zero (l r : ℝ) : quad (source l r) := by
  have h := ((light_jet r (-1) (extNorm r) (by norm_num)).value).sub
    (light_jet r 1 (extNorm r) (by norm_num)).value
  obtain ⟨K,hK⟩ := h.bound
  apply IsBigO.of_bound K
  filter_upwards [self_mem_nhdsWithin,hK] with x hx hk
  rw [source_norm _ _ _ hx]
  simpa only [external,sub_sub_sub_cancel_right] using hk

theorem near_past (l r : ℝ) : pastBound (fun x : ℝ => source l r x / x) := by
  have h := (light_incoming r (-1) (extNorm r) (by norm_num)).1.sub
    (light_incoming r 1 (extNorm r) (by norm_num)).1
  obtain ⟨K,hK⟩ := h.bound
  apply IsBigO.of_bound K
  filter_upwards [eventually_lt_atBot 0,hK] with x hx hk
  rw [norm_div,source_norm _ _ _ hx]
  simpa only [external,← sub_div,norm_div,ofReal_neg,ofReal_one] using hk

variable {u du : Wave}

theorem integrand_cont (hu : Free r (Δ m) u du) : Bulk.Reg (integrand l r u) :=
  density_cont hu ((phaseContinuous l r (-1) (by norm_num)).sub (phaseContinuous l r 1 (by norm_num)))

theorem past_estimate {s : ℝ} (bd : BDData r s u du) :
    integrand l r u =O[atBot] (fun x : ℝ => (x^2)⁻¹) := by
  have sq : (fun x : ℝ => ((x:ℂ)^2)⁻¹) =O[atBot] (fun x : ℝ => (x^2)⁻¹) := by
    apply IsBigO.of_bound 1
    exact .of_forall fun x => by simp
  have h := (bd.incoming.1.mul (near_past l r)).mul sq
  simp only [one_mul] at h
  apply h.congr_left
  intro x
  simp only [integrand,density]
  ring

theorem future_estimate (hu : Free r (Δ m) u du) (hm : m ≠ 0) :
    integrand l r u =O[future] (fun x : ℝ => (-x)^(-(1:ℝ)/2)) := by
  obtain ⟨A,hA,ha⟩ := (free_control hu hm (-1)).1
  obtain ⟨B,hb⟩ := (near_zero l r).bound
  apply IsBigO.of_bound (A*B)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (-1:ℝ)<0 by norm_num)),hb] with x hx hp hB
  have hx' := mem_Iio.mp hx
  have xp := neg_pos.mpr hx'
  rw [integrand,density,norm_div,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg hx']
  apply (div_le_div_of_nonneg_right (mul_le_mul (ha _ (le_of_lt hp) hx') hB
    (norm_nonneg _) (by positivity)) (by positivity : 0 ≤ (-x)^4)).trans
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos xp _),Real.sqrt_eq_rpow,← Real.rpow_natCast_mul xp.le,
    show x^2=(-x)^2 by ring,div_le_iff₀ (by positivity : 0 < (-x)^4),
    show (-x)^4=(-x)^2*(-x)^2 by ring]
  have e : (-x)^((↑(3:ℕ):ℝ)*(1/2)) = (-x)^(-(1:ℝ)/2)*(-x)^2 := by
    rw [← Real.rpow_natCast (n := 2),← Real.rpow_add xp]
    norm_num
  rw [e]
  exact le_of_eq (by ring)

end Clock.Bulk.SK.Initial
