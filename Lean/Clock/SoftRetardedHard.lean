module
public import Clock.SoftRetardedGlobal

/-! Abel-damped hard legs in (B.5) and (C.1). Keep the common late-time
cutoff finite while taking the soft limit. -/
open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SoftRetarded

variable {p q r b e : ℝ} (l m : ℝ) (c : ℂ) {P U V T : Wave}

/-- Three free hard legs, or two with the third set equal to 1. -/
def hardWeight (l e : ℝ) (U V T : Wave) : Wave :=
  fun t => exp ((e:ℂ)*t)*power (ix l) t * (U t*V t*T t)/(t:ℂ)^4

private lemma power_bound : pastBound (fun t : ℝ => power (3/2) t/(t:ℂ)^2) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_lt_atBot (-1:ℝ)] with t ht
  have p : 0 < -t := by linarith
  rw [norm_div,power,norm_cpow_eq_rpow_re_of_pos p,norm_pow,norm_real,
    Real.norm_eq_abs,abs_of_neg (by linarith : t < 0),norm_one,one_mul,
    div_le_one (by positivity),← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

private lemma exp_bound (he : 0 < e) :
    pastBound (fun t : ℝ => (t:ℂ)*exp (↑(e/2:ℝ)*t)) := by
  apply IsBigO.of_bound (2/e)
  filter_upwards [eventually_lt_atBot 0] with t ht
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_neg ht,norm_exp,
    ← ofReal_mul,ofReal_re,norm_one,mul_one,← neg_neg (e/2*t),Real.exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),div_mul_eq_mul_div,
    le_div_iff₀ he]
  linarith [Real.add_one_le_exp (-(e/2*t))]

private lemma hard_bound (he : 0 < e) (hu : linearGrowth U)
    (hv : linearGrowth V) (ht : linearGrowth T) :
    (fun t : ℝ => hardWeight l e U V T t * power (3/2) t) =O[atBot]
      (fun t : ℝ => exp (↑(e/2:ℝ)*t)) := by
  have p : pastBound (power (ix l)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_lt_atBot 0] with t h
    rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr h)]
    simp [ix]
  have d := (((hu.2.mul hv.2).mul ht.2).mul p).mul (power_bound.mul (exp_bound he))
  have w := d.mul (isBigO_refl (fun t : ℝ => exp (↑(e/2:ℝ)*t)) atBot).norm_right
  simp only [one_mul] at w
  rw [← isBigO_norm_right]
  apply w.congr' _ EventuallyEq.rfl
  filter_upwards [eventually_lt_atBot 0] with t h
  have n := ofReal_ne_zero.mpr h.ne
  have a : exp ((e:ℂ)*t) = exp (↑(e/2:ℝ)*t)*exp (↑(e/2:ℝ)*t) := by
    rw [← exp_add,ofReal_div,ofReal_ofNat]
    congr 1
    ring
  unfold hardWeight
  rw [a]
  field_simp


theorem hard_integrable (he : 0 < e) (hb : b < 0) (hu : linearGrowth U)
    (hv : linearGrowth V) (ht : linearGrowth T) :
    IntegrableOn (fun t => hardWeight l e U V T t * power (3/2) t) (Iic b) := by
  have j : Reg (fun t => hardWeight l e U V T t * power (3/2) t) := by
    have h (z : ℂ) : Reg (power z) :=
      fun x hx => (power_deriv z x hx).continuousAt.continuousWithinAt
    have r : Reg (fun t : ℝ => exp ((e:ℂ)*t)) := ((continuous_const.mul continuous_ofReal).cexp.continuousOn)
    exact ((((r.mul (h _)).mul ((hu.1.mul hv.1).mul ht.1)).div
      (continuous_ofReal.pow 4).continuousOn (fun _ hy =>
      pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp hy).ne))).mul (h _))
  have f : IntegrableAtFilter (fun t : ℝ => exp (↑(e/2:ℝ)*t)) atBot volume :=
    ⟨Iic b,Iic_mem_atBot b,integrableOn_exp_mul_complex_Iic
      (by rw [ofReal_re];exact half_pos he) b⟩
  exact ((j.mono (Iic_subset_Iio.mpr hb)).locallyIntegrableOn measurableSet_Iic).integrableOn_of_isBigO_atBot
    (hard_bound l he hu hv ht) f

theorem hard_limit (h : linearGrowth P) (hp : reads 1 l m c (BD.g l m) P)
    (he : 0 < e) (hb : b < 0) (hu : linearGrowth U) (hv : linearGrowth V) (ht : linearGrowth T) :
    Tendsto (fun k => ∫ t in Iic b, hardWeight l e U V T t * softError l m c P k t)
      (𝓝[>] 0) (𝓝 0) :=
  (global_limit l m c h hp measurableSet_Iic (Iic_subset_Iio.mpr hb) _
    (hard_integrable l he hb hu hv ht)).2

def leg (p : ℝ) (s : ℂ) (hs : s^2=1) := (external p s hs).f

lemma leg_growth (p : ℝ) (s : ℂ) (hs : s^2=1) : linearGrowth (leg p s hs) := by
  have h (r : ℝ) (j : (r:ℂ)=s) : linearGrowth (leg p s hs) := by
    subst s
    exact ⟨(external p _ hs).cf,(light_incoming p r (extNorm p) hs).1⟩
  rcases sq_eq_one_iff.mp hs with e|e
  · exact h 1 (by simp [e])
  exact h (-1) (by simp [e])

lemma unit_growth : linearGrowth (fun _ => 1) := by
  refine ⟨continuousOn_const,?_⟩
  simpa using (tendsto_inv_atBot_zero (𝕜 := ℝ)).ofReal.isBigO_one ℝ

def branchError (l m : ℝ) (c : ℂ) (e b p q : ℝ) (P T : Wave) (s : ℂ) (hs : s^2=1)
    (k : ℝ) :=
  ∫ t in Iic b, hardWeight l e (leg p s hs) (leg q s hs) T t * softError l m c P k t

/-- The SK difference of both actual hard-vertex errors goes to zero
in the soft limit. This treats two and three external legs with arbitrary
hard momenta and positive damping, before the late-time finite part. -/
theorem outer_errors {Q : Wave} (h : linearGrowth P) (j : linearGrowth Q)
    (hp : reads 1 l m c (BD.g l m) P) (hq : reads 1 l m c (BD.g l m) Q)
    (he : 0 < e) (hb : b < 0) (p q r : ℝ) :
    Tendsto (fun k =>
      branchError l m c e b p q P (fun _ => 1) (-1) (by norm_num) k -
      branchError l m c e b p q Q (fun _ => 1) 1 (by norm_num) k) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun k =>
      branchError l m c e b p q P (leg r (-1) (by norm_num)) (-1) (by norm_num) k -
      branchError l m c e b p q Q (leg r 1 (by norm_num)) 1 (by norm_num) k) (𝓝[>] 0) (𝓝 0) := by
  have u {F : Wave} (g : linearGrowth F) := hard_limit l m c h hp he hb (leg_growth p (-1) (by norm_num)) (leg_growth q (-1) (by norm_num)) g
  have v {F : Wave} (g : linearGrowth F) := hard_limit l m c j hq he hb (leg_growth p 1 (by norm_num)) (leg_growth q 1 (by norm_num)) g
  have t := (u unit_growth).sub (v unit_growth)
  have w := (u (leg_growth r (-1) (by norm_num))).sub (v (leg_growth r 1 (by norm_num)))
  rw [sub_zero] at t w
  exact ⟨t,w⟩

end Clock.Bulk.SoftRetarded
