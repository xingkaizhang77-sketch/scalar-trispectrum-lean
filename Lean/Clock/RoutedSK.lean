module
public import Clock.Future
public import Clock.Soft
/-! The physical finite-time samples for (B.5) and (B.14), in units
k₁₂₃ = 1. K₊ = u(0) u*(η) has sign −1 in the light-mode convention.
The factor α/Λ in the mixed field has been removed by its source. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

def extNorm (k : ℝ) : ℂ := 1/(2*(k:ℂ)^3)
def external (k : ℝ) (s : ℂ) (hs : s^2 = 1) := light k s (extNorm k) hs

def phaseSource (l k : ℝ) (s : ℂ) (hs : s^2 = 1) :=
  (-I) • (power (ix l)*(external k s hs).f)

theorem bounded_phase {f : Wave} (h : Continuous f) (a l : ℝ) :
    BoundedSource a ((-I) • (power (ix l)*f)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn (s := Icc a 0))
  refine ⟨max 0 C, le_max_left _ _,?_⟩
  intro x ha hx
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, norm_mul, norm_neg, norm_I,
    power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx)]
  simpa [ix] using (hC x ⟨ha,hx.le⟩).trans (le_max_right 0 C)

theorem bounded_charge (a l k : ℝ) (s : ℂ) (hs : s^2 = 1) :
    BoundedSource a (phaseSource l k s hs) :=
  bounded_phase (light_jet k s (extNorm k) hs).cont a l

structure Cutoffs where
  a : ℝ
  b : ℝ
  ha : a < 0
  hb : b < 0

def Cutoffs.window (c : Cutoffs) (l m : ℝ) : Window (Δ m) (ix l) :=
  ⟨c.a,c.b,c.ha,c.hb,power (Δ m),power (ix l),power_deriv _,power_deriv _⟩

namespace SK
variable (l p q : ℝ) {r m : ℝ} (L : Kernel r (Δ m)) (c : Cutoffs)
def plus : Sample (Δ m) (ix l) p q r :=
  let w := c.window l m
  ⟨w, forward w L (phaseSource l r 1 (by norm_num)), -1, by norm_num,
    extNorm r,extNorm p,extNorm q⟩
def minus : Sample (Δ m) (ix l) p q r :=
  let w := c.window l m
  ⟨w, backward w L (phaseSource l r (-1) (by norm_num)), 1, by norm_num,
    extNorm r,extNorm p,extNorm q⟩

def extract : Extract (Δ m) (ix l) p q r where
  toFun f := 8*((p:ℂ)*q*r)^2*(f (minus l p q L c)-f (plus l p q L c))
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' a f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

/-- One summand of (B.14), retaining the time integral in the ordered line. -/
def integral :=
  let A := plus l p q L c
  let B := minus l p q L c
  16*I*((p:ℂ)*q*r)^2*
    ((∫ x in c.a..c.b, lhs (power (Δ m)) (dp A.V A.W) A.G.f x) -
     (∫ x in c.a..c.b, lhs (power (Δ m)) (dp B.V B.W) B.G.f x))

private lemma derivative_pair (A : Sample (Δ m) (ix l) p q r) :
    (∫ x in A.w.a..A.w.b, lhs A.w.S (dp A.V A.W) A.G.f x) = A.Y := by
  apply intervalIntegral.integral_congr
  intro x hx
  have hn := ofReal_ne_zero.mpr (mem_Iio.mp (A.w.neg hx)).ne
  simp only [lhs,Pi.mul_apply,vel,Sample.G]
  field_simp

theorem integral_eq : integral l p q L c = -2*I*extract l p q L c Sample.Y := by
  let A := plus l p q L c
  let B := minus l p q L c
  change 16*I*((p:ℂ)*q*r)^2*
    ((∫ x in A.w.a..A.w.b, lhs A.w.S (dp A.V A.W) A.G.f x) -
     (∫ x in B.w.a..B.w.b, lhs B.w.S (dp B.V B.W) B.G.f x)) =
    -2*I*(8*((p:ℂ)*q*r)^2*(B.Y-A.Y))
  rw [derivative_pair,derivative_pair]
  ring

def boundaryAt (A : Sample (Δ m) (ix l) p q r) (b : ℝ) :=
  flux (Δ m) A.w.S (A.V.f*A.W.f) (dp A.V A.W) A.G.f A.G.v b

def upper (a : ℝ) (ha : a < 0) (b : ℝ) : ℂ :=
  if hb : b < 0 then
    boundaryAt l p q (plus l p q L ⟨a,b,ha,hb⟩) b -
    boundaryAt l p q (minus l p q L ⟨a,b,ha,hb⟩) b
  else 0

theorem upper_zero (hm : m ≠ 0) (a : ℝ) (ha : a < 0) :
    Tendsto (upper l p q L a ha) future (𝓝 0) := by
  have j (s : ℂ) (hs : s^2=1) := (light_jet p s (extNorm p) hs).prod
    (light_jet q s (extNorm q) hs)
  apply (late_flux L hm ha (bounded_charge a l r (-1) (by norm_num))
    (bounded_charge a l r 1 (by norm_num)) (j (-1) (by norm_num)) (j 1 (by norm_num))).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' := mem_Iio.mp hb
  let c : Cutoffs := ⟨a,b,ha,hb'⟩
  let A := plus l p q L c
  let B := minus l p q L c
  have e : A.G.f b = junction L (phaseSource l r (-1) (by norm_num))
      (phaseSource l r 1 (by norm_num)) a L.u L.v b ∧ B.G.f b = A.G.f b ∧
      A.G.v b = junction L (phaseSource l r (-1) (by norm_num))
      (phaseSource l r 1 (by norm_num)) a L.du L.dv b ∧ B.G.v b = A.G.v b :=
    glue (c.window l m) L (phaseSource l r (-1) (by norm_num)) (phaseSource l r 1 (by norm_num))
      (ccharge (c.window l m) A.U) (ccharge (c.window l m) B.U)
  rw [upper,dite_eq_left hb']
  change _ = boundaryAt l p q A b - boundaryAt l p q B b
  unfold boundaryAt flux
  rw [e.2.1,e.2.2.2,e.1,e.2.2.1]
  rfl

private lemma powers (x : ℝ) (hx : 0 < x) :
    (-1/((↑(-x:ℝ)):ℂ))^4 * power (ix l) (-x) * power (Δ m) (-x) =
      (x:ℂ)^(s (l+m)-1) := by
  have hn := ofReal_ne_zero.mpr hx.ne'
  rw [show s (l+m)-1=ix l+Δ m-↑(4:ℕ) by unfold s Δ ix; push_cast; ring,
    cpow_sub _ _ hn,cpow_add _ _ hn,cpow_natCast,power,power,neg_neg,ofReal_neg]
  field_simp

private lemma planes (hp : p+q+r=1) (x : ℝ) (u : ℂ) :
    exp (-I*r*u*(-(x:ℂ))) * exp (-I*p*u*(-(x:ℂ))) * exp (-I*q*u*(-(x:ℂ))) =
      exp (-((-I*u)*x)) := by
  rw [← exp_add,← exp_add]
  congr 1
  have e : (p:ℂ)+q+r=1 := by exact_mod_cast hp
  linear_combination I*u*x*e

private lemma direct_branch (hp : p+q+r=1) (hp' : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (u : ℂ) (hu : u^2=1) (D : Kernel r (Δ m)) :
    let A : Sample (Δ m) (ix l) p q r :=
      ⟨c.window l m,D,u,hu,extNorm r,extNorm p,extNorm q⟩
    8*((p:ℂ)*q*r)^2*A.Q =
      (∫ x in -c.b..-c.a, InIn.vertex (l+m) (three r p q) (-I*u) x)/((r:ℂ)*p*q) := by
  intro A
  unfold Sample.Q Window.avg
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_div]
  change (∫ x in c.a..c.b, _) = _
  conv_lhs => rw [← neg_neg c.a, ← neg_neg c.b, ← intervalIntegral.integral_comp_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  have xp : 0 < x := lt_of_lt_of_le (lt_min (neg_pos.mpr c.hb) (neg_pos.mpr c.ha)) hx.1
  have pa := ofReal_ne_zero.mpr hp'
  have qa := ofReal_ne_zero.mpr hq
  have ra := ofReal_ne_zero.mpr hr
  simp only [rhs,A,Sample.U,Sample.V,Sample.W,light,plane,Pi.mul_apply,Cutoffs.window,
    InIn.vertex,InIn.M,three,extNorm]
  rw [← powers l (m := m) x xp,← planes p q hp x u,ofReal_neg]
  field_simp
  ring

/-- This is the unregulated finite interval. Both branches of (B.5)
have identical lower counterterms, which cancel before either limit. -/
theorem direct_eq (hp : p+q+r=1) (hp' : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    extract l p q L c Sample.Q =
      (fp (l+m) (three r p q) (-I) (-c.b) (-c.a) -
        fp (l+m) (three r p q) I (-c.b) (-c.a))/((r:ℂ)*p*q) := by
  have e := direct_branch l p q c hp hp' hq hr 1 (by norm_num)
    (backward (c.window l m) L (phaseSource l r (-1) (by norm_num)))
  have f := direct_branch l p q c hp hp' hq hr (-1) (by norm_num)
    (forward (c.window l m) L (phaseSource l r 1 (by norm_num)))
  simp only [neg_mul_neg,mul_one] at e f
  change 8*((p:ℂ)*q*r)^2*((minus l p q L c).Q-(plus l p q L c).Q) = _
  rw [mul_sub]
  unfold minus plus fp
  rw [e,f]
  ring

end SK
end Clock.Bulk
