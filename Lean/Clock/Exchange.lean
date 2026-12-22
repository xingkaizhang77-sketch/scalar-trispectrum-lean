module
public import Clock.Contractions
public import Clock.Signals

/-! Two-vertex in-in integrals. At each endpoint u multiplies ξ² and
v multiplies the derivative contraction. The right endpoint is conjugated.
The same-branch clock projection uses the factorized Wightman term for R≥1. -/
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn

structure End where
  w : ℝ
  u : ℂ
  v : ℂ

def End.k (p : End) (j : ℂ) (e x : ℝ) :=
  p.u*vertex p.w leg (tilt j e) x + p.v*diff p.w (tilt j e) x
def End.ct (p : End) (r : ℝ) := p.u*((r:ℂ)^s p.w / s p.w)
def End.raw (p : End) (j : ℂ) : Reg :=
  fun e r => (∫ x in r..r⁻¹, p.k j e x) + p.ct r
def End.coeff (p : End) := (p.u+p.v*factor p.w)*J p.w
def End.answer (p : End) (j : ℂ) :=
  (p.u+p.v*factor p.w)*value p.w (1/4) 0 j

lemma End.integrable (p : End) (j : ℂ) (e r : ℝ) (hr : 0 < r) (hs : r < 1) :
    IntervalIntegrable (vertex p.w leg (tilt j e)) volume r r⁻¹ ∧
    IntervalIntegrable (diff p.w (tilt j e)) volume r r⁻¹ := by
  have h : ContinuousOn (M (s p.w) (tilt j e)) (uIcc r r⁻¹) :=
    (Mcont _ _).mono (fun _ hx => pos hr hs hx)
  constructor <;> apply ContinuousOn.intervalIntegrable <;>
    apply h.mul <;> (try unfold leg) <;> fun_prop

lemma End.eval (p : End) (j : ℂ) (hj : j.re=0) (hi : j.im≠0) (hj2 : j^2 = -1) :
    Evaluates (p.raw j) (p.answer j) := by
  have h := ((evaluate p.w leg (1/4) 0 j hj hi (by intro;unfold leg;ring)).scale p.u).add
    ((diff_eval p.w j hj hi).scale p.v)
  rw [dv_eq p.w j hj2,← mul_assoc,← add_mul] at h
  apply h.congr
  intro e r hr hs
  obtain ⟨h1,h2⟩ := p.integrable j e r hr hs
  unfold raw k ct hard fp derivative
  rw [intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

/-- The rectangular time integral, with subtractions on the two edges and corner.
j is the first SK branch times i, k the *negative* second branch times i. -/
def rect (p q : End) (j k : ℂ) : Reg := fun e r =>
  (∫ x in r..r⁻¹, ∫ y in r..r⁻¹, p.k j e x * conj (q.k k e y)) +
  p.ct r * conj (∫ y in r..r⁻¹, q.k k e y) +
  (∫ x in r..r⁻¹, p.k j e x) * conj (q.ct r) + p.ct r * conj (q.ct r)

lemma factorize (p q : End) (j k : ℂ) (e r : ℝ) (hr : 0 < r) (hs : r < 1) :
    p.raw j e r * conj (q.raw k e r) = rect p q j k e r := by
  obtain ⟨h1,h2⟩ := q.integrable k e r hr hs
  have hq : IntervalIntegrable (q.k k e) volume r r⁻¹ :=
    (h1.const_mul _).add (h2.const_mul _)
  have hc : (∫ y in r..r⁻¹, conj (q.k k e y)) = conj (∫ y in r..r⁻¹, q.k k e y) :=
    conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hq
  simp only [rect,End.raw,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,hc,map_add]
  ring

def branch (j : ℂ) := j = I ∨ j = -I
lemma End.evaluate (p : End) (j : ℂ) (hj : branch j) :
    Evaluates (p.raw j) (p.answer j) := by
  rcases hj with rfl|rfl <;> apply p.eval <;> simp [I_sq]

lemma integrate (p q : End) (j k : ℂ) (hj : branch j) (hk : branch k) :
    Evaluates (rect p q j k) (p.answer j * conj (q.answer k)) :=
  ((p.evaluate j hj).mul (q.evaluate k hk).bar).congr (factorize p q j k)

lemma plusAns (p : End) : p.answer I = Complex.exp (angle p.w)*p.coeff := by
  rw [End.answer,leg_value,(Iphase p.w).1,neg_neg,End.coeff]
  ring
lemma minusAns (p : End) : p.answer (-I) = Complex.exp (-angle p.w)*p.coeff := by
  rw [End.answer,leg_value,(Iphase p.w).2,neg_neg,End.coeff]
  ring

/-- The two retained orientations of (3.11), with common prefactor stripped. -/
def resonant (p : End) (L : ℝ) : Reg := fun e r =>
  let z := cis (p.w*L) * rect p p I I e r
  z + conj z
lemma pair (p : End) (L : ℝ) :
    Evaluates (resonant p L)
      (↑(2*Real.exp (Real.pi*p.w)*normSq p.coeff*Real.cos (p.w*L)):ℂ) := by
  have h := (integrate p p I I (.inl rfl) (.inl rfl)).scale (cis (p.w*L))
  convert h.add h.bar using 1 <;> try rfl
  rw [plusAns,mul_conj,normSq_mul,normSq_eq_norm_sq (Complex.exp _),Complex.norm_exp]
  have he : Real.exp (angle p.w).re^2 = Real.exp (Real.pi*p.w) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    simp [angle]
  rw [he]
  apply Complex.ext <;> simp only [map_mul,conj_ofReal,add_re,add_im,mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im,cis] <;> ring
end Clock.InIn
