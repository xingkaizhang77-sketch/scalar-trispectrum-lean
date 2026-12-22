module
public import MWZ.GeneralMoment
/-! Matching the actual Wick densities at arbitrary nonzero hard lengths
and opening angle to the Abel moments. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.Spectrum
variable (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j) (q a : Bool) (v : ℝ)

def directFn (i j : Vec) (q a : Bool) (v t : ℝ) :=
  Split.mono p i j q a v none t +
    (Split.mono p i j q a v (some false) t + Split.mono p i j q a v (some true) t)

lemma triplet_density (w : Cutoffs) (i j : Vec) :
    triplet w p i j q a v = ∫ t, directFn p i j q a v t ∂window w := by
  simp only [triplet,directFn,mono_eq]
  rw [integral_add (mono_int w p _ _ _ _ _ _)
    (show Integrable (fun x => Split.mono p i j q a v (some false) x + Split.mono p i j q a v (some true) x) (window w) from (mono_int w p _ _ _ _ _ _).add (mono_int w p _ _ _ _ _ _)),
    integral_add (mono_int w p _ _ _ _ _ _) (mono_int w p _ _ _ _ _ _)]

def kernel (k l d : ℝ) (q a : Bool) (v x : ℝ) :=
  let z := energy a k l
  let w := freq p q + v
  front a k l * (plainCoef p * vertex w (fun t => 1+t) z x +
    second p q a k l d * InIn.M (s w+2) z x + third p q a k l d * InIn.M (s w+3) z x +
    fourth p q a k l d * InIn.M (s w+4) z x)

set_option maxHeartbeats 1600000 in
include hi hj in
lemma direct_density {t : ℝ} (ht : t<0) :
    (-1/(t:ℂ))^4 * directFn p i j q a v t = kernel p (mag i) (mag j) (scalar i j) q a v (-t) := by
  let U := Dyson.leg (mag i) a
  let V := Dyson.leg (mag j) a
  let z := energy a (mag i) (mag j)
  let w := freq p q+v
  have h := Dyson.external_eq (fun _ => mag i) (i := 0) hi a t
  have d := Dyson.slope_eq (fun _ => mag i) (i := 0) hi a ht
  have h' := Dyson.external_eq (fun _ => mag j) (i := 0) hj a t
  have d' := Dyson.slope_eq (fun _ => mag j) (i := 0) hj a ht
  have cw : Window.charge q (-↑p.α/(2*(p.Λ:ℂ)^2)) = -↑p.α/(2*(p.Λ:ℂ)^2) := by
    cases q <;> simp [Window.charge,map_ofNat]
  have step : directFn p i j q a v t =
       Bulk.power (ix (freq p q)) t * Bulk.power (Δ v) t *
      (Moving.phase a * (plainCoef p * U.f t * V.f t +
        gradCoef p q * Bulk.cross U V (scalar i j) t)) := by
    simp only [directFn,Split.mono,Split.direct,Matrix.cons_val_zero,ins,Window.factor,mul_phase p _ _ ht,
      cw,Window.external,show timeFlag none = false by rfl,show timeFlag (some false) = true by rfl,
      show timeFlag (some true) = false by rfl,Bool.false_eq_true,ite_false,ite_true,
      h,d,h',d',plainCoef,gradCoef,fac,Bulk.cross,InIn.contraction,U,V,Moving.phase]
    ring
  have e : exp (-(z*↑(-t))) =
      exp (-I*mag i*Dyson.branchSign a*t) * exp (-I*mag j*Dyson.branchSign a*t) := by
    rw [← exp_add]
    congr 1
    cases a <;> simp [z,energy,Moving.phase,Dyson.branchSign,MWZ.sign] <;> ring
  have m (n : ℕ) := m_shift (s w) z (neg_pos.mpr ht) n
  have m₂ := m 2
  have m₃ := m 3
  have m₄ := m 4
  norm_num only [Nat.cast_ofNat] at m₂ m₃ m₄
  have sg : Dyson.branchSign a = - MWZ.sign a := by cases a <;> simp [Dyson.branchSign,MWZ.sign]
  rw [step,← mul_assoc,← mul_assoc _ (Bulk.power _ _),Ray.power_eq _ _ ht]
  unfold kernel
  dsimp only
  rw [m₂,m₃,m₄,InIn.vertex,InIn.M,e]
  simp only [U,V,front,Bulk.cross,contraction,Dyson.leg,Bulk.external,light,plane,sg,
    ofReal_neg,second,third,fourth,energy,Moving.phase]
  ring

def directReg (i j : Vec) (q a : Bool) (v : ℝ) : InIn.Reg := fun e r =>
  (∫ x in r..r⁻¹, damping e x * ((-1/(↑(-x):ℂ))^4 * directFn p i j q a v (-x))) +
    front a (mag i) (mag j) * plainCoef p * ((r:ℂ)^s (freq p q+v)/s (freq p q+v))

include hi hj in
theorem projected_direct :
    Evaluates (directReg p i j q a v)
      (momentValue p q a v (mag i) (mag j) (scalar i j)) := by
  apply (direct_eval p q a v (scalar i j) hi hj).congr
  intro e r hr _
  let z := energy a (mag i) (mag j)
  let w := freq p q + v
  let N := front a (mag i) (mag j)
  have c : IntervalIntegrable (fun x => damping e x * vertex w (fun t => 1+t) z x)
      volume r r⁻¹ := by
    have b : ContinuousOn (fun x : ℝ => 1+z*x) (Ioi 0) := by fun_prop
    exact (((show Continuous (damping e) by unfold damping; fun_prop).continuousOn.mul
      ((Mcont (s w) z).mul b)).mono (uIcc_subset_Ioi hr (inv_pos.mpr hr))).intervalIntegrable
  let X := c.const_mul (plainCoef p)
  let Y := (m_int (s w+2) z e hr).const_mul (second p q a (mag i) (mag j) (scalar i j))
  let Z := (m_int (s w+3) z e hr).const_mul (third p q a (mag i) (mag j) (scalar i j))
  let T := (m_int (s w+4) z e hr).const_mul (fourth p q a (mag i) (mag j) (scalar i j))
  simp only [momentReg,directReg,dressed,powerTerm,mul_add (plainCoef p)]
  rw [show ∀ A B C D E : ℂ, A+B+C+D+E=A+C+D+E+B by intros;ring,mul_add,
    ← mul_assoc _ (plainCoef p)]
  congr 1
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add X Y,← intervalIntegral.integral_add (X.add Y) Z,
    ← intervalIntegral.integral_add ((X.add Y).add Z) T,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [direct_density p hi hj q a v (neg_neg_of_pos (uIcc_subset_Ioi hr (inv_pos.mpr hr) hx)),neg_neg]
  unfold kernel
  dsimp only
  ring
end MWZ.General
