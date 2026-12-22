module
public import MWZ.FiniteContour
public import Clock.Vacuum
public import Clock.SoftRetardedBD
/-! Identify the Physlib SK sum with the ordered Green-function construction.
The same normalized external legs and the measure a⁴ dη enter
(B.5), (B.14) and the soft line of (C.1). -/
open MeasureTheory Complex Set Clock Clock.Bulk Clock.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Dyson

variable (w : Cutoffs) {r m : ℝ} (H : Vacuum r m)

def insertion (a b : Bool) (x : ℝ) (F : Wave) :=
  ∫ y, line x y a b (heavy (H.u x) (H.u y)) * (I*F y) ∂(conformal w).measure

private lemma fixed_cont {x : ℝ} (a b : Bool) :
    ContinuousOn (fun y => line x y a b (heavy (H.u x) (H.u y))) (Iio 0) := by
  have h : ContinuousOn H.u (Iio 0) := fun y hy =>
    (H.free.d y hy).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun y => H.u x * conj (H.u y)) (Iio 0) :=
    continuousOn_const.mul h.star
  have hl : ContinuousOn (fun y => conj (H.u x) * H.u y) (Iio 0) :=
    continuousOn_const.mul h
  have he (y : ℝ) (hy : y ∈ Iio 0 ∩ frontier {y : ℝ | y < x}) :
      H.u x * conj (H.u y) = conj (H.u x) * H.u y := by
    have e : y = x := frontier_lt_subset_eq continuous_id continuous_const hy.2
    rw [e,mul_comm]
  cases a <;> cases b <;> simp only [heavy_eq,QFT.InIn.propagator,decide_eq_true_eq]
  · exact ContinuousOn.if (fun p hp => (he p hp).symm) (hl.mono inter_subset_left)
      (hg.mono inter_subset_left)
  · exact hg
  · exact hl
  · exact ContinuousOn.if he (hg.mono inter_subset_left) (hl.mono inter_subset_left)

private lemma ordered {x : ℝ} (hx : x ∈ Icc w.a w.b) (a : Bool)
    {F : Wave} (hf : Bulk.Reg F) :
    insertion w H a a x F =
      if a then H.u x*(∫ y in w.a..x, density H.v F y) +
        H.v x*(∫ y in x..w.b, density H.u F y)
      else H.v x*(∫ y in w.a..x, density H.u F y) +
        H.u x*(∫ y in x..w.b, density H.v F y) := by
  have hn := hx.2.trans_lt w.hb
  let f := fun y : ℝ => (-1/(y:ℂ))^4*(line x y a a (heavy (H.u x) (H.u y)) * (I*F y))
  have hc : ContinuousOn f (Iio 0) :=
    ((continuousOn_const.div continuous_ofReal.continuousOn
      (fun y hy => ofReal_ne_zero.mpr (mem_Iio.mp hy).ne)).pow 4).mul
        ((fixed_cont H a a).mul (continuousOn_const.mul hf))
  have h₁ : IntervalIntegrable f volume w.a x :=
    (hc.mono (negInterval w.ha hn)).intervalIntegrable
  have h₂ : IntervalIntegrable f volume x w.b :=
    (hc.mono (negInterval hn w.hb)).intervalIntegrable
  rw [insertion, Chart.integral _ (show (conformal w).lo ≤ (conformal w).hi from hx.1.trans hx.2)]
  change (∫ y in w.a..w.b, f y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hL (y : ℝ) (hy : y ∈ uIcc w.a x) :
      line x y a a (heavy (H.u x) (H.u y)) =
        if a then H.u x*conj (H.u y) else conj (H.u x)*H.u y := by
    rw [uIcc_of_le hx.1] at hy
    rcases hy.2.eq_or_lt with e|e
    · subst y; cases a <;> simp [heavy_eq,QFT.InIn.propagator,mul_comm]
    · cases a <;> simp [heavy_eq,QFT.InIn.propagator,e]
  have hR (y : ℝ) (hy : y ∈ uIcc x w.b) :
      line x y a a (heavy (H.u x) (H.u y)) =
        if a then conj (H.u x)*H.u y else H.u x*conj (H.u y) := by
    rw [uIcc_of_le hx.2] at hy
    cases a <;> simp [heavy_eq,QFT.InIn.propagator,not_lt_of_ge hy.1]
  cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul] <;>
    congr 1 <;> apply intervalIntegral.integral_congr <;> intro y hy <;>
    unfold f <;> first | (rw [hL y hy]; simp [density,Vacuum.v]; ring) |
      (rw [hR y hy]; simp [density,Vacuum.v]; ring)

private lemma unordered (hw : w.a ≤ w.b) (x : ℝ) (a : Bool) (F : Wave) :
    insertion w H a (!a) x F = if a then H.v x*(∫ y in w.a..w.b, density H.u F y)
      else H.u x*(∫ y in w.a..w.b, density H.v F y) := by
  rw [insertion, Chart.integral _ (show (conformal w).lo ≤ (conformal w).hi from hw)]
  cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    rw [← intervalIntegral.integral_const_mul] <;>
    apply intervalIntegral.integral_congr <;> intro y _ <;>
    simp [heavy_eq,QFT.InIn.propagator,density,Vacuum.v,conformal] <;> ring


/-- The signed branch sum is the pair of ordered convolutions with
the off-diagonal coefficients fixed by the same vacuum. -/
theorem contour_solve (l : ℝ) {x : ℝ} (hx : x ∈ Icc w.a w.b)
    {F G : Wave} (hf : Bulk.Reg F) (hg : Bulk.Reg G) :
    let d := w.window l m
    insertion w H true true x F - insertion w H true false x G =
      (d.solve (forward d H.kernel G) F hf).f x ∧
    insertion w H false true x F - insertion w H false false x G =
      (d.solve (backward d H.kernel F) G hg).f x := by
  have e := unordered w H (hx.1.trans hx.2) x true G
  have f := unordered w H (hx.1.trans hx.2) x false F
  simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at e f
  rw [ordered w H hx true hf,ordered w H hx false hg,e,f]
  simp only [Bool.false_eq_true,ite_false,ite_true,Window.solve,Bulk.forward,backward,combine,
    InIn.left,InIn.right,Vacuum.kernel,Cutoffs.window,zero_add]
  have eq : (∫ y in x..w.b, density (fun t => -H.v t) G y) =
      -(∫ y in x..w.b, density H.v G y) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y _
    simp [density,neg_div]
  rw [eq]
  constructor <;> ring

/-- The conjugate mixing in (B.14), stripped of α/Λ. The free fourth
vertex is represented by the index i of its attached hard leg. -/
def signedMix (l : ℝ) (k : ℕ → ℝ) (i : ℕ) (a : Bool) (x : ℝ) :=
  ∑ b : Bool, sign b * ∫ y, phaseAt l y * line x y a b (heavy (H.u x) (H.u y)) *
    Light.external k y i b ∂(conformal w).measure

variable (l : ℝ) (k : ℕ → ℝ) {i : ℕ}

private lemma signed_eq (hi : k i = r) (a : Bool) (x : ℝ) :
    signedMix w H l k i a x =
      insertion w H a true x (phaseSource l r (-1) (by norm_num)) -
      insertion w H a false x (phaseSource l r 1 (by norm_num)) := by
  have e (b : Bool) :
      (∫ y, phaseAt l y * line x y a b (heavy (H.u x) (H.u y)) *
        Light.external k y i b ∂(conformal w).measure) =
      insertion w H a b x (phaseSource l r (branchSign b) (branch_sq b)) := by
    apply integral_congr_ae
    filter_upwards [(conformal w).support] with y hy
    have hn : y < 0 := (conformal w).negative y hy
    rw [phaseAt_eq _ _ hn,external_eq k (hi.symm ▸ H.pos),hi]
    simp only [phaseSource,leg,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring_nf
    simp [I_sq]
  unfold signedMix
  simp_rw [e]
  simp [sign,branchSign,sub_eq_add_neg,add_comm]

/-- Identifies both SK choices with the common bare mixed field used
in the hard-side moment equation. -/
theorem signed_samples (p q : ℝ) (hi : k i = r) {x : ℝ} (hx : x ∈ Icc w.a w.b) :
    signedMix w H l k i true x = (SK.plus l p q H.kernel w).G.f x ∧
    signedMix w H l k i false x = (SK.minus l p q H.kernel w).G.f x := by
  rw [signed_eq w H l k hi,signed_eq w H l k hi]
  exact contour_solve w H l hx
    (ccharge (w.window l m) (SK.plus l p q H.kernel w).U)
    (ccharge (w.window l m) (SK.minus l p q H.kernel w).U)


/-- The two-light derivative at the outer end of (B.14), with the
factor −η converting from conformal to cosmic time. -/
def pairVelocity (j d : ℕ) (a : Bool) (x : ℝ) :=
  -(x:ℂ)*(Light.slope k x j a * Light.external k x d a +
    Light.external k x j a * Light.slope k x d a)

theorem pairVelocity_eq (j d : ℕ) (a : Bool) (x : ℝ) :
    pairVelocity k j d a x =
      -(x:ℂ)*deriv (fun y => Light.external k y j a * Light.external k y d a) x := by
  exact congrArg (fun z => -(x:ℂ)*z)
    ((Light.external_deriv k x j a).mul (Light.external_deriv k x d a)).deriv.symm

/-- One finite-cutoff summand of (B.14), in units k₁₂₃ = 1. The inner
and outer time measures and both signs remain explicit. -/
def hardMix (i j d : ℕ) :=
  16*I*((k j:ℂ)*k d*k i)^2 * ∑ a : Bool, sign a *
    ∫ x, power (Δ m) x * pairVelocity k j d a x * signedMix w H l k i a x
      ∂(conformal w).measure

theorem hardMix_eq (hw : w.a ≤ w.b) (hi : k i = r) {j d : ℕ}
    (hj : 0 < k j) (hd : 0 < k d) :
    hardMix w H l k i j d = SK.integral l (k j) (k d) H.kernel w := by
  let P := SK.plus l (k j) (k d) H.kernel w
  let M := SK.minus l (k j) (k d) H.kernel w
  have e (a : Bool) :
      (∫ x, power (Δ m) x * pairVelocity k j d a x * signedMix w H l k i a x
        ∂(conformal w).measure) =
      let A := if a then P else M
      ∫ x in w.a..w.b, lhs (power (Δ m)) (dp A.V A.W) A.G.f x := by
    rw [Chart.integral _ (show (conformal w).lo ≤ (conformal w).hi from hw)]
    apply intervalIntegral.integral_congr
    intro x hx
    change x ∈ uIcc w.a w.b at hx
    rw [uIcc_of_le hw] at hx
    have hn := hx.2.trans_lt w.hb
    have n := ofReal_ne_zero.mpr hn.ne
    obtain ⟨h1,h2⟩ := signed_samples w H l k (k j) (k d) hi hx
    dsimp only [conformal,id,pairVelocity]
    rw [slope_eq k hj _ hn,slope_eq k hd _ hn,external_eq k hj,external_eq k hd]
    cases a
    · rw [h2]
      change (-1/(x:ℂ))^4 * (power (Δ m) x * (-(x:ℂ)*dp M.V M.W x) * M.G.f x) =
        lhs (power (Δ m)) (dp M.V M.W) M.G.f x
      unfold lhs
      field_simp
    · rw [h1]
      change (-1/(x:ℂ))^4 * (power (Δ m) x * (-(x:ℂ)*dp P.V P.W x) * P.G.f x) =
        lhs (power (Δ m)) (dp P.V P.W) P.G.f x
      unfold lhs
      field_simp
  unfold hardMix
  simp_rw [e]
  simp [sign,hi,P,M,SK.integral,sub_eq_add_neg,add_comm]

/-- The normalization of the extracted slope follows from both branch
sums, the physical external legs and the common time measure. -/
theorem hardMix_slope (hw : w.a ≤ w.b) (hi : k i = r) {j d : ℕ}
    (hj : 0 < k j) (hd : 0 < k d) :
    hardMix w H l k i j d = -2*I*SK.extract l (k j) (k d) H.kernel w Sample.Y := by
  rw [hardMix_eq w H l k hw hi hj hd,SK.integral_eq]

/-- The normalized hard contact of (B.5), written with three physical
external legs in the same chart as the two-vertex exchange. -/
def directContact (m : ℝ) (i j d : ℕ) :=
  -(8:ℂ)*((k j:ℂ)*k d*k i)^2 * ∑ a : Bool, sign a *
    ∫ x, power (Δ m) x * phaseAt l x *
      (Light.external k x i a * Light.external k x j a * Light.external k x d a)
      ∂(conformal w).measure

theorem directContact_eq (hw : w.a ≤ w.b) (hi : k i = r) {j d : ℕ}
    (hj : 0 < k j) (hd : 0 < k d) :
    directContact w l k m i j d = SK.extract l (k j) (k d) H.kernel w Sample.Q := by
  let P := SK.plus l (k j) (k d) H.kernel w
  let M := SK.minus l (k j) (k d) H.kernel w
  have e (a : Bool) :
      (∫ x, power (Δ m) x * phaseAt l x *
        (Light.external k x i a * Light.external k x j a * Light.external k x d a)
        ∂(conformal w).measure) = (if a then P else M).Q := by
    rw [Chart.integral _ (show (conformal w).lo ≤ (conformal w).hi from hw)]
    unfold Sample.Q Window.avg
    cases a <;> apply intervalIntegral.integral_congr
    all_goals
      intro x hx
      change x ∈ uIcc w.a w.b at hx
      have hn := mem_Iio.mp (negInterval w.ha w.hb hx)
      dsimp only [conformal,id]
      rw [phaseAt_eq _ _ hn,external_eq k (hi.symm ▸ H.pos),external_eq k hj,external_eq k hd,hi]
      simp only [rhs,Pi.mul_apply,P,M,SK.plus,SK.minus,Sample.U,Sample.V,Sample.W,
        leg,branchSign,Cutoffs.window,Bool.false_eq_true,ite_false,ite_true,Clock.Bulk.external]
      ring
  unfold directContact
  simp_rw [e]
  rw [hi]
  change _ = 8*((k j:ℂ)*k d*r)^2*(M.Q - P.Q)
  simp [sign]
  ring

/-- The nonderivative soft line in (C.1), including its coupling. -/
def squeezeLine (α Λ : ℝ) :=
  mix (conformal w).measure α Λ (phaseAt l) (Light.external k)
    (fun t u => heavy (H.u t) (H.u u))

private lemma phase_neg (y : ℝ) (hy : y < 0) :
    conj (phaseAt l y) = power (ix (-l)) y := by
  rw [← phaseAt_eq (-l) y hy]
  simp [phaseAt,Action.z,ix,← exp_conj]

/-- The two SK components of (C.1) are the ordered lines whose common
late-time Wightman term is evaluated in (B.1). -/
theorem squeezed_solve (α Λ : ℝ) (h2 : k 2 = r) {x : ℝ} (hx : x ∈ Icc w.a w.b) :
    squeezeLine w H l k α Λ true x = (α:ℂ)/Λ * SoftRetarded.plusLine H l w x ∧
    squeezeLine w H l k α Λ false x = (α:ℂ)/Λ * SoftRetarded.minusLine H l w x := by
  let T := fun b => SoftRetarded.source (-l) I 0 (leg r b)
  have e (a b : Bool) :
      (∫ y, conj (phaseAt l y) * line x y a b (heavy (H.u x) (H.u y)) *
        Light.external k y 2 b ∂(conformal w).measure) =
      -insertion w H a b x (T b) := by
    rw [insertion,← integral_neg]
    apply integral_congr_ae
    filter_upwards [(conformal w).support] with y hy
    rw [phase_neg l y ((conformal w).negative y hy),external_eq k (h2.symm ▸ H.pos),h2]
    simp only [T,SoftRetarded.source,zero_mul,add_zero]
    ring_nf
    simp [I_sq]
  have s (a : Bool) :
      squeezeLine w H l k α Λ a x =
        (α:ℂ)/Λ * (insertion w H a true x (T true) - insertion w H a false x (T false)) := by
    rw [squeezeLine,mix_sign]
    simp_rw [e]
    simp [sign]
    ring
  rw [s,s]
  obtain ⟨p,q⟩ := contour_solve w H (-l) hx (SoftRetarded.rgP (k := r) l)
    (SoftRetarded.rgM (k := r) l)
  exact ⟨congrArg (fun z => (α:ℂ)/Λ*z) p,congrArg (fun z => (α:ℂ)/Λ*z) q⟩

end MWZ.Dyson
