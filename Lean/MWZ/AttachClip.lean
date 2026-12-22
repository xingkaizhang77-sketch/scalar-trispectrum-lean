module
public import MWZ.AttachFlip
/-! Integrate a hard SK line even when the other endpoint is outside
the source interval. The ordering changes at the clipped time. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK.OuterCut
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Dyson
variable (w : Cutoffs) {r m : ℝ} (H : Vacuum r m)

lemma clipped (hw : w.a ≤ w.b) (x : ℝ) : clip w.a w.b x ∈ Icc w.a w.b :=
  ⟨le_max_left _ _,max_le hw (min_le_right _ _)⟩
lemma diag (hw : w.a ≤ w.b) (x : ℝ) (a : Bool)
    {F : Wave} (hf : Bulk.Reg F) :
    insertion w H a a x F =
      if a then H.u x*(∫ y in w.a..clip w.a w.b x, density H.v F y) +
        H.v x*(∫ y in clip w.a w.b x..w.b, density H.u F y)
      else H.v x*(∫ y in w.a..clip w.a w.b x, density H.u F y) +
        H.u x*(∫ y in clip w.a w.b x..w.b, density H.v F y) := by
  have hx := clipped w hw x
  have hn := hx.2.trans_lt w.hb
  let f := fun y : ℝ => (-1/(y:ℂ))^4*(line x y a a (heavy (H.u x) (H.u y)) * (I*F y))
  have hc : ContinuousOn f (Iio 0) :=
    ((continuousOn_const.div continuous_ofReal.continuousOn
      (fun y hy => ofReal_ne_zero.mpr (mem_Iio.mp hy).ne)).pow 4).mul
        ((fixed_cont H a a).mul (continuousOn_const.mul hf))
  have h₁ : IntervalIntegrable f volume w.a (clip w.a w.b x) :=
    (hc.mono (negInterval w.ha hn)).intervalIntegrable
  have h₂ : IntervalIntegrable f volume (clip w.a w.b x) w.b :=
    (hc.mono (negInterval hn w.hb)).intervalIntegrable
  rw [Dyson.insertion, Chart.integral _ (show (conformal w).lo ≤ (conformal w).hi from hx.1.trans hx.2)]
  change (∫ y in w.a..w.b, f y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hL (y : ℝ) (hy : y ∈ uIoc w.a (clip w.a w.b x)) :
      line x y a a (heavy (H.u x) (H.u y)) =
        if a then H.u x*conj (H.u y) else conj (H.u x)*H.u y := by
    rw [uIoc_of_le hx.1] at hy
    have hs := (le_max_iff.mp hy.2).resolve_left hy.1.not_ge
    rcases (hs.trans (min_le_left _ _)).eq_or_lt with e|e
    · subst y;cases a <;> simp [heavy_eq,QFT.InIn.propagator,mul_comm]
    · cases a <;> simp [heavy_eq,QFT.InIn.propagator,e]
  have hR (y : ℝ) (hy : y ∈ uIoc (clip w.a w.b x) w.b) :
      line x y a a (heavy (H.u x) (H.u y)) =
        if a then conj (H.u x)*H.u y else H.u x*conj (H.u y) := by
    rw [uIoc_of_le hx.2] at hy
    have e : x<y := (min_lt_iff.mp ((le_max_right _ _).trans_lt hy.1)).resolve_right hy.2.not_gt
    cases a <;> simp [heavy_eq,QFT.InIn.propagator,not_lt_of_ge e.le]
  cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul] <;>
    congr 1 <;> apply intervalIntegral.integral_congr_ae <;> refine Eventually.of_forall ?_ <;> intro y hy <;>
    unfold f <;> first | (rw [hL y hy]; simp [density,Vacuum.v]; ring) |
      (rw [hR y hy]; simp [density,Vacuum.v]; ring)

private lemma unordered (hw : w.a ≤ w.b) (x : ℝ) (a : Bool) (F : Wave) :
    insertion w H a (!a) x F = if a then H.v x*(∫ y in w.a..w.b, density H.u F y)
      else H.u x*(∫ y in w.a..w.b, density H.v F y) := by
  rw [Dyson.insertion, Chart.integral _ (show (conformal w).lo ≤ (conformal w).hi from hw)]
  cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    rw [← intervalIntegral.integral_const_mul] <;>
    apply intervalIntegral.integral_congr <;> intro y _ <;>
    simp [heavy_eq,QFT.InIn.propagator,density,Vacuum.v,conformal] <;> ring


theorem any_time (l : ℝ) (x : ℝ) (hw : w.a ≤ w.b)
    {F G : Wave} (hf : Bulk.Reg F) (hg : Bulk.Reg G) :
    let d := w.window l m
    insertion w H true true x F - insertion w H true false x G =
      ordered w.a w.b (forward d H.kernel G) F x ∧
    insertion w H false true x F - insertion w H false false x G =
      ordered w.a w.b (backward d H.kernel F) G x := by
  have e := unordered w H hw x true G
  have f := unordered w H hw x false F
  simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at e f
  rw [diag w H hw x true hf,diag w H hw x false hg,e,f]
  simp only [Bool.false_eq_true,ite_false,ite_true,SK.OuterCut.ordered,Bulk.forward,backward,
    InIn.left,InIn.right,Vacuum.kernel,Cutoffs.window,zero_add]
  have eq : (∫ y in clip w.a w.b x..w.b, density (fun t => -H.v t) G y) =
      -(∫ y in clip w.a w.b x..w.b, density H.v G y) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y _
    simp [density,neg_div]
  rw [eq]
  constructor <;> ring

end MWZ.Attach
