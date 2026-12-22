module
public import Clock.UniformFutureBounds
/-! Express the future surface in terms of the common field and momentum. -/
open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

variable (l p q : ℝ) {r m : ℝ} (L : Kernel r (Δ m)) (x : ℝ)

def pairValue (p q x b : ℝ) :=
  (light x 1 (extNorm p*extNorm q) (by norm_num)).f b -
  (light x (-1) (extNorm p*extNorm q) (by norm_num)).f b

def pairSlope (p q x b : ℝ) :=
  b * ((light x 1 (extNorm p*extNorm q) (by norm_num)).v b -
  (light x (-1) (extNorm p*extNorm q) (by norm_num)).v b)

theorem upper_eq (c : Cutoffs) :
    upperSurface l p q L x c = 8*((p:ℂ)*q*r)^2*
      (power (Δ m) c.b/(c.b:ℂ)^3 *
        (fieldAt l L c.a c.b * (Δ m*pairValue p q x c.b + pairSlope p q x c.b) -
          momentumAt l L c.a c.b * pairValue p q x c.b)) := by
  let A := plus l p q L c
  let B := minus l p q L c
  let J := junction L (phaseSource l r (-1) (by norm_num))
    (phaseSource l r 1 (by norm_num)) c.a L.du L.dv
  have e : A.G.f c.b = fieldAt l L c.a c.b ∧ B.G.f c.b = A.G.f c.b ∧
      A.G.v c.b = J c.b ∧ B.G.v c.b = A.G.v c.b :=
    glue (c.window l m) L (phaseSource l r (-1) (by norm_num)) (phaseSource l r 1 (by norm_num))
      (ccharge (c.window l m) A.U) (ccharge (c.window l m) B.U)
  change 8*((p:ℂ)*q*r)^2*(upperTerm (B.atSum x) c.b-upperTerm (A.atSum x) c.b) = _
  rw [term_eq B _ _ c.hb,term_eq A _ _ c.hb]
  dsimp only [flux]
  rw [e.2.1,e.2.2.2,e.1,e.2.2.1]
  let F := light x 1 (extNorm p*extNorm q) (by norm_num)
  let G := light x (-1) (extNorm p*extNorm q) (by norm_num)
  let S := power (Δ m)
  let U := fieldAt l L c.a
  congr 1
  change (U c.b * (Δ m*S c.b/c.b*F.f c.b+S c.b*F.v c.b)-J c.b*S c.b*F.f c.b)/(c.b:ℂ)^2 -
    (U c.b * (Δ m*S c.b/c.b*G.f c.b+S c.b*G.v c.b)-J c.b*S c.b*G.f c.b)/(c.b:ℂ)^2 =
    S c.b/(c.b:ℂ)^3 * (U c.b * (Δ m*(F.f c.b-G.f c.b) + c.b*(F.v c.b-G.v c.b)) -
      c.b*J c.b * (F.f c.b-G.f c.b))
  have nb := ofReal_ne_zero.mpr c.hb.ne
  field_simp
  ring

theorem regular_upper : Regular (upperSurface l p q L x) := by
  intro e a _ ha hs
  have c : ContinuousOn (sampleAt (upperSurface l p q L x) a) (uIcc a a⁻¹) := by
    let b := -a
    have hb : b < 0 := neg_lt_zero.mpr ha
    have int (f : Wave) (h : Bulk.Reg f) :
        ContinuousOn (fun t => ∫ y in -t..b, f y) (uIcc a a⁻¹) := by
      intro t ht
      have nt := neg_lt_zero.mpr (pos ha hs ht)
      exact ((intervalIntegral.integral_hasDerivAt_left
        (h.mono (negInterval nt hb)).intervalIntegrable
        (h.stronglyMeasurableAtFilter isOpen_Iio (-t) nt)
        (h.continuousAt (Iio_mem_nhds nt))).scomp t
        (hasDerivAt_id' t).neg).continuousAt.continuousWithinAt
    have j (u v : Wave) : ContinuousOn (fun t =>
        junction L (phaseSource l r (-1) (by norm_num)) (phaseSource l r 1 (by norm_num))
          (-t) u v b) (uIcc a a⁻¹) :=
      (continuousOn_const.mul (int _ (density_cont L.hv
        (regular_source l r (-1) (by norm_num))))).sub
        (continuousOn_const.mul (int _ (density_cont L.hu (regular_source l r 1 (by norm_num)))))
    have u : ContinuousOn (fun t => fieldAt l L (-t) b) (uIcc a a⁻¹) := j L.u L.v
    have v : ContinuousOn (fun t => momentumAt l L (-t) b) (uIcc a a⁻¹) :=
      continuousOn_const.mul (j L.du L.dv)
    have cont : ContinuousOn (fun t => 8*((p:ℂ)*q*r)^2*
      (power (Δ m) b/(b:ℂ)^3 *
        (fieldAt l L (-t) b * (Δ m*pairValue p q x b + pairSlope p q x b) -
          momentumAt l L (-t) b * pairValue p q x b))) (uIcc a a⁻¹) :=
      continuousOn_const.mul (continuousOn_const.mul
        ((u.mul continuousOn_const).sub (v.mul continuousOn_const)))
    apply cont.congr
    intro t ht
    rw [sampleAt,dite_eq_left ⟨ha,pos ha hs ht⟩,upper_eq]
  exact ((show Continuous (weightAt e) by unfold weightAt;fun_prop).continuousOn.mul c).intervalIntegrable

end Clock.Bulk.SK
