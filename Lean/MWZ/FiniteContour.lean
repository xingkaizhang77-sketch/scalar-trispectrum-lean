module
public import MWZ.FromAction
public import Clock.RoutedSK

/-! Fixed regulated time windows in the Dyson expansion.
The scale factor is part of the measure. Equality of the two Wightman
entries at coincident times gives continuity across the time-ordering cut. -/
open MeasureTheory Complex Set QFT.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Dyson
open Route

/-- Conformal-time scale factor in units H = 1. -/
def scale (η : ℝ) := -1/η

/-- A compact range in either of the two time coordinates used in the paper. -/
structure Chart where
  lo : ℝ
  hi : ℝ
  τ : ℝ → ℝ
  continuous : Continuous τ
  negative : ∀ x ∈ Icc lo hi, τ x < 0

namespace Chart
variable (w : Chart)

def domain := Icc w.lo w.hi

/-- The pullback of a⁴ dη for τ x = ±x. -/
def measure : Measure ℝ :=
  (volume.restrict w.domain).withDensity (fun x => ENNReal.ofReal (scale (w.τ x)^4))

instance finite_measure : IsFiniteMeasure w.measure := by
  have hc : ContinuousOn (fun x => scale (w.τ x)^4) w.domain :=
    (continuousOn_const.div w.continuous.continuousOn
      (fun x hx => (w.negative x hx).ne)).pow 4
  have hi : Integrable (fun x => scale (w.τ x)^4) (volume.restrict w.domain) :=
    hc.integrableOn_Icc
  exact isFiniteMeasure_withDensity hi.lintegral_lt_top.ne

lemma support : ∀ᵐ x ∂w.measure, x ∈ w.domain :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

lemma square_support :
    ∀ᵐ p ∂w.measure.prod w.measure, p ∈ w.domain ×ˢ w.domain := by
  have e : (w.measure.prod w.measure).restrict (w.domain ×ˢ w.domain) =
      w.measure.prod w.measure := by
    rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem w.support]
  have hs : MeasurableSet w.domain := measurableSet_Icc
  have h := ae_restrict_mem (μ := w.measure.prod w.measure) (hs.prod hs)
  rw [e] at h
  exact h

lemma line_continuous {h : ℝ → ℂ} (hh : ContinuousOn h (Iio 0)) (a b : Bool) :
    ContinuousOn (fun p : ℝ × ℝ => line (w.τ p.1) (w.τ p.2) a b
      (heavy (h (w.τ p.1)) (h (w.τ p.2)))) (w.domain ×ˢ w.domain) := by
  have hx := w.continuous.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hy := w.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have h1 : ContinuousOn (fun p : ℝ × ℝ => h (w.τ p.1)) (w.domain ×ˢ w.domain) :=
    hh.comp hx.continuousOn (fun p hp => w.negative _ hp.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => h (w.τ p.2)) (w.domain ×ˢ w.domain) :=
    hh.comp hy.continuousOn (fun p hp => w.negative _ hp.2)
  have hg : ContinuousOn (fun p : ℝ × ℝ => h (w.τ p.1) * conj (h (w.τ p.2)))
      (w.domain ×ˢ w.domain) := h1.mul h2.star
  have hl : ContinuousOn (fun p : ℝ × ℝ => conj (h (w.τ p.1)) * h (w.τ p.2))
      (w.domain ×ˢ w.domain) := h1.star.mul h2
  have he (p : ℝ × ℝ) (hp : p ∈ (w.domain ×ˢ w.domain) ∩
      frontier {p : ℝ × ℝ | w.τ p.2 < w.τ p.1}) :
      h (w.τ p.1) * conj (h (w.τ p.2)) = conj (h (w.τ p.1)) * h (w.τ p.2) := by
    have eq : w.τ p.2 = w.τ p.1 := frontier_lt_subset_eq hy hx hp.2
    rw [eq,mul_comm]
  cases a <;> cases b <;> simp only [heavy_eq,propagator,decide_eq_true_eq]
  · exact ContinuousOn.if (fun p hp => (he p hp).symm) (hl.mono inter_subset_left)
      (hg.mono inter_subset_left)
  · exact hg
  · exact hl
  · exact ContinuousOn.if he (hg.mono inter_subset_left) (hl.mono inter_subset_left)

/-- All branch pairs on a compact time window. The coefficient and leg
conditions concern the one-dimensional fields before Wick expansion. -/
theorem finite_of_continuous (d : Route) {C : Coeff} {K : ℝ → Legs} {h : ℝ → ℂ}
    (hc : ∀ i, ContinuousOn (C i) (Iio 0))
    (hk : ∀ i a, Continuous (fun x => K x i a))
    (hh : ContinuousOn h (Iio 0)) :
    finite w.measure w.τ d C K h := by
  intro a b
  let R := w.domain ×ˢ w.domain
  have hx := w.continuous.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hy := w.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have hl : ContinuousOn (fun p : ℝ × ℝ => C (left d) (w.τ p.1)) R :=
    (hc _).comp hx.continuousOn (fun p hp => w.negative _ hp.1)
  have hr : ContinuousOn (fun p : ℝ × ℝ => C (right d) (w.τ p.2)) R :=
    (hc _).comp hy.continuousOn (fun p hp => w.negative _ hp.2)
  have hj (i : ℕ) (e : Bool) :
      Continuous (fun p : ℝ × ℝ => join d K (w.τ p.1) (w.τ p.2) i e) := by
    unfold join
    split_ifs <;> first | exact (hk i e).comp hx | exact (hk i e).comp hy
  have hlegs : Continuous (fun p : ℝ × ℝ =>
      legs (join d K (w.τ p.1) (w.τ p.2)) a b d) := by
    cases d <;> simp only [legs] <;> repeat' first | apply Continuous.mul | apply hj
  have hterm : ContinuousOn (fun p : ℝ × ℝ => term d C K h a b (w.τ p.1) (w.τ p.2)) R := by
    simp only [term,evaluate]
    exact (((continuousOn_const.mul (continuousOn_const.mul hl)).mul
      (continuousOn_const.mul hr)).mul (w.line_continuous hh a b)).mul hlegs.continuousOn
  have hI := hterm.integrableOn_compact (μ := w.measure.prod w.measure)
    (isCompact_Icc.prod isCompact_Icc)
  unfold IntegrableOn at hI
  rw [← Measure.restrict_eq_self_of_ae_mem w.square_support]
  exact hI

end Chart

lemma phase_continuous (l : ℝ) : ContinuousOn (phaseAt l) (Iio 0) := by
  have e : ContinuousOn (fun x : ℝ => Real.log (-x)) (Iio 0) :=
    continuousOn_id.neg.log (fun x hx => neg_ne_zero.mpr (mem_Iio.mp hx).ne)
  exact (continuousOn_const.mul (continuous_ofReal.comp_continuousOn e.neg)).cexp

lemma source_continuous (α Λ : ℝ) {z : ℝ → ℂ} (hz : ContinuousOn z (Iio 0)) (i : Fin 4) :
    ContinuousOn (source α Λ z i) (Iio 0) := by
  fin_cases i <;> simp [source,Action.mixing,Action.cubic,Action.quartic] <;> fun_prop

lemma derivative_continuous (α Λ c l : ℝ) (B : ℂ) (i : Fin 4) :
    ContinuousOn (derivative α Λ c l B scale (phaseAt l) i) (Iio 0) := by
  by_cases e : i = 3
  · rw [e,derivative,Function.update_self]
    have hz := phase_continuous l
    have ha : ContinuousOn (fun x => 1/(scale x:ℂ)) (Iio 0) := by
      simp [scale]
      fun_prop
    unfold Action.mixing
    fun_prop
  · rw [derivative,Function.update_of_ne e]
    exact source_continuous _ _ (phase_continuous _) _

lemma external_continuous (k : ℕ → ℝ) (i : ℕ) (a : Bool) :
    Continuous (fun x => Light.external k x i a) :=
  continuous_iff_continuousAt.mpr fun x => (Light.external_deriv k x i a).continuousAt

def softSlope (k : ℕ → ℝ) (t : ℝ) := Light.slope k t 3

lemma dLeg_continuous (k : ℕ → ℝ) (i : ℕ) (a : Bool) :
    Continuous (fun x => dLeg (Light.external k) (softSlope k) x i a) := by
  by_cases e : i = 3
  · cases a <;> simp [e,dLeg,softSlope,Light.slope,Light.du] <;> fun_prop
  · simp only [dLeg,Function.update_of_ne e]
    exact external_continuous k i a

open Clock.Bulk (Cutoffs)

/-- The positive variable t = −η, used in (3.8) and (3.35). -/
def positive (c : Cutoffs) : Chart :=
  ⟨-c.b,-c.a,Neg.neg,continuous_neg,fun _ hx => neg_neg_of_pos ((neg_pos.mpr c.hb).trans_le hx.1)⟩

/-- The original conformal time variable, used in (C.1). -/
def conformal (c : Cutoffs) : Chart :=
  ⟨c.a,c.b,id,continuous_id,fun _ hx => hx.2.trans_lt c.hb⟩

lemma positive_support (c : Cutoffs) :
    ∀ᵐ p ∂(positive c).measure.prod (positive c).measure, 0 < p.1 ∧ 0 < p.2 := by
  filter_upwards [(positive c).square_support] with p hp
  exact ⟨(neg_pos.mpr c.hb).trans_le hp.1.1,(neg_pos.mpr c.hb).trans_le hp.2.1⟩

variable (w : Cutoffs) (α Λ c l : ℝ) (k : ℕ → ℝ) {r m : ℝ} {h v : ℝ → ℂ}

private lemma heavy_continuous (hh : Clock.InIn.Free r (Clock.Δ m) h v) :
    ContinuousOn h (Iio 0) :=
  fun x hx => (hh.d x hx).continuousAt.continuousWithinAt

/-- Both orientations of (3.8) with no support or integrability hypotheses. -/
theorem direct_finite (hh : Clock.InIn.Free r (Clock.Δ m) h v) :
    let μ := (positive w).measure
    let K := Light.external k
    order μ Neg.neg collapsed (source α Λ (phaseAt l)) K h +
      order μ Neg.neg collapsed (source α Λ (fun t => conj (phaseAt l t))) K h =
    -(α:ℂ)^2/(Λ:ℂ)^4 * ∑ a : Bool, ∑ b : Bool, sign a * sign b * ∫ p,
      (Modes.osc l (p.1/p.2) + Modes.osc (-l) (p.1/p.2)) *
      line (-p.1) (-p.2) a b (heavy (h (-p.1)) (h (-p.2))) *
      legs (join collapsed K (-p.1) (-p.2)) a b collapsed ∂μ.prod μ := by
  have hz : ContinuousOn (fun t => conj (phaseAt l t)) (Iio 0) := (phase_continuous l).star
  exact to_direct α Λ l _ h _ (positive_support w)
    ((positive w).finite_of_continuous _ (source_continuous α Λ (phase_continuous l))
      (external_continuous k) (heavy_continuous hh))
    ((positive w).finite_of_continuous _ (source_continuous α Λ hz)
      (external_continuous k) (heavy_continuous hh))

/-- (3.35) for the fourth leg with the driven background and both mixings. -/
theorem single_finite (hh : Clock.InIn.Free r (Clock.Δ m) h v) :
    let μ := (positive w).measure
    let K := Light.external k
    let B := Clock.χ α l m
    oriented (order μ Neg.neg single (source α Λ (phaseAt l)) K h +
      order μ Neg.neg single (derivative α Λ c l B scale (phaseAt l))
        (dLeg K (softSlope k)) h) =
    oriented (-I*α/(Λ:ℂ)^4 * ∑ a : Bool, ∑ b : Bool, sign a * sign b * ∫ p,
      Modes.osc l (p.1/p.2) * line (-p.1) (-p.2) a b (heavy (h (-p.1)) (h (-p.2))) *
        (K (-p.1) 0 a * K (-p.1) 1 a * K (-p.1) 2 a) *
        (I*α*K (-p.2) 3 b - 2*(1-(c:ℂ))*l*B/scale (-p.2)*softSlope k (-p.2) b) ∂μ.prod μ) :=
  to_single α Λ c l _ scale _ _ h _ (positive_support w)
    ((positive w).finite_of_continuous _ (source_continuous α Λ (phase_continuous l))
      (external_continuous k) (heavy_continuous hh))
    ((positive w).finite_of_continuous _ (derivative_continuous α Λ c l _)
      (dLeg_continuous k) (heavy_continuous hh))

/-- (C.1) before the oscillating soft part is isolated. -/
theorem mixed_finite (hh : Clock.InIn.Free r (Clock.Δ m) h v) :
    let μ := (conformal w).measure
    let K := Light.external k
    let z := phaseAt l
    order μ id squeezed (source α Λ z) K h =
      -I*α/(Λ:ℂ)^2 * ∑ a : Bool, sign a *
        ∫ x, z x * K x 0 a * K x 1 a * mix μ α Λ z K (fun t u => heavy (h t) (h u)) a x ∂μ :=
  to_mixed α Λ (phaseAt l) _ h _
    ((conformal w).finite_of_continuous _ (source_continuous α Λ (phase_continuous l))
      (external_continuous k) (heavy_continuous hh))


/-- Recover the interval integral used by the Green-function reductions. -/
lemma Chart.integral (d : Chart) (hd : d.lo ≤ d.hi) (f : ℝ → ℂ) :
    (∫ x, f x ∂d.measure) =
      ∫ x in d.lo..d.hi, (-1/(d.τ x:ℂ))^4 * f x := by
  have h : Measurable (fun x => ENNReal.ofReal (scale (d.τ x)^4)) :=
    ((measurable_const.div d.continuous.measurable).pow_const 4).ennreal_ofReal
  rw [Chart.measure, integral_withDensity_eq_integral_toReal_smul h
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    Chart.domain, integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hd]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
  simp [scale]

lemma phaseAt_eq (η : ℝ) (hη : η < 0) :
    phaseAt l η = Clock.Bulk.power (Clock.ix l) η := by
  rw [phaseAt,Action.z,Clock.Bulk.power,cpow_def_of_ne_zero
    (ofReal_ne_zero.mpr (neg_pos.mpr hη).ne'),← ofReal_log (neg_pos.mpr hη).le,ofReal_neg]
  congr 1
  ring

/-- SK branches are opposite to the plane-wave sign of the bulk samples. -/
def branchSign (a : Bool) : ℂ := if a then -1 else 1

lemma branch_sq (a : Bool) : branchSign a ^ 2 = 1 := by cases a <;> simp [branchSign]

def leg (k : ℝ) (a : Bool) := Clock.Bulk.external k (branchSign a) (branch_sq a)

lemma external_eq {i : ℕ} (hk : 0 < k i) (a : Bool) (η : ℝ) :
    Light.external k η i a = (leg (k i) a).f η := by
  have hs : (Real.sqrt (2*(k i)^3):ℂ)^2 = 2*(k i:ℂ)^3 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2*(k i)^3)
  have h : (Real.sqrt (2*(k i)^3):ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt (2*(k i)^3) ≠ 0 by positivity)
  have hn := ofReal_ne_zero.mpr hk.ne'
  cases a <;> simp [Light.external, Light.u, leg, Clock.Bulk.external, Clock.Bulk.light,
    Clock.Bulk.plane,Clock.Bulk.extNorm,branchSign,Clock.ix,← Complex.exp_conj]
  all_goals
    field_simp
    rw [← mul_pow,← ofReal_mul,mul_comm ((k i)^3).sqrt,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),hs]
    ring_nf

lemma slope_eq {i : ℕ} (hk : 0 < k i) (a : Bool) {η : ℝ} (hη : η < 0) :
    Light.slope k η i a = (leg (k i) a).v η := by
  have hp := Light.external_deriv k η i a
  rw [show (fun x => Light.external k x i a) = (leg (k i) a).f from
    funext (external_eq k hk a)] at hp
  exact hp.unique ((leg (k i) a).free.d η hη)

end MWZ.Dyson
