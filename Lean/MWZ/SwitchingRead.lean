module
public import MWZ.SwitchingTerminal
/-! Convergence of each of the four upper-surface integrals on a BD ray. All masses are finite and the inner switch is allowed to be identically zero. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switching
open MWZ.LogPlane MWZ.Window MWZ.Pure
set_option maxHeartbeats 1000000
variable {B A θ φ t e d : ℝ} {w : Cutoffs} {j : Vec}

open MWZ.Sector
variable (p : Model) (j : Vec) (w : Cutoffs) (θ : ℝ) (b y : Bool)
def leafBody (d t : ℝ) :=
  node (ray w θ) b (LogPlane.mix p b d false j y) t *
    Ray.good b (mag j) p.m ((ray w θ).z b t)

def full (b y : Bool) := ∫ t, leafBody p j w θ b y 0 t ∂Span.past w.b

lemma leafBody_factor (d t : ℝ) :
    leafBody p j w θ b y d t = exp (d*eta ((ray w θ).z b t)) * leafBody p j w θ b y 0 t := by
  simp only [leafBody,node,LogPlane.mix,volumeTerm,ofReal_zero,zero_mul,exp_zero]
  ring

lemma body_cont (d : ℝ) : ContinuousOn (leafBody p j w θ b y d) (Icc w.a w.b) := by
  have g := (ray w θ).continuous b
  exact (((ray w θ).jac_cont b).mul
    ((LogPlane.mix p b d false j y).diff.continuous.comp_continuousOn g)).mul
      ((good_diff b (mag j) p.m).continuous.comp_continuousOn g)

lemma body_clip (x d : ℝ) :
    leafBody p j (Sector.clip w x) θ b y d = leafBody p j w θ b y d := rfl

lemma measure_clip (x : ℝ) :
    (Span.past w.b).restrict (Icc (Sector.clip w x).a w.b) = window (Sector.clip w x) := by
  rw [Span.past,restrict_withDensity measurableSet_Icc,Measure.restrict_restrict_of_subset
    (show Icc (Sector.clip w x).a w.b ⊆ Iic w.b from fun _ u => u.2)]
  rfl

variable {j : Vec} {θ : ℝ} (h : Allowed θ θ) (hj : 0<mag j)
include h hj in
lemma body_uniform :
    ∃ C : ℝ, 0≤C ∧ ∀ x d : ℝ, 0≤d → ∀ t∈Icc (Sector.clip w x).a w.b, ‖leafBody p j w θ b y d t‖ ≤ C := by
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  obtain ⟨A,n,u⟩ := Ray.uniform hm
  obtain ⟨C,c,L⟩ := Pure.last (b:=w.b) h n p b false le_rfl hj y
  refine ⟨C,c,fun x d hd t ht => ?_⟩
  rw [← body_clip _ _ _ _ _ _ x,leafBody_factor,← diag,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (contracting h b hd ht)).trans
  rw [leafBody,← diag,norm_mul]
  apply le_trans _ (L (Sector.clip w x) rfl t ht)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (oneEnd (w:=Sector.clip w x) h hm n hj (u hj) b ht).1.trans
  exact le_mul_of_one_le_right (nn n _) (Real.one_le_exp_iff.mpr
    (mul_nonneg (mul_nonneg (by positivity) h.pos.le) (sub_nonneg.mpr ht.2)))

include h hj in
theorem read_one (D : ℝ → ℝ) (hD : Tendsto D atBot (𝓝[≥] (0:ℝ))) :
    Integrable (leafBody p j w θ b y 0) (Span.past w.b) ∧
    Tendsto (fun x => endIntegral (ray (Sector.clip w x) θ) b (mag j) p.m (LogPlane.mix p b (D x) false j y))
      atBot (𝓝 (full p j w θ b y)) := by
  have := Span.total w.hb
  let μ := Span.past w.b
  let f := fun x => (Icc (Sector.clip w x).a w.b).indicator (leafBody p j w θ b y (D x))
  obtain ⟨C,c,q⟩ := body_uniform p w b y h hj
  obtain ⟨u,v⟩ := tendsto_nhdsWithin_iff.mp hD
  have m (x : ℝ) : AEStronglyMeasurable (f x) μ := by
    have z : ContinuousOn (leafBody p j w θ b y (D x)) (Icc (Sector.clip w x).a w.b) :=
      body_cont p j (Sector.clip w x) θ b y (D x)
    exact ((z.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc).aestronglyMeasurable
  have l : ∀ᵐ t ∂μ, Tendsto (fun x => f x t) atBot (𝓝 (leafBody p j w θ b y 0 t)) := by
    have r : ∀ᵐ t ∂μ, t ∈ Iic w.b :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Iic)
    filter_upwards [r] with t ht
    have z := ((continuous_ofReal.continuousAt.tendsto.comp u).mul_const
      (eta ((ray w θ).z b t))).cexp.mul_const (leafBody p j w θ b y 0 t)
    simp only [ofReal_zero,zero_mul,exp_zero,one_mul] at z
    apply z.congr'
    filter_upwards [eventually_le_atBot t] with x hx
    have j1 : t ∈ Icc (Sector.clip w x).a w.b := ⟨(min_le_left _ _).trans hx,ht⟩
    rw [show f x t = _ from indicator_of_mem j1 _]
    exact (leafBody_factor p j w θ b y (D x) t).symm
  have bound : ∀ᶠ x in atBot, ∀ᵐ t ∂μ, ‖f x t‖ ≤ C := by
    filter_upwards [v] with x hx
    apply Eventually.of_forall
    intro t
    unfold f
    by_cases ht : t∈Icc (Sector.clip w x).a w.b
    · rw [indicator_of_mem ht]; exact q x _ hx _ ht
    · rw [indicator_of_notMem ht,norm_zero];exact c
  have i : Integrable (fun _ : ℝ => C) μ := integrable_const _
  constructor
  · apply i.mono' (aestronglyMeasurable_of_tendsto_ae atBot m l)
    filter_upwards [l] with t ht
    apply le_of_tendsto ht.norm
    filter_upwards [v] with x hx
    unfold f
    by_cases ht : t∈Icc (Sector.clip w x).a w.b
    · rw [indicator_of_mem ht];exact q x _ hx _ ht
    · rw [indicator_of_notMem ht,norm_zero];exact c
  · apply (tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall m) bound i l).congr'
    filter_upwards with x
    unfold f μ
    rw [integral_indicator measurableSet_Icc,measure_clip]
    rfl
end MWZ.Switching
