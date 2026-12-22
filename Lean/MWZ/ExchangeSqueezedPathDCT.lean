module
public import MWZ.ExchangeSqueezedPathBounds

/-! The soft line need not converge when its two phases wind. A uniform
bound for it suffices after subtracting the two hard weights. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.External MWZ.Spectrum
open MWZ.FiniteCollapsed MWZ.ExchangeBox MWZ.Span Clock.Bulk.SoftRetarded

variable {n : ℕ} {p : Model} {P : Bool → Wave} {e x : ℝ}
  {F G A : Times n → Wave}

lemma clippedBound (he : 0<e) (hx : 0<x) (a : Major F) :
    ∃ C : ℝ, ∀ᶠ k in pos0,
      Integrable (Spectrum.weighted e (fun t => F t k)) (Window.base (past (-x)) n) ∧
      ∀ᵐ t ∂Window.base (past (-x)) n, ‖Spectrum.weighted e (fun t => F t k) t‖ ≤ C := by
  obtain ⟨K,j,hK,H⟩ := a
  obtain ⟨M,hM,u⟩ := survivor (n := n) he j
  have hneg := neg_lt_zero.mpr hx
  refine ⟨K*M,?_⟩
  filter_upwards [H] with k hk
  refine ⟨Spectrum.integrable hk.1 ⟨K,j,hK,hk.2⟩ he hx,?_⟩
  filter_upwards [supp _ hneg] with t ht
  unfold Spectrum.weighted
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (hk.2 t _ hneg ht) (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (u t) hK

lemma dominated (he : 0<e) (hx : 0<x)
    (f : Major F) (g : Major G) (a : Major A)
    (point : ∀ t, Tilt.neg t → Tendsto (fun k => F t k - G t k) pos0 (𝓝 0)) :
    Tendsto (fun k => Spectrum.full (fun t => F t k * A t k) e x -
      Spectrum.full (fun t => G t k * A t k) e x) pos0 (𝓝 0) := by
  obtain ⟨B,b⟩ := clippedBound he hx (f.mul a)
  obtain ⟨C,c⟩ := clippedBound he hx (g.mul a)
  obtain ⟨K,j,_,H⟩ := a
  have neg := neg_lt_zero.mpr hx
  have := Span.total neg
  let m := Window.base (past (-x)) n
  let Y := fun k => Spectrum.weighted e (fun t => F t k * A t k)
  let Z := fun k => Spectrum.weighted e (fun t => G t k * A t k)
  have d : Tendsto (fun k => ∫ t, Y k t - Z k t ∂m) pos0 (𝓝 0) := by
    rw [← integral_zero (μ := m) (G := ℂ)]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (integrable_const (B+C)) ?_
    · filter_upwards [b,c] with k h w using
        h.1.aestronglyMeasurable.sub w.1.aestronglyMeasurable
    · filter_upwards [b,c] with k h w
      filter_upwards [h.2,w.2] with t h₁ h₂ using
        (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    filter_upwards [supp _ neg] with t ht
    have u := point t (fun l => (inside neg ht l).2)
    have r : Tendsto (fun k => (F t k - G t k)*A t k) pos0 (𝓝 0) := by
      have D := u.norm.mul_const (K * rad t^j)
      rw [norm_zero,zero_mul] at D
      apply squeeze_zero_norm' _ D
      filter_upwards [H] with k hk
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hk.2 t _ neg ht) (norm_nonneg _)
    have z := r.const_mul (damping e ‖t‖)
    rw [mul_zero] at z
    exact z.congr' (.of_forall fun k => by simp only [Y,Z,Spectrum.weighted];ring)
  apply d.congr'
  filter_upwards [b,c] with k h w using integral_sub h.1 w.1

lemma waveMajor (hp : Physical p P) (b : Bool) (l : Fin n) :
    Major (fun t k => External.measured p P b k (t l)) := by
  obtain ⟨C,h⟩ := gap_bound p.l p.m p.c (hp.growth b) (hp.asymptote b)
  have r : Major (fun t k => gap p.l p.m p.c (P b) (k*t l)) := by
    refine ⟨max C 0,0,le_max_right _ _,?_⟩
    filter_upwards [self_mem_nhdsWithin] with k hk
    refine ⟨fun _ => (gap_cont p.l p.m p.c (hp.growth b).1).comp
      (continuous_const.mul (continuous_apply l)).continuousOn
      (fun _ ht => mul_neg_of_pos_of_neg hk (Boxes.negative ht l)),?_⟩
    intro t a ha ht
    rw [pow_zero,mul_one]
    exact (h _ (mul_neg_of_pos_of_neg (mem_Ioi.mp hk) (inside ha ht l).2)).trans (le_max_left _ _)
  have scale : Major (fun t _ => Bulk.power (3/2) (t l)) := by
    simpa [Δ,ix] using times_power l 0
  have phase (v : ℝ) : Major (fun (_ : Times n) k => External.channel p k v) := by
    refine ⟨‖pref p * p.c * BD.g p.l p.m v‖,0,norm_nonneg _,?_⟩
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact ⟨fun _ => continuousOn_const,fun _ _ _ _ => by
      rw [External.channel,norm_mul,amp_unit _ hk,pow_zero]⟩
  have term (u : Bool) := (phase (index p.m u)).mul (times_power l (index p.m u))
  have c : Major (fun (_ : Times n) _ => pref p) :=
    fixed (fun _ => continuousOn_const) (Uniform.const _)
  apply (((term true).add (term false)).add (c.mul (scale.mul r))).congr
  filter_upwards [self_mem_nhdsWithin] with k hk
  intro t ht
  rw [External.expand p P b hk (ht l),Fintype.sum_bool]

lemma pedestalMajor (p : Model) (l : Fin n) :
    Major (fun t _ => particular p 1 (t l)) := by
  have v : Major (fun t _ => Bulk.power (ix (-p.l)) (t l)) := by
    apply fixed (fun _ => Boxes.compose (fun t ht =>
      (power_deriv _ t ht).continuousAt.continuousWithinAt) l)
    refine ⟨1,0,one_pos.le,fun y b hb hy => ?_⟩
    change ‖Bulk.power (ix (-p.l)) (y l)‖ ≤ _
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (inside hb hy l).2)]
    simp [ix]
  have c (z : ℂ) : Major (fun (_ : Times n) _ => z) :=
    fixed (fun _ => continuousOn_const) (Uniform.const _)
  exact (c (pref p)).mul (v.mul (c _))

end MWZ.ExchangeSqueezed
