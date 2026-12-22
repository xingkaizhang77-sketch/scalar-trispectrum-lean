module
public import MWZ.PastKernel
/-! Compare the right moment on the full negative orthant with the limit
of moments with a common late cutoff. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Span MWZ.Spectrum MWZ.Tilt
variable {n : ℕ} {e : ℝ} {G : Weight n} {v : ℝ} {r : Fin n}

lemma late (f : Times n → ℂ) (h : Integrable f (Window.base allTime n)) :
    Tendsto (fun x : ℝ => ∫ y, f y ∂Window.base (past (-x)) n)
      pos0 (𝓝 (∫ y, f y ∂Window.base allTime n)) := by
  have s (x : ℝ) : MeasurableSet (region (-x) n) := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have t : Tendsto (fun x : ℝ => ∫ y, (region (-x) n).indicator f y ∂Window.base allTime n)
      pos0 (𝓝 (∫ y, f y ∂Window.base allTime n)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h.norm ?_
    · exact .of_forall fun x => h.aestronglyMeasurable.indicator (s x)
    · exact .of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
    · filter_upwards [Tilt.support n] with y hy
      have m : ∀ᶠ x in pos0, y ∈ region (-x) n := by
        simp only [region,Set.mem_pi,mem_univ,true_implies,eventually_all]
        intro i
        filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr (hy i))] with x hx
        exact le_neg.mpr hx.2.le
      exact tendsto_const_nhds.congr' (m.mono fun _ l => (indicator_of_mem l f).symm)
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [integral_indicator (s x),open_at _ (neg_lt_zero.mpr (mem_Ioi.mp hx))]

lemma majorize (he : 0<e) (y : Times n) :
    ‖simple e ‖y‖‖ ≤ ‖switch (min 1 (e/(n+1))) y‖ := by
  have h : Tilt.length y ≤ ((n:ℝ)+1)*‖y‖ := by
    calc
      _ ≤ ∑ _ : Fin n, ‖y‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm y i
      _ = (n:ℝ)*‖y‖ := by simp
      _ ≤ _ := by nlinarith [norm_nonneg y]
  rw [simple_norm,switch,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,neg_le_neg_iff]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ min (1:ℝ) (e/(n+1)))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0<(n:ℝ)+1)).mp (min_le_right _ _))
    (norm_nonneg _)

def endAt (f : ℝ → ℝ → ℂ) (e v : ℝ) (G : Weight n) (r : Fin n) :=
  laplace f (Window.base allTime n) (signedEnd v G r) e

def Compares (F : InIn.Reg) (A B : ℝ → ℂ) : Prop :=
  (∀ e, 0<e → Tendsto (F e) pos0 (𝓝 (B e))) ∧
  (∀ t : ℝ, 0<t → HasDerivAt (fun t : ℝ => t * A t⁻¹) (B t⁻¹) t)

theorem pure_int (u : ∀ w, Order.acceptable w G)
    {j : ℕ} {C : ℝ → ℝ} (c : Degree j C)
    (m : ∀ L : ℝ, 1 ≤ L → ∀ t : Times n, (∀ i, t i ∈ Ico (-L) 0) →
      ‖signedEnd v G r t‖ ≤ C L * majorant L t) :
    ∀ e : ℝ, 0 < e → Integrable (fun t => simple e ‖t‖ * signedEnd v G r t)
      (Window.base allTime n) := by
  have g : AEStronglyMeasurable (signedEnd v G r) (Window.base allTime n) := by
    apply meas
    exact fun w => on_box (continuousOn_finsetSum _ (fun a _ => moment_reg v r u a w))
  have h (e : ℝ) (he : 0<e) : Integrable (fun t => simple e ‖t‖ * signedEnd v G r t)
      (Window.base allTime n) := by
    have s : 0 < min 1 (e/((n:ℝ)+1)) := by positivity
    apply (abs_moment s (min_le_left _ _) u c m).mono
    · exact (show Continuous (fun y : Times n => simple e ‖y‖) by unfold simple;fun_prop).aestronglyMeasurable.mul g
    · exact .of_forall fun t => by
        rw [Tilt.signed,norm_mul,norm_mul]
        exact mul_le_mul_of_nonneg_right (majorize he t) (norm_nonneg _)
  exact h

theorem compareEnd (u : ∀ w, Order.acceptable w G) (b : ∀ a, Spectrum.Uniform (G a))
    {j : ℕ} {C : ℝ → ℝ} (c : Degree j C)
    (m : ∀ L : ℝ, 1 ≤ L → ∀ t : Times n, (∀ i, t i ∈ Ico (-L) 0) →
      ‖signedEnd v G r t‖ ≤ C L * majorant L t) :
    Compares (openEnd G r v) (fun e => endAt simple e v G r) (fun e => endAt damping e v G r) := by
  have g : AEStronglyMeasurable (signedEnd v G r) (Window.base allTime n) := by
    apply meas
    exact fun w => on_box (continuousOn_finsetSum _ (fun a _ => moment_reg v r u a w))
  have h := pure_int u c m
  refine ⟨?_,fun t ht => (differentiable g h t ht).2⟩
  intro e he
  have d := (differentiable g h e⁻¹ (inv_pos.mpr he)).1
  simp only [inv_inv] at d
  apply (late _ d).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have j (a : Signs n) := Spectrum.integrable (moment_reg v r u a) ((b a).mul (Spectrum.power r v)) he (mem_Ioi.mp hx)
  unfold openEnd Spectrum.full
  rw [← integral_finsetSum _ (fun a _ => j a)]
  simp only [Spectrum.weighted,Spectrum.raw,signedEnd,Finset.mul_sum]
end MWZ.Past
