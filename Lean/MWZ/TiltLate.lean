module
public import MWZ.TiltHalf
/-! Remove the future surface in each coefficient of the moving-ratio
test, keeping the product of individual real switches. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Span
variable {n : ℕ} {e : ℝ} {G : Weight n} {v : ℝ} {r : Fin n}

def signed (e v : ℝ) (G : Weight n) (r : Fin n) (t : Times n) :=
  switch e t * signedEnd v G r t
def momentValue (e v : ℝ) (G : Weight n) (r : Fin n) :=
  ∫ t, signed e v G r t ∂Window.base allTime n

lemma open_at (b : ℝ) (hb : b < 0) :
    (Window.base allTime n).restrict (region b n) = Window.base (past b) n := by
  have t : allTime.restrict (Iic b) = past b := by
    rw [allTime,Measure.restrict_restrict measurableSet_Iic,
      inter_eq_left.mpr (show Iic b ⊆ Iio 0 from fun _ h => (mem_Iic.mp h).trans_lt hb)]
    exact restrict_withDensity measurableSet_Iic _
  unfold Window.base region
  rw [Measure.restrict_pi_pi]
  exact congrArg (fun m : Measure ℝ => Measure.pi (fun _ : Fin n => m)) t

lemma positive_measure (he : 0<e) (u : ∀ w, Order.acceptable w G)
    (b : ∀ a, Spectrum.Uniform (G a)) (w : Cutoffs) :
    second w e v G r = ∫ t in region w.b n, signed e v G r t ∂Window.base allTime n := by
  have f (a : Signs n) : Integrable (fun t => tilt e G a t * Bulk.power (Δ v) (t r))
      (Window.base (past w.b) n) := by
    have t := Spectrum.integrable
      (Spectrum.moment_reg v r (fun x => regular he.le (u x)) a)
      ((control (G := G) he.le (b a)).mul (Spectrum.power r v)) he (neg_pos.mpr w.hb)
    rw [← tilt_aux he.le]
    rw [neg_neg] at t
    simp only [damp,mul_assoc]
    exact t
  rw [open_at w.b w.hb,second,← integral_finsetSum _ (fun a _ => f a)]
  simp only [signed,signedEnd,tilt,mul_assoc,Finset.mul_sum]

lemma abs_moment (he : 0<e) (he' : e≤1) (u : ∀ w, Order.acceptable w G)
    {j : ℕ} {C : ℝ → ℝ} (c : Degree j C)
    (m : ∀ L : ℝ, 1 ≤ L → ∀ t : Times n, (∀ i, t i ∈ Ico (-L) 0) →
      ‖signedEnd v G r t‖ ≤ C L * majorant L t) :
    Integrable (signed e v G r) (Window.base allTime n) := by
  obtain ⟨A,a,b⟩ := degree_bound c
  apply (env_int.norm.const_mul (A/e^j)).mono'
  · apply meas
    intro w
    have k (i : Signs n) := Spectrum.moment_reg v r u i w
    have h : Continuous (switch (n := n) e) := by unfold switch length;fun_prop
    exact on_box (h.continuousOn.mul (continuousOn_finsetSum _ (fun i _ => k i)))
  · filter_upwards [support n] with t ht
    have y (i : Fin n) : t i ∈ Ico (-rad t) 0 :=
      ⟨neg_le.mp ((neg_le_abs _).trans (Span.size t i)),ht i⟩
    have z : 0 ≤ majorant (rad t) t :=
      Finset.prod_nonneg fun i _ => pow_nonneg (rp (Span.pos t) (ht i)).le _
    rw [signed,norm_mul]
    apply (mul_le_mul_of_nonneg_left (m _ (big t) t y) (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul (b e he he' n t) ((cap_bound t ht).trans (le_abs_self _)) z (by positivity)

lemma endpoint (he : 0<e) (u : ∀ w, Order.acceptable w G)
    (b : ∀ a, Spectrum.Uniform (G a)) (h : Integrable (signed e v G r) (Window.base allTime n))
    (a : ℝ) (ha : a < 0) :
    Tendsto (fun x : ℝ => if hx : 0<x then second ⟨a,-x,ha,neg_lt_zero.mpr hx⟩ e v G r else 0)
       Spectrum.pos0 (𝓝 (momentValue e v G r)) := by
  let F := signed e v G r
  have s (x : ℝ) : MeasurableSet (region (-x) n) := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have t : Tendsto (fun x : ℝ => ∫ y, (region (-x) n).indicator F y ∂Window.base allTime n)
      Spectrum.pos0 (𝓝 (momentValue e v G r)) := by
    unfold momentValue
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h.norm ?_
    · exact .of_forall fun x => h.aestronglyMeasurable.indicator (s x)
    · exact .of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
    · filter_upwards [support n] with y hy
      have m : ∀ᶠ x in Spectrum.pos0, y ∈ region (-x) n := by
        simp only [region,Set.mem_pi,mem_univ,true_implies,eventually_all]
        intro i
        filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr (hy i))] with x hx
        exact le_neg.mpr hx.2.le
      exact tendsto_const_nhds.congr' (m.mono fun _ l => (indicator_of_mem l F).symm)
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [dite_eq_left (mem_Ioi.mp hx),positive_measure he u b,integral_indicator (s x)]
end MWZ.Tilt
