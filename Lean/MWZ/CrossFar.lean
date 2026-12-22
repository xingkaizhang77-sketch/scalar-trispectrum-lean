module
public import MWZ.CrossRegular
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open MWZ.Moment (path)
open MWZ.Span
open MWZ.Moment (decay slow positive_path pays damped)
open MWZ.Shore (distant dms face short)
variable {G : Weight 1} (u : ∀ a, Uniform (G a)) (w : ℝ)
def remote := (Window.base Tilt.allTime 1).restrict distant
lemma covered : remote ≤ Window.base (Span.past (-1)) 1 := by
  rw [← Tilt.open_at _ (by norm_num : (-1:ℝ)<0)]
  apply Measure.restrict_mono _ le_rfl
  intro t ht i _
  fin_cases i
  exact le_of_lt (show t 0 < -1 from ht)

include u in
lemma far {V : ℝ → Wave} (hV : decay V) :
    ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, 0<c →
      near (fun x => ∫ t, face (Moment.path m c x.1) (Even.mask G 0 true) w V x t ∂remote) := by
  have hb : (-1:ℝ)<0 := by norm_num
  have := Span.total hb
  let j : Fin 1 := 0
  let a : Signs 1 := ![true]
  have : IsFiniteMeasure remote := isFiniteMeasure_of_le _ covered
  obtain ⟨C,d,hC,g⟩ := ((u a).mul (Spectrum.power j w)).growth hb
  obtain ⟨D,hD,hv⟩ := hV
  let B : ℝ := ((d+1).factorial:ℝ)*Real.exp 1
  let μ := remote
  filter_upwards [eventually_gt_atTop (8*(d+1)),eventually_gt_atTop 1] with m hm hm' c hc
  have z := ((slow hm hc).comp Wedge.ht).const_mul (C * D * B * μ.real univ)
  rw [mul_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [Wedge.both.eventually hv,Wedge.ht.eventually (pays hm' hc),Shore.eventual] with x v e hh
  let h := x.1
  let δ := Moment.path m c h
  have z₀ : 0<h := hh.1.1
  have z₁ : 0<δ/2 := half_pos (positive_path m hc z₀)
  change _ ≤ C*D*B*μ.real univ*(h^((1:ℝ)/8)/(Moment.path m c h/2)^(d+1))
  rw [show C*D*B*μ.real univ*(h^((1:ℝ)/8)/(Moment.path m c h/2)^(d+1)) =
    C*D*h^((1:ℝ)/8)*(B/(δ/2)^(d+1))*μ.real univ by dsimp only [δ];ring]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_mono covered (Span.supp (-1) hb)] with y hy
  have t := v _ (mul_le_mul_of_nonneg_left ((hy j (mem_univ _)).trans hh.2.1.le) z₀.le)
  have l : Rate.weight (δ/2) (y j) true ≤ Rate.weight 1 (h*y j) true := by
    simp only [Rate.weight,ite_true,abs_mul,abs_of_pos z₀,one_mul,Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right e.1 (abs_nonneg _)
  have r := (Rate.pay j z₁ (show 2*(δ/2)≤δ by linarith) y true).trans
    (mul_le_mul_of_nonneg_left l (norm_nonneg _))
  have v' : |y j|^((1:ℝ)/8) ≤ rad y :=
    (Real.rpow_le_rpow (abs_nonneg _) (Span.size y j) (by norm_num : (0:ℝ)≤1/8)).trans
      (Real.rpow_le_self_of_one_le (big y) (by norm_num))
  rw [abs_mul,abs_of_pos z₀,Real.mul_rpow z₀.le (abs_nonneg _)] at t
  have t' := t.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left v' (by positivity)) hD)
  have v₁ := g y hy
  rw [norm_mul] at v₁
  have v₂ := damped (d+1) z₁ e.2 y
  rw [Shore.face,Shore.signed]
  simp only [Tilt.tilt,Even.mask,Matrix.cons_val_zero,ite_true,norm_mul]
  calc
    _ ≤ ‖Tilt.switch (δ/2) y‖ * Rate.weight 1 (h*y j) true *
          ‖G a y‖ * ‖Bulk.power (Δ w) (y j)‖ * ‖V (h*x.2) (h*y j)‖ := by gcongr
    _ = ‖Tilt.switch (δ/2) y‖ * (‖G a y‖ * ‖Bulk.power (Δ w) (y j)‖) *
          (Rate.weight 1 (h*y j) true * ‖V (h*x.2) (h*y j)‖) := by ring
    _ ≤ ‖Tilt.switch (δ/2) y‖ * (C * rad y ^d) * (D * (h^((1:ℝ)/8) * rad y)) := by
        have := Span.pos y
        exact mul_le_mul (mul_le_mul_of_nonneg_left v₁ (norm_nonneg _)) t'
          (by unfold Rate.weight;positivity) (by positivity)
    _ = C*D*h^((1:ℝ)/8) * (‖Tilt.switch (δ/2) y‖ * rad y ^(d+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v₂ (by positivity)


end MWZ.Cross
