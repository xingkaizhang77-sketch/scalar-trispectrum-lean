module
public import MWZ.CrossPay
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
variable {n m : ℕ} {c : ℝ} {G : Weight n} (j : Fin n) (w : ℝ) {V : ℝ → Wave}

/-- Growth of the *summed* SK kernel as the integration window expands. -/
def controlled (G : Weight n) (i : Fin n) (d : ℕ) :=
  ∃ C : ℝ → ℝ, Tilt.Degree d C ∧ ∀ L : ℝ, 1 ≤ L → ∀ t : Times n, (∀ i, t i ∈ Ico (-L) 0) →
    ‖Tilt.signedEnd 0 G i t‖ ≤ C L * majorant L t

variable {d : ℕ} (hm : 8*(d+1)<m) (hc : 0<c)

include hm hc in
lemma major (H : Moment.decay V) (U : controlled G j d) :
    ∃ A : ℝ, ∀ᶠ x : ℝ × ℝ in Wedge.joint, ∀ᵐ t ∂Window.base Tilt.allTime n,
      ‖Shore.integr (Moment.path m c x.1) G j w V x t‖ ≤
      A * (x.1^((1:ℝ)/8)/(Moment.path m c x.1/2)^(d+1)) * ‖Tilt.env t‖ := by
  obtain ⟨C,u,hC⟩ := U
  obtain ⟨A,hA,g⟩ := Tilt.degree_bound (u.mul Tilt.Degree.var)
  obtain ⟨D,hD,v⟩ := H
  refine ⟨D*A,?_⟩
  filter_upwards [Wedge.start,Wedge.ht.eventually (Moment.pays (by omega : 1<m) hc),
    Wedge.both.eventually v] with x hx e hv
  let δ := Moment.path m c x.1
  have hd : 0<δ := Moment.positive_path m hc hx.1
  have z₁ := half_pos hd
  have z₀ := hx.1
  filter_upwards [Tilt.support n] with t ht
  by_cases z : t ∈ Span.region x.2 n
  · have u₁ := hv _ (mul_le_mul_of_nonneg_left (z j (mem_univ _)) z₀.le)
    have r := pay j z₀ e.1 t hd
    have v' : |t j|^((1:ℝ)/8) ≤ rad t :=
      (Real.rpow_le_rpow (abs_nonneg _) (Span.size t j) (by norm_num : (0:ℝ)≤1/8)).trans
        (Real.rpow_le_self_of_one_le (big t) (by norm_num))
    rw [abs_mul,abs_of_pos z₀,Real.mul_rpow z₀.le (abs_nonneg _)] at u₁
    have t' := u₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left v' (by positivity)) hD)
    have y (i : Fin n) : t i ∈ Ico (-rad t) 0 :=
      ⟨neg_le.mp ((neg_le_abs _).trans (Span.size t i)),ht i⟩
    have zp : 0 ≤ majorant (rad t) t :=
      Finset.prod_nonneg fun i _ => pow_nonneg (rp (Span.pos t) (ht i)).le _
    have a : ‖Tilt.signedEnd w G j t‖ = ‖Tilt.signedEnd 0 G j t‖ := by
      simp only [Tilt.signedEnd,← Finset.sum_mul,norm_mul,Bulk.power,
        norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (ht j))]
      simp [Δ,ix]
    have s := hC _ (big t) t y
    have s' := (norm_nonneg _).trans s
    have b := mul_le_mul (g _ z₁ e.2 n t) ((Tilt.cap_bound t ht).trans (le_abs_self _))
      zp (by positivity)
    have := Span.pos t
    rw [Shore.integr,indicator_of_mem z,Tilt.signed,norm_mul,norm_mul,a]
    calc
      _ ≤ ‖Tilt.switch (δ/2) t‖ * Rate.weight 1 (x.1*t j) true * ‖Tilt.signedEnd 0 G j t‖ *
         ‖V (x.1*x.2) (x.1*t j)‖ := by gcongr
      _ = ‖Tilt.switch (δ/2) t‖ * ‖Tilt.signedEnd 0 G j t‖ *
        (Rate.weight 1 (x.1*t j) true * ‖V (x.1*x.2) (x.1*t j)‖) := by ring
      _ ≤ ‖Tilt.switch (δ/2) t‖ * (C (rad t) * majorant (rad t) t) *
        (D * (x.1^((1:ℝ)/8) * rad t)) := mul_le_mul
          (mul_le_mul_of_nonneg_left s (norm_nonneg _)) t' (by unfold Rate.weight; positivity) (by positivity)
      _ = D*x.1^((1:ℝ)/8) * (‖Tilt.switch (δ/2) t‖ * (C (rad t) * rad t) * majorant (rad t) t) := by ring
      _ ≤ D*x.1^((1:ℝ)/8) * (A/(δ/2)^(d+1) * |Tilt.env t|) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by rw [Real.norm_eq_abs]; unfold δ; ring
  · rw [Shore.integr,indicator_of_notMem z,norm_zero]
    change 0 ≤ D*A * (x.1^((1:ℝ)/8)/(δ/2)^(d+1)) * ‖Tilt.env t‖
    positivity

include hm hc in
lemma small (hg : ∀ W, Order.acceptable W G) (u : ∀ a, Uniform (G a))
    (R : Shore.Ready V) (H : Moment.decay V) (U : controlled G j d) :
    Tendsto (fun x : ℝ × ℝ => Shore.row (Moment.path m c x.1) G j w V x) Wedge.joint (𝓝 0) := by
  obtain ⟨A,g⟩ := major j w hm hc H U
  have L := (((Moment.slow hm hc).comp Wedge.ht).const_mul A).mul_const
    (∫ t : Times n, ‖Tilt.env t‖ ∂Window.base Tilt.allTime n)
  rw [mul_zero,zero_mul] at L
  apply squeeze_zero_norm' _ L
  filter_upwards [convert_row (by omega : 1<m) hc hg u j w R,g] with x hx v
  rw [← hx.2]
  exact (norm_integral_le_of_norm_le (Tilt.env_int.norm.const_mul _) v).trans_eq (integral_const_mul _ _)

end MWZ.Cross
