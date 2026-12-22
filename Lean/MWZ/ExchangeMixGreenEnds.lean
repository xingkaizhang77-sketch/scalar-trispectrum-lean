module
public import MWZ.ExchangeMixGreenFlux

/-! At either endpoint the weighted flux has a finite limit by
absolute integrability of its derivative.  Use log-time on each end to
identify that limit from the undifferentiated line. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
variable {A B C Y : Wave}

lemma endpoint {u : ℝ → ℝ} {s : ℝ} {a : ℂ}
    (r : Reg C) (da : ∀ t, t<0 → HasDerivAt A (Y t) t)
    (db : ∀ t, t<0 → HasDerivAt B ((C t - A t)/t) t)
    (du : ∀ x, HasDerivAt u (s*u x) x) (n : ∀ x, u x < 0) (hs : s ≠ 0)
    (la : Tendsto (A ∘ u) atBot (𝓝 a)) (lb : Tendsto (B ∘ u) atBot (𝓝 0))
    (lc : Tendsto (C ∘ u) atBot (𝓝 0)) : a = 0 := by
  have ra : Reg A := fun _ ht => (da _ ht).continuousAt.continuousWithinAt
  have ru : Continuous u := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
  have v : Reg (fun x => (s:ℂ) * (C (u x)-A (u x))) :=
    continuousOn_const.mul ((r.sub ra).comp ru.continuousOn (fun x _ => n x))
  have z := (lc.sub la).const_mul (s:ℂ)
  have e := MWZ.ExchangeAbel.limit_deriv lb z v (by
    intro x _
    apply ((db _ (n x)).scomp _ (du x)).congr_deriv
    simp only [real_smul,ofReal_mul,Function.comp_apply]
    field_simp [ofReal_ne_zero.mpr (n x).ne])
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (ofReal_ne_zero.mpr hs))).symm

lemma weighted_zero
    (r : Reg C) (da : ∀ t, t<0 → HasDerivAt A (Y t) t)
    (db : ∀ t, t<0 → HasDerivAt B ((C t - A t)/t) t)
    (b₁ : Tendsto B atBot (𝓝 0)) (c₁ : Tendsto C atBot (𝓝 0))
    (b₂ : Tendsto B future (𝓝 0)) (c₂ : Tendsto C future (𝓝 0))
    (i : IntegrableOn Y (Iio 0)) :
    (∫ t in Iio (0:ℝ), Y t) = 0 := by
  have eq {x y : ℝ} (hx : x<0) (hy : y<0) :
      (∫ t in x..y, Y t) = A y - A x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ ht => da _ (negInterval hx hy ht))
      (intervalIntegrable_iff.mpr (i.mono_set (uIoc_subset_uIcc.trans (negInterval hx hy))))
  have u := intervalIntegral_tendsto_integral_Iic (-1:ℝ)
    (i.mono_set (Iic_subset_Iio.mpr neg_one_lt_zero)) (tendsto_id (x:=atBot))
  have past : Tendsto A atBot (𝓝 (A (-1) - ∫ t in Iic (-1:ℝ), Y t)) := by
    apply (u.const_sub (A (-1))).congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    rw [id_eq,eq hx neg_one_lt_zero,sub_sub_cancel]
  let f : ℝ → ℝ := fun x => -Real.exp (-x)
  let g : ℝ → ℝ := fun x => -Real.exp x
  have nf (x) : f x<0 := neg_lt_zero.mpr (Real.exp_pos _)
  have ng (x) : g x<0 := neg_lt_zero.mpr (Real.exp_pos _)
  have tf : Tendsto f atBot atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  have tg : Tendsto g atBot future := by
    refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr (.of_forall ng)⟩
    simpa only [neg_zero] using Real.tendsto_exp_atBot.neg
  have df (x) : HasDerivAt f ((-1)*f x) x := by
    simpa [f] using! ((hasDerivAt_id' x).neg.exp.neg)
  have dg (x) : HasDerivAt g (1*g x) x := by simpa [g] using! (Real.hasDerivAt_exp x).neg
  rw [endpoint r da db df nf (by norm_num) (past.comp tf) (b₁.comp tf) (c₁.comp tf)] at past
  have w : Tendsto (fun x => (f x,g x)) atBot Tilt.ends := tf.prodMk tg
  have lim := ((ExchangeDirect.release_on i).comp w).add (past.comp tf)
  rw [add_zero] at lim
  apply endpoint r da db dg ng one_ne_zero _ (b₂.comp tg) (c₂.comp tg)
  apply lim.congr
  intro x
  simp only [Function.comp_apply,eq (nf x) (ng x),sub_add_cancel]

end MWZ.ExchangeSqueezed
