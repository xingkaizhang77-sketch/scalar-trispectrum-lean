module
public import MWZ.OrdersWindowed

/-! Projection onto a homogeneous hard solution. The strict triangle
inequalities exclude the singular frequency of the Green recurrence. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.Spectrum (pos0)
open MWZ.Window MWZ.External

open MWZ.ExchangeAbel (entry pw moment Growth low_tendsto green low mid)
open MWZ.ExchangeSurface
variable {u du : Wave} {z w : ℂ} {r m s C : ℝ}

lemma growth (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m≠0) :
    ∃ C : ℝ, Growth u (3/2) C := by
  obtain ⟨K,k,f⟩ := Initial.mode_growth hu bd hm
  refine ⟨K, fun x hx => (hu.d x hx).continuousAt.continuousWithinAt,k,?_⟩
  intro x hx
  have v := neg_pos.mpr (ExchangeAbel.neg hx)
  have h := (f (-x) v).1
  rw [Initial.H,norm_div,norm_real,neg_neg,Real.norm_eq_abs,abs_of_neg (ExchangeAbel.neg hx),
    div_le_iff₀ v,Real.sqrt_eq_rpow,mul_assoc,←Real.rpow_add_one v.ne'] at h
  norm_num at h ⊢
  exact h

def edge (w : ℂ) (e : ℝ) := w+e
lemma shifted (h : w.re=0) {e : ℝ} (he : 0<e) : 0<(edge w e).re := by simp [edge,h,he]

lemma convergent (hu : Free r (Δ m) u du) (g : Growth u (3/2) C)
    (hz : z.re ≤ -3/2) (hw : w.re=0) (hn : (r:ℂ)^2+w^2≠0) (n : ℕ) :
    ∃ X, Tendsto (fun e => moment n z (edge w e) u) pos0 (𝓝 X) := by
  have t : Tendsto (edge w) pos0 (𝓝 w) := by
    simpa [edge] using! ((continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).const_add w
  have d : ∀ᶠ e in pos0, 0 ≤ (edge w e).re :=
    Eventually.mono self_mem_nhdsWithin fun e he => (shifted hw (mem_Ioi.mp he)).le
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨_,low_tendsto g (by linarith) t d⟩
  | one =>
    refine ⟨_, ((low_tendsto g (z:=z+1) (by simp;linarith) t d).neg).congr' ?_⟩
    filter_upwards with e
    rw [ExchangeAbel.moment,ExchangeAbel.moment,← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp only [ExchangeAbel.entry,pw,Bulk.power,cpow_add _ _ (ofReal_ne_zero.mpr
      (neg_pos.mpr (ExchangeAbel.neg hx)).ne'),cpow_one]
    simp only [ofReal_neg]
    ring
  | more n a b =>
    obtain ⟨x,f⟩ := a
    obtain ⟨y,j⟩ := b
    have eq : ExchangeAbel.Equation r (Δ m) u du (fun _ => 0) :=
      ⟨hu.d,fun x hx => by simpa only [zero_add] using hu.dd x hx⟩
    have z₁ : Continuous (fun W => ExchangeAbel.flux n z W u du (-1)) := by
      unfold ExchangeAbel.flux pw;fun_prop
    have z₂ : Continuous (mid n z) := by unfold mid;fun_prop
    have den := (t.pow 2).const_add ((r:ℂ)^2)
    have a := ((((f.const_mul (ExchangeAbel.low n z (Δ m))).neg.sub (((z₂.tendsto w).comp t).mul j)).sub
      ((z₁.tendsto w).comp t)).div den hn)
    refine ⟨_,a.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,den.eventually (eventually_ne_nhds hn)] with e he h
    have i : IntegrableOn (ExchangeAbel.entry n z (edge w e) (fun _ => 0)) (Iic (-1)) := by
      rw [show ExchangeAbel.entry n z (edge w e) (fun _ => 0) = (fun _ => 0) by funext; simp [ExchangeAbel.entry]]
      exact integrableOn_zero
    have v := green eq g (shifted hw (mem_Ioi.mp he)) i
    have y₀ : moment n z (edge w e) (fun _ => 0) = 0 := by simp [ExchangeAbel.moment,show ExchangeAbel.entry n z (edge w e) (fun _ => 0) = (fun _ => 0) by funext; simp [ExchangeAbel.entry]]
    rw [y₀,zero_sub] at v
    dsimp only [Function.comp_apply,Pi.div_apply]
    rw [div_eq_iff h]
    linear_combination v

end MWZ.Orders.Windowed
