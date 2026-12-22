module
public import MWZ.ExchangeModeDecay

/-! Normalize the mixed-line equation by one power of conformal time
and bootstrap the remainder using the inverse-square potential. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeMode
open MWZ.ExchangeAbel

variable {U V F : Wave} {n : ℕ} {D : ℂ}

def normal (U : Wave) (t : ℝ) := U t / t
def rate (U V : Wave) (t : ℝ) := V t / t - U t/(t:ℂ)^2
def rhs (U F : Wave) (D : ℂ) (t : ℝ) :=
  F t / t + (2-D*(3-D))*normal U t

lemma reduce (eq : Equation 1 D U V F) :
    Harmonic (normal U) (rate U V) (rhs U F D) := by
  constructor
  · intro x hx
    have m := ofReal_ne_zero.mpr hx.ne
    apply ((eq.first _ hx).div (dreal x) m).congr_deriv
    rw [rate]
    field_simp
  intro x hx
  have m := ofReal_ne_zero.mpr hx.ne
  apply (((eq.second _ hx).div (dreal x) m).sub
    ((eq.first _ hx).div ((dreal x).pow 2) (pow_ne_zero _ m))).congr_deriv
  simp only [rhs,normal,Pi.pow_apply,potential,one_mul]
  field_simp
  ring

lemma lift_decay (h : Decay (n+1) (normal U)) : Decay n U := by
  have e : (fun t : ℝ => (t:ℂ)) =O[atBot] fun t => -t :=
    IsBigO.of_bound 1 (.of_forall fun _ => by simp)
  apply (IsBigO.mul h e).congr'
  · filter_upwards [eventually_lt_atBot 0] with t ht
    exact div_mul_cancel₀ _ (ofReal_ne_zero.mpr ht.ne)
  filter_upwards [eventually_lt_atBot 0] with t ht
  rw [pow_succ,mul_inv,inv_mul_cancel_right₀ (neg_ne_zero.mpr ht.ne)]

theorem recover (eq : Equation 1 D U V F)
    (h : Tendsto (normal U) atBot (𝓝 0)) (g : Decay n F) : Decay (n+1) U := by
  have b := reduce eq
  have r (k : ℕ) (hk : k≤n+2) : Decay k (normal U) := by
    induction k with
    | zero => exact Decay.zero (h.isBigO_one ℝ)
    | succ j ih =>
      exact b.improve h (((g.byTime).lower (show j≤n+1 by omega)).add
        ((ih (by omega)).scale (2-D*(3-D))))
  exact lift_decay (r (n+2) le_rfl)

end MWZ.ExchangeMode
