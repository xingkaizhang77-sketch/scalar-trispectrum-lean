module
public import MWZ.ExchangeModeTail

/-! A residual source of order t^(-n) implies a residual solution
of order t^(-n-1), provided the incoming homogeneous mode is removed.
Both traveling-wave components are controlled via their derivatives. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeMode
open MWZ.ExchangeAbel

variable {F G H : Wave} {n m : ℕ} {u : ℂ}

lemma Decay.zero (h : pastBound F) : Decay 0 F := by simpa only [Decay,pow_zero,inv_one] using h
lemma Decay.bound (h : Decay 0 F) : pastBound F := by simpa only [Decay,pow_zero,inv_one] using h

lemma Decay.lower (h : Decay n F) (k : m ≤ n) : Decay m F := by
  refine IsBigO.trans h (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_le_atBot (-1:ℝ)] with x hx
  have p : 1≤ -x := by linarith
  simp only [Real.norm_eq_abs,abs_inv,abs_pow,one_mul]
  have ha := p.trans (le_abs_self (-x))
  exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le ha) m)
    (pow_le_pow_right₀ ha k) |>.trans_eq (by simp) |>.trans' (by simp)

lemma Decay.division (h : Decay n F) (m : ℕ) : Decay (n+m) (fun t : ℝ => F t / (t:ℂ)^m) := by
  have v : Decay m (fun t : ℝ => ((t:ℂ)^m)⁻¹) := by
    apply IsBigO.of_bound 1
    exact .of_forall fun x => by simp
  simpa only [Decay,pow_add,mul_inv,div_eq_mul_inv] using IsBigO.mul h v

lemma Decay.byTime (h : Decay n F) : Decay (n+1) (fun t : ℝ => F t / (t:ℂ)) := by
  simpa only [pow_one] using h.division 1

lemma Decay.sub (h : Decay n F) (w : Decay n G) : Decay n (fun t => F t - G t) :=
  IsBigO.sub h w
lemma Decay.add (h : Decay n F) (w : Decay n G) : Decay n (fun t => F t + G t) :=
  IsBigO.add h w
lemma Decay.scale (h : Decay n F) (c : ℂ) : Decay n (fun t => c*F t) :=
  IsBigO.const_mul_left h c
lemma Decay.timesBound (h : Decay n F) (b : pastBound G) : Decay n (fun t => G t * F t) := by
  simpa only [Decay,one_mul] using IsBigO.mul b h
lemma Decay.change (h : Decay n F) (d : ∀ t : ℝ, t<0 → F t = G t) : Decay n G :=
  IsBigO.congr' h ((eventually_lt_atBot 0).mono d) EventuallyEq.rfl

lemma Decay.vanish (h : Decay (n+1) F) : Tendsto F atBot (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => (-x)⁻¹) atBot (𝓝 0) := (tendsto_neg_atBot_atTop (G:=ℝ)).inv_tendsto_atTop
  exact (IsBigO.trans_tendsto (h.lower (show 1≤n+1 by omega)) (by simpa using t))

lemma boundedPhase (h : u.re = 0) : pastBound (fun t : ℝ => exp (u*t)) :=
  IsBigO.of_bound 1 (.of_forall fun _ => by simp [norm_exp,h])

structure Harmonic (X Y Z : Wave) : Prop where
  value : ∀ t : ℝ, t<0 → HasDerivAt X (Y t) t
  velocity : ∀ t : ℝ, t<0 → HasDerivAt Y (-X t + Z t/(t:ℂ)^2) t

def side (F G : Wave) (u : ℂ) (t : ℝ) := exp (-u*t)*(G t + u*F t)

lemma side_decay (d : Harmonic F G H) (h : Tendsto F atBot (𝓝 0)) (g : Decay n H)
    (s : u^2 = -1) (r : u.re = 0) : Decay (n+1) (side F G u) := by
  have b := boundedPhase (show (-u).re = 0 by simp [r])
  have l : Tendsto G atBot (𝓝 0) := by
    have l₀ := h.neg.add ((g.division 2).vanish)
    simp only [neg_zero,add_zero] at l₀
    exact slope_zero h l₀ d.value d.velocity
  have x : Tendsto (side F G u) atBot (𝓝 0) := by
    have t := l.add (h.const_mul u)
    simp only [mul_zero,add_zero] at t
    have z := t.zero_mul_isBoundedUnder_le ((isBigO_one_iff ℝ).mp b)
    exact z.congr fun _ => mul_comm _ _
  apply tail_est (g:=fun t => exp (-u*t)*(H t/(t:ℂ)^2)) _ x (Nat.succ_pos n)
    ((g.division 2).timesBound b)
  intro t ht
  apply ((((dreal t).const_mul (-u)).cexp).mul
    ((d.velocity t ht).add ((d.value t ht).const_mul u))).congr_deriv
  simp only [Pi.add_apply]
  linear_combination -exp (-u*t)*F t*s

theorem Harmonic.improve (d : Harmonic F G H) (h : Tendsto F atBot (𝓝 0)) (g : Decay n H) :
    Decay (n+1) F := by
  have l := (side_decay d h g I_sq I_re).timesBound (boundedPhase I_re)
  have r := (side_decay d h g (show (-I)^2 = -1 by rw [neg_sq,I_sq])
    (by simp)).timesBound (boundedPhase (show (-I).re=0 by simp))
  apply ((l.sub r).scale (1/(2*I))).change
  intro t _
  simp only [side,← mul_assoc,← exp_add,neg_mul,add_neg_cancel,exp_zero,one_mul,neg_neg,neg_add_cancel]
  field_simp
  ring

end MWZ.ExchangeMode
