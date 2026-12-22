module
public import Clock.AbelAverage
/-! Average the *physical* samples on finite intervals. No normalization
condition on a linear functional is used in the calculation of Q. -/
open Complex MeasureTheory Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn
variable {r m : ℝ} (l p q : ℝ) (L : Kernel r (Δ m))

def sampleAt {α : Type} [Zero α] (F : Cutoffs → α) (a t : ℝ) : α :=
  if h : 0 < a ∧ 0 < t then F ⟨-t,-a,neg_lt_zero.mpr h.2,neg_lt_zero.mpr h.1⟩ else 0

def observation (F : Cutoffs → ℂ) : InIn.Reg :=
  fun e a => average e a (sampleAt F a)

def contactKernel (w : ℝ) (r p q : ℂ) : Wave := fun x =>
  (InIn.vertex w (three r p q) (-I) x - InIn.vertex w (three r p q) I x)/(r*p*q)

lemma contact_cont (w : ℝ) (r p q : ℂ) :
    ContinuousOn (contactKernel w r p q) (Ioi 0) := by
  have h (j : ℂ) : ContinuousOn (InIn.vertex w (three r p q) j) (Ioi 0) :=
    (Mcont _ _).mul (show Continuous (fun x : ℝ => three r p q (j*x)) by unfold three;fun_prop).continuousOn
  exact ((h (-I)).sub (h I)).div_const _

theorem contact_avg (hp : p+q+r=1) (hp' : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (e a : ℝ) (ha : 0 < a) (hs : a < 1) :
    observation (fun c => extract l p q L c Sample.Q) e a =
      (dressed (l+m) (three r p q) (-I) e a-dressed (l+m) (three r p q) I e a)/
        ((r:ℂ)*p*q) := by
  let f (j : ℂ) := InIn.vertex (l+m) (three r p q) j
  have hc (j : ℂ) : ContinuousOn (f j) (Ioi 0) :=
    (Mcont _ _).mul (show Continuous (fun x : ℝ => three (r:ℂ) p q (j*x)) by unfold three;fun_prop).continuousOn
  trans average e a (fun t => ∫ x in a..t, contactKernel (l+m) r p q x)
  · apply average_ext e a ha hs
    intro t ht
    have i (j : ℂ) : IntervalIntegrable (f j) volume a t :=
      ((hc j).mono (fun _ hx => (lt_min ha ht).trans_le hx.1 : uIcc a t ⊆ Ioi 0)).intervalIntegrable
    rw [sampleAt,dite_eq_left ⟨ha,ht⟩,direct_eq l p q L _ hp hp' hq hr]
    simp only [contactKernel,fp,neg_neg,add_sub_add_right_eq_sub,intervalIntegral.integral_div]
    rw [intervalIntegral.integral_sub (i _) (i _)]
  rw [average_integral _ _ _ ha hs (contact_cont _ _ _ _)]
  have i (j : ℂ) : IntervalIntegrable (fun x => damping e x * f j x) volume a a⁻¹ :=
    ((show Continuous (damping e) by unfold damping;fun_prop).continuousOn.mul
      ((hc j).mono fun _ hx => pos ha hs hx)).intervalIntegrable
  simp only [contactKernel,dressed,add_sub_add_right_eq_sub,← mul_div_assoc,mul_sub,
    intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub (i _) (i _)]

/-- The same time average applied to the physical pair of SK samples
has exactly the previously computed value of the quartic contact. -/
theorem normalization (hp : p+q+r=1) (hp' : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Evaluates (observation (fun c => extract l p q L c Sample.Q)) (Q (l+m) r p q) := by
  have h (j : ℂ) (hj : j.re=0) (hi : j.im≠0) :=
    dressed_eval (l+m) (three r p q) (r*p+(r:ℂ)*q+(p:ℂ)*q) (r*p*(q:ℂ)) j hj hi
      (by
        have e : (r:ℂ)+p+q=1 := by exact_mod_cast (show r+p+q=1 by linarith)
        intro x
        unfold three
        linear_combination x*e)
  have v := ((h (-I) (by simp) (by simp)).add ((h I (by simp) (by simp)).scale (-1))).map
    (fun z => z/((r:ℂ)*p*q)) (by fun_prop)
  simp only [neg_one_mul,← sub_eq_add_neg] at v
  have ar := ofReal_ne_zero.mpr hr
  have ap := ofReal_ne_zero.mpr hp'
  have aq := ofReal_ne_zero.mpr hq
  convert v.congr (G := observation (fun c => extract l p q L c Sample.Q))
    (fun e a ha hs => (contact_avg l p q L hp hp' hq hr e a ha hs).symm) using 1
  unfold Q value
  rw [(Iphase (l+m)).1,(Iphase (l+m)).2,Complex.sinh,
    show s (l+m)+2=1/2+ix (l+m) by unfold s; ring]
  unfold angle
  field_simp [s_ne (l+m)]
  ring

end Clock.Bulk.SK
