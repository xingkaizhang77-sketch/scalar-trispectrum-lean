module
public import MWZ.PastLeg
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.Bulk.SK.Initial
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split
variable (p : Model) {k l : Vec} (q y : Bool) (v : ℝ)

def order (b : Bool) : ℝ := if b then 1/2 else if y then -1 else -2
lemma order_lt (b : Bool) : order y b < 1 := by cases b <;> cases y <;> norm_num [order]
lemma pair_lt (b : Bool) : order y b - 1 + order y (!b) < -1 := by
  cases b <;> cases y <;> norm_num [order]
lemma expo_re (b : Bool) : (expo p q y v b).re = order y b := by
  cases b <;> cases y <;> norm_num [expo,order,Δ,ix]

set_option maxHeartbeats 800000 in
lemma reduce (eq : mag k = mag l) (b a : Bool) {t : ℝ} (ht : 0<t) :
    jac t * vertex p k l q y v b t a * (-(t:ℂ)) =
    (t:ℂ)^expo p q y v b * exp (omega a (mag l)*t) * poly p q y b a (mag l) t := by
  have n := ofReal_ne_zero.mpr ht.ne'
  cases b
  · simp only [vertex,Window.Late.mix,ins,leg,switch_factor p q y ht,jac,poly,mixC,rate,expo,
      Bool.false_eq_true,ite_false]
    cases y <;> simp only [ite_true,Bool.false_eq_true,ite_false,Tall.affine,cpow_sub _ _ n,
      cpow_one,cpow_ofNat] <;> field_simp; ring
  · simp only [vertex,Window.Late.mid,ins,leg,Window.factor,jac,poly,midC,rate,expo,
      ite_true,eq,Bulk.power,neg_neg,ofReal_neg,cpow_sub _ _ n,cpow_one]
    field_simp

lemma resolve (eq : mag k = mag l) (b a j : Bool) {t : ℝ} (ht : 0<t) :
    jac t * vertex p k l q y v b t a * massive j (mag l) p.m t =
    carrier (expo p q y v b) (omega a (mag l)+omega j (mag l)) t *
      (poly p q y b a (mag l) t * slowMode j (mag l) p.m t) := by
  rw [mode_eq _ _ _ ht,← mul_assoc,← mul_assoc,reduce p q y v eq b a ht,carrier,add_mul,exp_add]
  ring

lemma envelope (hl : 0<mag l) (b a j : Bool) :
    Tall.bounded (fun t => poly p q y b a (mag l) t * slowMode j (mag l) p.m t) :=
  (poly_ok p q y b a (mag l)).mul (slow_bound hl (Action.mu_pos p.principal) j)

theorem earlier_bound (hl : 0<mag l) (eq : mag k = mag l) (b a : Bool) :
    Nonempty (Early (order y b) (first p k l q y v b a)) := by
  have n : omega a (mag l) ≠ 0 := by
    cases a <;> simp [omega,ix,hl.ne']
  exact fast (envelope p (l:=l) q y hl b a a) (by simp [omega_re])
    (by rw [← two_mul];exact mul_ne_zero (by norm_num) n) (expo_re p q y v b)
    (order_lt y b) (fun _ => resolve p q y v eq b a a)
end MWZ.Past
