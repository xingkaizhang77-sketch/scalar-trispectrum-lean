module
public import MWZ.OrderContract
import all Clock.BDModeWindow
/-! The same-branch correction carries only the two opposite-power terms. -/
open Complex Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} (hj : 0 < mag j)
  (q y a b : Bool) {t x : ℝ}

def basis (u : Bool) (t : ℝ) :=
  Bulk.power (Δ (-index p.m u)) t * (-deltaWeight p.m 1 u u)

lemma jump_eq (hx : x < 0) (ht : t < 0) :
    jump p.m 1 x t = ∑ u : Bool, basis p u t * Bulk.power (Δ (index p.m u)) x := by
  have k : jump p.m 1 x t = mainLine p 1 x t false true - mainLine p 1 x t true false := by
    simp [jump,mainLine,propagator]
  rw [k,line_sum p true one_pos hx ht,line_sum p false one_pos hx ht,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have z (d : Bool) : subLine p 1 x t false true u d - subLine p 1 x t true false u d =
      Bulk.power (Δ (-index p.m d)) t * (-deltaWeight p.m 1 u d) *
        Bulk.power (Δ (index p.m u)) x := by
    simp only [subLine,propagator,deltaWeight,kernelEntry]
    ring
  rw [← Finset.sum_sub_distrib]
  simp only [z,Fintype.sum_bool,basis]
  cases u <;> simp [(weights_eq p.m 1).2.2.1,(weights_eq p.m 1).2.2.2]

lemma support (ht : t ∈ Icc w.a w.b) (F : Wave) :
    (∑ a : Bool, MWZ.sign a * ∫ x in w.a..w.b, kernel p.m a x b t * F x) =
    ∫ x in t..w.b, jump p.m 1 x t * F x := by
  have f (a : Bool) (h : a ≠ b) : (∫ x in w.a..w.b, kernel p.m a x b t * F x) = 0 := by
    simp [kernel,h]
  have g : (∫ x in w.a..w.b, kernel p.m b x b t * F x) =
      MWZ.sign b * ∫ x in t..w.b, jump p.m 1 x t * F x := by
    rw [intervalIntegral.integral_of_le (ht.1.trans ht.2),intervalIntegral.integral_of_le ht.2,
      ← integral_const_mul]
    have d : Ioc w.a w.b ∩ Ioi t = Ioc t w.b := by
      ext x
      simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
      exact ⟨fun e => ⟨e.2,e.1.2⟩,fun e => ⟨⟨ht.1.trans_lt e.1,e.2⟩,e.1⟩⟩
    rw [← d,inter_comm,← Measure.restrict_restrict (measurableSet_Ioi (a := t)),← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : t < x <;> simp [kernel,h,Set.indicator,mul_assoc]
  cases b <;> simp only [Fintype.sum_bool,MWZ.sign,ite_true,Bool.false_eq_true,ite_false] at *
  · rw [f true (by decide),g]
    ring
  · rw [f false (by decide),g]
    ring

theorem act_kernel (ht : t ∈ Icc w.a w.b) (eq : mag i = mag j) :
    act w p.m (Split.mixed p i j q y) 0 b t =
      I * multiplier p * ∫ x in t..w.b, jump p.m 1 x t * Split.test w p hj q y b x := by
  rw [contract w p hj q y b ht eq,← support w p b ht]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases e : a = b
  · rw [e]
  · simp [kernel,e]

theorem act_power (ht : t ∈ Icc w.a w.b) (eq : mag i = mag j) :
    act w p.m (Split.mixed p i j q y) 0 b t =
      I * multiplier p * ∑ u : Bool, basis p u t *
        subIntegral w p hj q y b (index p.m u) (restrictTo t w.b (ht.2.trans_lt w.hb) w.hb) := by
  let f (u : Bool) := lhs (Bulk.power (Δ (index p.m u))) (Dyson.leg (mag j) b).v (hard w p hj q y b).f
  have h : Bulk.Reg (fun x : ℝ => -1/(x:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn fun _ hx =>
      ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  have c (u : Bool) : Bulk.Reg (f u) :=
    ((((h.pow 3).mul (w.window 0 (index p.m u)).cs).mul (Dyson.leg (mag j) b).cv).mul
      (hard w p hj q y b).cont)
  let T := fun u x => basis p u t * f u x
  have e (u : Bool) : IntervalIntegrable (T u) volume t w.b :=
    (((c u).mono (Clock.InIn.negInterval (ht.2.trans_lt w.hb) w.hb)).intervalIntegrable).const_mul _
  rw [act_kernel w p hj q y b ht eq]
  congr 1
  trans ∫ x in t..w.b, ∑ u : Bool, T u x
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.2] at hx
    dsimp only
    rw [jump_eq p (hx.2.trans_lt w.hb) (ht.2.trans_lt w.hb),Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [T,f,lhs,Split.test]
    ring
  · rw [intervalIntegral.integral_finsetSum (f := T) (fun u _ => e u)]
    simp only [T,intervalIntegral.integral_const_mul]
    rfl
end MWZ.Order
