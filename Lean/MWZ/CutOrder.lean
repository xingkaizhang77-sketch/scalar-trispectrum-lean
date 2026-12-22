module
public import MWZ.CutJump
/-! Act with the SK propagator before removing a boundary. Includes
the two local signs and both possible nonlocal signs. -/
open Complex MeasureTheory Filter Set Clock Clock.Bulk QFT.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Window.Split
open FiniteCollapsed
variable (w : Cutoffs) (p : Model) {j : Vec} (hj : 0 < mag j)
    (q y b : Bool) (s : ℝ) {t : ℝ}

def kernelEntry (u d : Bool) :=
  FiniteCollapsed.entry p.m (Modes.osc p.m s) (Modes.osc p.m s) u d

def piecewiseSK (v : ℝ) (D : Pair) (t : ℝ) :=
  let f := fun a => lhs (Bulk.power (Δ v)) (Dyson.leg (mag j) a).v (hard w p hj q y a).f
  ∑ a : Bool, MWZ.sign a * ∫ x in w.a..w.b,
    propagator (decide (t < x)) a b D.greater D.lesser * f a x

lemma splitSK (v : ℝ) (D : Pair) (ht : t ∈ Icc w.a w.b) :
    let l := restrictTo w.a t w.ha (ht.2.trans_lt w.hb)
    let r := restrictTo t w.b (ht.2.trans_lt w.hb) w.hb
    let J := subIntegral w p hj q y
    piecewiseSK w p hj q y b v D t =
      D.lesser * J true v l - D.greater * J false v l +
      atSign D b * (J true v r - J false v r) := by
  let f := fun a => lhs (Bulk.power (Δ v)) (Dyson.leg (mag j) a).v (hard w p hj q y a).f
  have e (a : Bool) : Bulk.Reg (f a) := by
    have h : Bulk.Reg (fun x : ℝ => -1/(x:ℂ)) :=
      continuousOn_const.div continuous_ofReal.continuousOn fun _ hx =>
        ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
    exact ((((h.pow 3).mul (w.window 0 v).cs).mul (Dyson.leg (mag j) a).cv).mul
      (hard w p hj q y a).cont)
  have k (a : Bool) :
      (∫ x in w.a..w.b, propagator (decide (t < x)) a b D.greater D.lesser * f a x) =
        (if a then D.lesser else D.greater) * (∫ x in w.a..t, f a x) +
        atSign D b * (∫ x in t..w.b, f a x) := by
    have hn := ht.2.trans_lt w.hb
    rw [intervalIntegral.integral_of_le (ht.1.trans ht.2),
      intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.2,
      ← integral_const_mul,← integral_const_mul]
    let g := fun x => propagator (decide (t < x)) a b D.greater D.lesser * f a x
    have ha : IntegrableOn g (Ioc w.a t) := by
      refine (((e a).mono (Clock.InIn.negInterval w.ha hn)).intervalIntegrable.1).const_mul (if a then D.lesser else D.greater) |>.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp only [g,decide_eq_false (not_lt_of_ge hx.2),(weights D a b).1]
    have hb : IntegrableOn g (Ioc t w.b) := by
      refine (((e a).mono (Clock.InIn.negInterval hn w.hb)).intervalIntegrable.1).const_mul (atSign D b) |>.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp only [g,decide_eq_true hx.1,(weights D a b).2]
    have hd : Disjoint (Ioc w.a t) (Ioc t w.b) := Set.disjoint_left.mpr fun _ x y => (not_lt_of_ge x.2 y.1)
    rw [← Ioc_union_Ioc_eq_Ioc ht.1 ht.2,setIntegral_union hd measurableSet_Ioc ha hb]
    congr 1
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      simp only [g,decide_eq_false (not_lt_of_ge hx.2),(weights D a b).1]
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      simp only [g,decide_eq_true hx.1,(weights D a b).2]
  unfold piecewiseSK
  dsimp only
  change (∑ a : Bool, MWZ.sign a * ∫ x in w.a..w.b,
    propagator (decide (t < x)) a b D.greater D.lesser * f a x) = _
  rw [Fintype.sum_bool,k,k]
  simp only [MWZ.sign,ite_true,Bool.false_eq_true,ite_false,subIntegral,f,restrictTo]
  ring

def orderedBulk (v : ℝ) (D : Pair) (ht : t < 0) :=
  let l := restrictTo w.a t w.ha ht
  let r := restrictTo t w.b ht w.hb
  let F := fun a => localEdge w p hj q y a v
  let P := fun d a => contact d p (mag j) q a v
  pinch (Δ v) (coefficient p q y v *
    (D.lesser * P l true - D.greater * P l false + atSign D b * (P r true - P r false)) +
    atSign D b * (F true w.b - F false w.b) -
    (D.lesser * F true w.a - D.greater * F false w.a))

theorem ordered_exact (u d : Bool) (ht : t ∈ Icc w.a w.b) :
    let v := index p.m u
    let D := kernelEntry p s u d
    piecewiseSK w p hj q y b v D t =
      orderedBulk w p hj q y b v D (ht.2.trans_lt w.hb) +
      deltaWeight p.m s u d * pinch (Δ v) (localEdge w p hj q y b v t) := by
  have h : index p.m u ^ 2 = p.m ^ 2 := by cases u <;> simp [index]
  dsimp only
  rw [splitSK w p hj q y b _ _ ht,
    switching w p hj q y h t (ht.2.trans_lt w.hb)]
  cases b <;> simp only [orderedBulk,pinch,atSign,ite_true,Bool.false_eq_true,ite_false,
    deltaWeight,kernelEntry] <;> ring

theorem local_sum (ht : t ∈ Icc w.a w.b) :
    (∑ u : Bool, Bulk.power (Δ (-index p.m u)) t *
      (piecewiseSK w p hj q y b (index p.m u) (kernelEntry p s u u) t -
       orderedBulk w p hj q y b (index p.m u) (kernelEntry p s u u) (ht.2.trans_lt w.hb))) =
      I / (2*((p.m:ℂ)^2 + 9/4)) * traceAt w p hj q y b t := by
  rw [← seam_eq w p hj q y b s (ht.2.trans_lt w.hb),seam]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e := ordered_exact w p hj q y b s u u ht
  dsimp only at e
  rw [e,add_sub_cancel_left,joinAt]
  ring

theorem nonlocal_sum (u : Bool) (ht : t ∈ Icc w.a w.b) :
    piecewiseSK w p hj q y b (index p.m u) (kernelEntry p s u (!u)) t =
      orderedBulk w p hj q y b (index p.m u) (kernelEntry p s u (!u)) (ht.2.trans_lt w.hb) := by
  have h : deltaWeight p.m s u (!u) = 0 := by
    cases u
    · exact (weights_eq p.m s).2.2.1
    · exact (weights_eq p.m s).2.2.2
  have e := ordered_exact w p hj q y b s u (!u) ht
  dsimp only at e
  rw [e,h,zero_mul,add_zero]
end MWZ.Window.Split
