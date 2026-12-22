module
public import MWZ.FluxResult
/-! Fix the other end of the exchange at t. The commutator integral
over (t,b] supplies precisely the endpoint absent in the rectangular
approximation. The switch at t is kept separately. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.Local MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) {i j : Vec} (hj : 0 < mag j)
  (q y b : Bool) (s : ℝ) (u d : Bool) {t : ℝ}

def flatSK (v : ℝ) (D : Pair) :=
  D.lesser * subIntegral w p hj q y true v w - D.greater * subIntegral w p hj q y false v w

lemma adjacent (a : Bool) (v : ℝ) (ht : t < 0) :
    subIntegral w p hj q y a v w =
     subIntegral w p hj q y a v (restrictTo w.a t w.ha ht) +
     subIntegral w p hj q y a v (restrictTo t w.b ht w.hb) := by
  have h : Bulk.Reg (fun x : ℝ => -1/(x:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn fun _ hx =>
      ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  have e := ((((h.pow 3).mul (w.window 0 v).cs).mul (Dyson.leg (mag j) a).cv).mul
    (hard w p hj q y a).cont)
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((e.mono (Clock.InIn.negInterval w.ha ht)).intervalIntegrable)
    ((e.mono (Clock.InIn.negInterval ht w.hb)).intervalIntegrable)).symm

theorem wedge (ht : t ∈ Icc w.a w.b) :
    let v := index p.m u
    let D := kernelEntry p s u d
    piecewiseSK w p hj q y b v D t - flatSK w p hj q y v D =
     -deltaWeight p.m s u d *
       subIntegral w p hj q y b v (restrictTo t w.b (ht.2.trans_lt w.hb) w.hb) := by
  dsimp only
  rw [splitSK w p hj q y b _ _ ht,flatSK,adjacent w p hj q y true _ (ht.2.trans_lt w.hb),
    adjacent w p hj q y false _ (ht.2.trans_lt w.hb)]
  cases b <;> simp only [atSign,kernelEntry,deltaWeight,ite_true,Bool.false_eq_true,ite_false] <;> ring

def adjusted (v : ℝ) (D : Pair) :=
  flatSK w p hj q y v D - (D.lesser - D.greater) *
    pinch (Δ v) (localEdge w p hj q y false v w.b)

def contactRest (v : ℝ) (ht : t < 0) :=
  let r := restrictTo t w.b ht w.hb
  pinch (Δ v) (localEdge w p hj q y b v t - coefficient p q y v * contact r p (mag j) q b v)

def turnRest (v : ℝ) :=
  pinch (Δ v) (localEdge w p hj q y b v w.b - localEdge w p hj q y false v w.b)

theorem cancel (ht : t ∈ Icc w.a w.b) :
    let v := index p.m u
    let D := kernelEntry p s u d
    piecewiseSK w p hj q y b v D t - adjusted w p hj q y v D =
      deltaWeight p.m s u d * (contactRest w p hj q y b v (ht.2.trans_lt w.hb) -
        turnRest w p hj q y b v) := by
  dsimp only [adjusted]
  rw [← sub_add, wedge w p hj q y b s u d ht,
      sub_eq w p hj q y b (index_sq u p)]
  simp only [kernelEntry,deltaWeight,contactRest,turnRest,restrictTo,pinch]
  ring

theorem residual_zero {ι : Type} {f : Filter ι} (c : ι → Cutoffs)
    (hb : Tendsto (fun i => (c i).b) f future)
    (h : ∀ᶠ i in f, (c i).a ≤ (c i).b ∧ (-(c i).a)*(-(c i).b) ≤ 1) :
    Tendsto (fun i => turnRest (c i) p hj q y b (index p.m u)) f (𝓝 0) := by
  cases b
  · simpa only [turnRest,sub_self,pinch,neg_zero,zero_div] using (tendsto_const_nhds (x := (0:ℂ)) (f := f))
  · simpa only [turnRest,pinch,neg_zero,zero_div] using
      ((future_zero p hj q y (index_sq u p) c hb h).neg.div_const (2 * Δ (index p.m u)))

theorem actual_pair (hw : w.a ≤ w.b) (eq : mag i = mag j) (v : ℝ) (D : Pair) :
    D.lesser * (pairMoment w p i j q y true v -
          Moving.phase true * multiplier p * pinch (Δ v) (last p j q y v w)) +
      D.greater * (pairMoment w p i j q y false v -
          Moving.phase false * multiplier p * pinch (Δ v) (last p j q y v w)) =
      I * multiplier p * adjusted w p hj q y v D := by
  rw [ordered_line w p hw hj eq,ordered_line w p hw hj eq]
  simp only [adjusted,flatSK,subIntegral,Moving.phase,MWZ.sign,ite_true,Bool.false_eq_true,
    ite_false,last,dite_eq_left hj]
  ring
/-- No exchange of limits with the remaining time integral. In particular
the outer test is allowed to depend on the full common window. -/
theorem integrated_cancel (hw : w.a ≤ w.b) (eq : mag i = mag j) (F : Wave) :
    let v := index p.m u
    let D := kernelEntry p s u d
    let L := fun a => pairMoment w p i j q y a v -
          Moving.phase a * multiplier p * pinch (Δ v) (last p j q y v w)
    (∫ t in w.a..w.b, F t * (I * multiplier p * piecewiseSK w p hj q y b v D t -
        (D.lesser * L true + D.greater * L false))) =
      ∫ t in w.a..w.b, F t * (I * multiplier p * deltaWeight p.m s u d *
        ((if h : t < 0 then contactRest w p hj q y b v h else 0) - turnRest w p hj q y b v)) := by
  dsimp only
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hw] at ht
  dsimp only
  rw [actual_pair w p hj q y hw eq,← mul_sub,cancel w p hj q y b s u d ht,
    dite_eq_left (ht.2.trans_lt w.hb)]
  ring

theorem no_jump (ht : t ∈ Icc w.a w.b) :
    let v := index p.m u
    let D := kernelEntry p s u (!u)
    piecewiseSK w p hj q y b v D t = flatSK w p hj q y v D := by
  have h : deltaWeight p.m s u (!u) = 0 := by
    cases u
    · exact (weights_eq p.m s).2.2.1
    · exact (weights_eq p.m s).2.2.2
  have e := wedge w p hj q y b s u (!u) ht
  simpa only [h,neg_zero,zero_mul,sub_eq_zero] using e
end MWZ.Flux
