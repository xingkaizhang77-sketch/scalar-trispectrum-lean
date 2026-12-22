module
public import MWZ.CutTrace
/-! Recombine the four signed powers before the SK sum. -/
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Window.Split
open FiniteCollapsed
variable (w : Cutoffs) (p : Model) {j : Vec} (hj : 0 < mag j) (q y b : Bool)
    {s t x : ℝ}

lemma negative_power (m : ℝ) (u : Bool) :
    Bulk.power (Δ (-index m u)) = Bulk.power (Δ (index m (!u))) := by
  cases u <;> simp [index]

def mainLine (s x t : ℝ) (a b : Bool) :=
  let H := approxMode s p.m
  propagator (decide (t < x)) a b (H x*conj (H t)) (conj (H x)*H t)

def subLine (s x t : ℝ) (a b u d : Bool) :=
  let D := kernelEntry p s u d
  Bulk.power (Δ (-index p.m d)) t *
    (propagator (decide (t < x)) a b D.greater D.lesser * Bulk.power (Δ (index p.m u)) x)

lemma line_sum (hs : 0 < s) (hx : x < 0) (ht : t < 0) (a : Bool) :
    mainLine p s x t a b = ∑ u : Bool, ∑ d : Bool, subLine p s x t a b u d := by
  have get (v : Bool) := power_decompose (m := p.m) hs hx v
  have put (v : Bool) := power_decompose (m := p.m) hs ht v
  have w1 : (approxMode s p.m x) = _ := get true
  have w2 : (conj (approxMode s p.m x)) = _ := get false
  have w3 : (approxMode s p.m t) = _ := put true
  have w4 : (conj (approxMode s p.m t)) = _ := put false
  unfold mainLine
  dsimp only
  rw [w2,w4,w1,w3]
  simp only [subLine,negative_power,Fintype.sum_bool,kernelEntry,FiniteCollapsed.entry,
    QFT.Wightman.modeSum,Fintype.sum_unique,amp,Bool.not_false,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false]
  cases a <;> cases b <;> cases h : decide (t < x) <;> simp only [propagator,
    ite_true,Bool.false_eq_true,ite_false] <;> ring

def test (a : Bool) (x : ℝ) :=
  (-1/(x:ℂ))^3 * (Dyson.leg (mag j) a).v x * (hard w p hj q y a).f x

lemma test_reg (a : Bool) : Bulk.Reg (test w p hj q y a) := by
  have h : Bulk.Reg (fun x : ℝ => -1/(x:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn fun _ hx =>
      ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  exact (((h.pow 3).mul (Dyson.leg (mag j) a).cv).mul (hard w p hj q y a).cont)

lemma split_integrable (ht : t ∈ Icc w.a w.b) (a u d : Bool) (s : ℝ) :
    IntervalIntegrable (fun x => subLine p s x t a b u d * test w p hj q y a x)
      volume w.a w.b := by
  let D := kernelEntry p s u d
  let V := Bulk.power (Δ (-index p.m d)) t
  have e := (w.window 0 (index p.m u)).cs.mul (test_reg w p hj q y a)
  have hn := ht.2.trans_lt w.hb
  apply IntervalIntegrable.trans (b := t)
  · apply IntervalIntegrable.congr _ (((e.mono (Clock.InIn.negInterval w.ha hn)).intervalIntegrable).const_mul
        (V*propagator false a b D.greater D.lesser))
    rw [uIoc_of_le ht.1]
    intro x hx
    simp only [V,D,subLine,decide_eq_false (not_lt_of_ge hx.2),Cutoffs.window,Pi.mul_apply]
    ring
  · apply IntervalIntegrable.congr _ (((e.mono (Clock.InIn.negInterval hn w.hb)).intervalIntegrable).const_mul
        (V*propagator true a b D.greater D.lesser))
    rw [uIoc_of_le ht.2]
    intro x hx
    simp only [V,D,subLine,decide_eq_true hx.1,Cutoffs.window,Pi.mul_apply]
    ring

def actualSK (s t : ℝ) :=
  ∑ a : Bool, MWZ.sign a * ∫ x in w.a..w.b, mainLine p s x t a b * test w p hj q y a x

lemma recombine (ht : t ∈ Icc w.a w.b) (hs : 0 < s) :
    actualSK w p hj q y b s t =
      ∑ u : Bool, ∑ d : Bool, Bulk.power (Δ (-index p.m d)) t *
        piecewiseSK w p hj q y b (index p.m u) (kernelEntry p s u d) t := by
  let F := fun a u d x => subLine p s x t a b u d * test w p hj q y a x
  have J (a : Bool) : (∫ x in w.a..w.b, mainLine p s x t a b * test w p hj q y a x) =
      ∑ u : Bool, ∑ d : Bool, ∫ x in w.a..w.b, F a u d x := by
    have i (u d : Bool) : IntervalIntegrable (F a u d) volume w.a w.b :=
      split_integrable w p hj q y b ht a u d s
    simp_rw [← intervalIntegral.integral_finsetSum (f := F a _) (fun d _ => i _ d)]
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro x hx
      have hn := (w.window 0 0).neg hx
      simp only [line_sum p b hs hn (ht.2.trans_lt w.hb) a,Finset.sum_mul,F]
    · intro u _
      simp only [Fintype.sum_bool]
      exact (i u true).add (i u false)
  simp only [actualSK,J,piecewiseSK,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [F,subLine,test,lhs]
  ring

def reducedSK (s : ℝ) {t : ℝ} (ht : t < 0) :=
  ∑ u : Bool, ∑ d : Bool, Bulk.power (Δ (-index p.m d)) t *
    orderedBulk w p hj q y b (index p.m u) (kernelEntry p s u d) ht

theorem raw_ordered (ht : t ∈ Icc w.a w.b) (hs : 0 < s) :
    actualSK w p hj q y b s t = reducedSK w p hj q y b s (ht.2.trans_lt w.hb) +
      seam w p hj q y b s t := by
  rw [recombine w p hj q y b ht hs,reducedSK,seam,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := ordered_exact w p hj q y b s u u ht
  have g := nonlocal_sum w p hj q y b s u ht
  dsimp only at h
  cases u <;> simp only [Fintype.sum_bool,Bool.not_false,Bool.not_true] at g ⊢ <;>
    rw [h,g,joinAt] <;> ring

theorem obstruction (ht : t ∈ Ioo w.a w.b) (hs : 0 < s)
    (ha : p.α ≠ 0) (hc : p.c ≠ 0) (hl : p.l ≠ 0) :
    ¬ ∀ᶠ x in 𝓝 t, ∀ hn : x < 0,
      actualSK w p hj true false b s x + actualSK w p hj true true b s x =
      reducedSK w p hj true false b s hn + reducedSK w p hj true true b s hn := by
  intro bad
  apply cannot_drop w p hj b s (ht.2.trans w.hb) ha hc hl
  filter_upwards [bad,Ioo_mem_nhds ht.1 ht.2] with x e hx
  have d := e (hx.2.trans w.hb)
  rw [raw_ordered w p hj _ _ _ (Ioo_subset_Icc_self hx) hs,
    raw_ordered w p hj _ _ _ (Ioo_subset_Icc_self hx) hs] at d
  linear_combination d
end MWZ.Window.Split
