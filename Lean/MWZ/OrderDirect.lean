module
public import MWZ.OrderMerge
/-! The direct end has the same ordering wedge, without mixing. -/
open Complex Set MeasureTheory Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Moving
variable (w : Cutoffs) (p : Model) (i j : Vec) (q b : Bool) (x : Option Bool) {t : ℝ}

lemma later (ht : t ∈ Icc w.a w.b) (f : Wave) :
    (∫ x, f x * kernel p.m b x b t ∂window w) =
    MWZ.sign b * ∫ x, f x * jump p.m 1 x t ∂window (restrictTo t w.b (ht.2.trans_lt w.hb) w.hb) := by
  let r := restrictTo t w.b (ht.2.trans_lt w.hb) w.hb
  rw [show window w = (Dyson.conformal w).measure by rfl,Dyson.Chart.integral _
    (show (Dyson.conformal w).lo ≤ (Dyson.conformal w).hi from ht.1.trans ht.2),
    show window r = (Dyson.conformal r).measure by rfl,Dyson.Chart.integral _
    (show (Dyson.conformal r).lo ≤ (Dyson.conformal r).hi from ht.2)]
  change (∫ x in w.a..w.b, (-1/(x:ℂ))^4*(f x * kernel p.m b x b t)) =
    MWZ.sign b * ∫ x in t..w.b, (-1/(x:ℂ))^4*(f x * jump p.m 1 x t)
  rw [intervalIntegral.integral_of_le (ht.1.trans ht.2),intervalIntegral.integral_of_le ht.2,
    ← integral_const_mul]
  have d : Ioi t ∩ Ioc w.a w.b = Ioc t w.b := by
    ext x
    simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
    exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,ht.1.trans_lt e.1,e.2⟩⟩
  rw [← d,← Measure.restrict_restrict measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : t < x
  · simp only [kernel,eq_self,true_and,h,ite_true,indicator_of_mem (mem_Ioi.mpr h)]
    ring
  · simp [kernel,h,Set.indicator]

lemma direct_one (ht : t ∈ Icc w.a w.b) :
    act w p.m (Split.direct p i j q x) 0 b t =
     MWZ.sign b * ∫ z, Split.direct p i j q x ![b] ![z] * jump p.m 1 z t
       ∂window (restrictTo t w.b (ht.2.trans_lt w.hb) w.hb) := by
  have e (a : Bool) :
      (∫ y, Split.direct p i j q x ![a] y * kernel p.m a (y 0) b t ∂base (window w) 1) =
      ∫ z, Split.direct p i j q x ![a] ![z] * kernel p.m a z b t ∂window w := by
    rw [← one w (fun z => Split.direct p i j q x ![a] ![z] * kernel p.m a z b t)]
    apply integral_congr_ae
    filter_upwards with y
    rw [show (![y 0] : Times 1) = y by funext d;fin_cases d;rfl]
  have d : (∑ a : Signs 1, ∫ y, Split.direct p i j q x a y *
      kernel p.m (a 0) (y 0) b t ∂base (window w) 1) =
      ∑ a : Bool, ∫ y, Split.direct p i j q x ![a] y * kernel p.m a (y 0) b t ∂base (window w) 1 := by
    rw [Late.splitSigns];simp only [Late.emptySigns];rfl
  rw [act,d,Finset.sum_eq_single b,e,later w p b ht]
  · intro a _ h
    simp [kernel,h]
  · simp

lemma direct_power (ht : t ∈ Icc w.a w.b) :
    act w p.m (Split.direct p i j q x) 0 b t =
      MWZ.sign b * ∑ u : Bool, basis p u t * Split.moment
        (restrictTo t w.b (ht.2.trans_lt w.hb) w.hb) (Split.direct p i j q x) 0
        (index p.m u) ![b] := by
  let r := restrictTo t w.b (ht.2.trans_lt w.hb) w.hb
  let F := Split.direct p i j q x ![b]
  have h (u : Bool) : Integrable (fun z => basis p u t * (F ![z] *
      Bulk.power (Δ (index p.m u)) z)) (window r) :=
    (mono_int r p i j q b (index p.m u) x).const_mul _
  rw [direct_one w p i j q b x ht]
  congr 1
  simp only [mono_eq,mono,← integral_const_mul]
  rw [← integral_finsetSum _ (fun u _ => h u)]
  apply integral_congr_ae
  filter_upwards [(Dyson.conformal r).support] with z hz
  rw [jump_eq p (show z < 0 from (Dyson.conformal r).negative _ hz) (ht.2.trans_lt w.hb),Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold F
  ring
end MWZ.Order
