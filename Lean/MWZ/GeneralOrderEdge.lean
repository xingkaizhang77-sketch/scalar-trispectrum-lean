module
public import MWZ.GeneralOrderRelative

/-! Remove the central mode from the closing face. Every full central
phase on this face comes from its evaluation at the common endpoint. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving

variable (w : Cutoffs) (p : Model) (i j : Vec) (q a : Bool) (v : ℝ)
def trace (j : Vec) (q y : Bool) (v : ℝ) : ℂ :=
  if h : 0 < mag j then
    let U := Dyson.leg (mag j) false
    let G := hard w p h q y false
    Clock.flux (Δ v) (fun _ => 1) U.f U.v G.f G.v w.b +
      if y then srcCoef p q y / 2 * ((-1/(w.b:ℂ))^3 *
        Bulk.power (ix (freq p q)) w.b * (U.f*U.f) w.b) else 0
  else 0

lemma trace_eq (y : Bool) :
    Moving.last p j q y v w = trace w p j q y v * Bulk.power (Δ v) w.b := by
  rw [Moving.last,trace]
  split
  · simp only [localEdge,boundary,Clock.flux]
    cases y <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> ring
  · rw [zero_mul]

def phaseAt := Bulk.power (ix (freq p q) - 3) w.b / Clock.s (freq p q+v)

lemma shift :
    ((↑(-w.b:ℝ):ℂ)^Clock.s (freq p q+v) / Clock.s (freq p q+v)) =
      phaseAt w p q v * Bulk.power (Δ v) w.b := by
  rw [phaseAt,Bulk.power,Bulk.power,div_mul_eq_mul_div,← Complex.cpow_add _ _
    (ofReal_ne_zero.mpr (neg_pos.mpr w.hb).ne')]
  congr 2
  simp [Δ,ix,Clock.s]
  ring

def edge (i j : Vec) (q a : Bool) (v : ℝ) :=
  Moving.phase a * (Split.endpoint p q v).u * (extNorm (mag j)^2 * phaseAt w p q v) -
    Moving.phase a * multiplier p * pinch (Δ v)
      (trace w p j q true v + trace w p j q false v +
        (trace w p i q true v + trace w p i q false v))

lemma edge_eq :
    Local.edge p i j q w a v = edge w p i j q a v * Bulk.power (Δ v) w.b := by
  simp only [Local.edge,edge,localCT,ct,common,trace_eq,Split.endpoint,shift,pinch]
  ring

def counterAt (i j : Vec) (q a : Bool) (v : ℝ) :=
  General.front a (mag i) (mag j) * plainCoef p * phaseAt w p q v

lemma counter_eq :
    General.counter p i j q a v (-w.b) =
      counterAt w p i j q a v * Bulk.power (Δ v) w.b := by
  rw [General.counter,counterAt,shift,← mul_assoc]

def face (i j : Vec) (q a : Bool) (v : ℝ) :=
  General.average2 (edge w p (-j) j q a v) (edge w p (-i) i q a v) +
    (counterAt w p i j q a v -
      General.average2 (counterAt w p (-j) j q a v) (counterAt w p (-i) i q a v))

lemma face_eq :
    General.fix p i j q w a v = face w p i j q a v * Bulk.power (Δ v) w.b := by
  simp only [General.fix,face,edge_eq,counter_eq,General.average2]
  ring

def oppositeMoment {n : ℕ} (F : Weight n) (r : Fin n) (a : Signs n) :=
  ∫ t, F a t * relative v (t r) w.b ∂base (window w) n

lemma opposite_eq {n : ℕ} (F : Weight n) (r : Fin n) (a : Signs n) :
    Bulk.power (Δ v) w.b * Split.moment w F r (-v) a = oppositeMoment w v F r a := by
  rw [oppositeMoment,Split.moment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [box_mem w] with t ht
  rw [← paired _ w.hb ((ht r (mem_univ _)).2.trans_lt w.hb)]
  ring

def right (i j : Vec) (q : Bool) (v : ℝ) : Tag → ℂ
  | .inl x => ∑ a, oppositeMoment w v (Split.direct p i j q x) 0 a
  | .inr (false,y) => ∑ a, oppositeMoment w v (Split.mixed p i j q y) 0 a
  | .inr (true,y) => ∑ a, oppositeMoment w v (Split.mixed p j i q y) 0 a

lemma right_sum :
    Bulk.power (Δ v) w.b * sumAt (-v) (rawAt w p i j q) =
      ∑ z : Tag, right w p i j q v z := by
  rw [← Order.right_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases z with x|⟨_|_,y⟩ <;>
    simp only [Order.rightValue,right,Finset.mul_sum,opposite_eq]

def terminal (i j r z : Vec) (q : Bool) :=
  ∑ u : Bool, deltaWeight p.m 1 u u * face w p i j q true (index p.m u) *
    ∑ x : Tag, right w p r z (!q) (index p.m u) x

lemma endpoint (r z : Vec) :
    Local.products p.m (General.fix p i j q w) (rawAt w p r z (!q)) false =
      terminal w p i j r z q := by
  refine Finset.sum_congr rfl fun u _ => ?_
  have t := General.balanced w p i j q (index p.m u)
  rw [sumAt,add_comm,add_eq_zero_iff_eq_neg] at t
  rw [← Flux.one,Flux.weights _ _ _ t,Flux.index_not,face_eq,← right_sum]
  ring

def boundary (K : Mom) := ∑ q : Bool, terminal w p (K 0) (K 1) (K 2) (K 3) q

lemma boundary_eq (K : Mom) :
    General.extra w p K = boundary w p (sortedMom K) := by
  cases h : flipAt K
  · simp only [sortedMom,General.extra,boundary,h,Bool.false_eq_true,ite_false,endpoint]
  · simp only [sortedMom,General.extra,boundary,h,ite_true,Order.reverse_product,
      Fintype.sum_bool,Bool.not_true,Bool.not_false]
    rw [add_comm]
    exact congrArg₂ (·+·) (endpoint w p (K 2) (K 3) true (K 0) (K 1))
      (endpoint w p (K 2) (K 3) false (K 0) (K 1))

theorem classified {K : Mom} {d D : ℝ} (hd : 0<d) (cfg : GeneralDiff.Config d D K) :
    General.ordered w p K = wedge w p (sortedMom K) - boundary w p (sortedMom K) := by
  rw [order_eq w p hd cfg,boundary_eq]
end MWZ.GeneralOrder
