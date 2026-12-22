module
public import MWZ.RateTransfer
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Regroup the 98 actual contributions at positive common damping. Only the integration weight on the earlier hard pair will change. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past

open MWZ.Probe MWZ.Window.Late MWZ.Moving MWZ.FiniteCollapsed
variable (w : Cutoffs) (p : Model) (e δ : ℝ) {n m : ℕ} (u : Bool)

def switch (mode : Bool) (e : ℝ) (t : Times n) :=
  if mode then simple ((n:ℝ)*e) ‖t‖ else Tilt.switch e t
def tilt (mode : Bool) (e : ℝ) (F : Weight n) : Weight n :=
  fun a t => switch mode e t * F a t
def moment (mode : Bool) (F : Weight n) (i : Fin n) : Block := fun a r =>
  ∑ b : Signs n, if b i = a then Split.moment w (tilt mode e F) i r b else 0
def left (mode : Bool) (i j : Vec) (q : Bool) (z : Order.Tag) :=
  Tilt.sumEnd p (!q) i j (fun _ F r => Join.packet p u (moment w e mode F r)) z
def factors (mode : Bool) (K : Mom) :=
  ∑ q : Bool, ∑ u : Bool, (∑ z, left w p e u mode (K 0) (K 1) q z) *
    Switch.fold w p (e+δ) (K 2) (K 3) (!q) (!u)
def prior (mode : Bool) (i j : Vec) (q : Bool) : Order.Tag → Bool → Wave
  | .inl x => Order.act w p.m (tilt mode e (Split.direct p i j q x)) 0
  | .inr (false,y) => Order.act w p.m (tilt mode e (Split.mixed p i j q y)) 0
  | .inr (true,y) => Order.act w p.m (tilt mode e (Split.mixed p j i q y)) 0
def sequence (mode : Bool) (K : Mom) :=
  ∑ q : Bool, ∑ z : Order.Tag, Tilt.sumEnd p q (K 2) (K 3)
    (fun _ G r => ∑ x : Order.Tag, Order.against w (Tilt.tilt (e+δ) G) r
      (prior w p e mode (K 0) (K 1) q x)) z
def localPart (mode : Bool) (K : Mom) := factors w p e δ mode K + sequence w p e δ mode K

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 9500 in
theorem sequence_eq (K : Mom) (ord : mag (K 0)+mag (K 1)<mag (K 2)+mag (K 3)) :
    Sample.ordered w p e δ K = sequence w p e δ false K := by
  simp only [Sample.ordered,sequence,Tilt.sumEnd,prior,Sample.route,Sample.combine,
    Order.run,Sample.first,Sample.last,collapsed,attach,Window.plain,pairB,pairC,choicesB,choicesC,bits,chargedChoices,
    List.map_append,List.sum_append,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,
    List.sum_cons,List.sum_nil,Item.reroute,List.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,Bool.not_true,Bool.not_false,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    flipAt,decide_eq_true ord,decide_eq_false ord.not_gt,
    ite_true,Bool.false_eq_true,ite_false,add_comm (mag (K 1)) (mag (K 0)),
    add_comm (mag (K 3)) (mag (K 2)),add_zero,zero_add]
  simp only [ord,ord.not_gt,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false]
  ac_rfl

lemma forward (F : Weight n) (G : Weight m) (i : Fin n) (j : Fin m) :
    Sample.pair w e δ F G i j false 1 p.m false u =
      Join.packet p u (moment w e false F i) * Switch.signed w (e+δ) (index p.m (!u)) G j := by
  have h {l : ℕ} (X : Weight l) (r : Fin l) : moment w e false X r = Switch.integral w e X r := rfl
  simp only [h,Sample.pair,Sample.first,Sample.last,Bool.false_eq_true,ite_false,Sample.factor,Switch.sum_signed]

lemma reversed (F : Weight n) (G : Weight m) (i : Fin n) (j : Fin m) :
    Sample.pair w e δ F G i j true 1 p.m false u =
      Join.packet p (!u) (moment w e false G j) * Switch.signed w (e+δ) (index p.m u) F i := by
  have h {l : ℕ} (X : Weight l) (r : Fin l) : moment w e false X r = Switch.integral w e X r := rfl
  simp only [h,Sample.pair,Sample.first,Sample.last,ite_true,Bool.false_eq_true,ite_false]
  rw [show true = !false from rfl, Split.swap,← Switch.sum_signed]
  simpa only [Bool.not_not] using Sample.factor p (!u) (Switch.integral w e G j) (Switch.integral w (e+δ) F i)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 12500 in
theorem regroup (K : Mom) (ord : mag (K 0)+mag (K 1)<mag (K 2)+mag (K 3)) :
    (∑ u : Bool, Sample.piece w p e δ K 1 false u) = factors w p e δ false K := by
  simp only [factors,Switch.fold,left,Tilt.sumEnd,Sample.piece,Sample.entry,collapsed,attach,Window.plain,pairB,pairC,choicesB,choicesC,bits,chargedChoices,
    List.map_append,List.sum_append,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,
    List.sum_cons,List.sum_nil,Item.reroute,List.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,Bool.not_true,Bool.not_false,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    flipAt,decide_eq_true ord,decide_eq_false ord.not_gt,
    add_comm (mag (K 1)) (mag (K 0)),
    add_comm (mag (K 3)) (mag (K 2)),add_zero,zero_add,mul_add,add_mul]
  simp only [ord,ord.not_gt,decide_true,decide_false,forward,reversed,Bool.not_false,Bool.not_true]
  ac_rfl


theorem original (K : Mom) (ord : mag (K 0)+mag (K 1)<mag (K 2)+mag (K 3)) :
    Sample.independent w p e δ K = localPart w p e δ false K := by
  rw [Sample.independent,regroup _ _ _ _ _ ord,sequence_eq _ _ _ _ _ ord]
  rfl
end MWZ.Rate
