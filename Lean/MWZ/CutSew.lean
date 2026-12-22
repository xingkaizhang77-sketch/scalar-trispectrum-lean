module
public import MWZ.CutTotal
import all MWZ.FiniteCollapsed
open Complex Filter Clock Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Original.Bridge MWZ.Modes
variable (p q : End) (m l K L ks e r : ℝ)

def turn (X : Data) : Data := fun b a => conj (X (!b) (!a))

def unitSide : Data :=
  fun b a => I*MWZ.sign a * (amp (ks/K) m b false * raw p (I*MWZ.sign a) e r +
    amp (ks/K) m b true * raw q (I*MWZ.sign a) e r)

def unitSum (z w : ℂ) :=
  let A := normSq (BD.late m)
  let B := normSq (BD.late (-m))
  let T := conj (BD.late (-m))*BD.late m*(z*w)
  (conj z*w)*channel p p A B e r + (z*conj w)*channel q q B A e r +
    T*channel q p 1 1 e r + conj T*channel p q 1 1 e r

set_option maxHeartbeats 2400000 in
lemma unit_combination :
    tensor (unitSide p q m K ks e r) (turn (unitSide p q m L ks e r)) false =
    unitSum p q m e r (osc m (ks/K)) (osc m (ks/L)) := by
  simp only [unitSide,tensor,turn,unitSum,Fintype.sum_bool,MWZ.sign,amp,term,index,channel,pair,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,mul_neg,mul_one,ofReal_one,
    map_mul,map_add,map_neg,starRingEnd_self_apply,conj_I,← mul_conj]
  ring_nf
  simp only [I_sq]
  ring

def side (n : ℝ) : Data :=
  fun b a => (n:ℂ)*osc l (1/K)*unitSide p q m K ks e r b a

lemma turn_sum (X Y : Data) :
    tensor (turn X) Y false = conj (tensor X (turn Y) false) := by
  simp only [tensor,turn,Fintype.sum_bool,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_false,map_add,map_mul,starRingEnd_self_apply]
  ring

lemma scales (n d : ℝ) :
    tensor (side p q m l K ks e r n) (turn (side p q m l L ks e r d)) false =
    ↑(n*d) * (osc l (1/K) * conj (osc l (1/L))) *
       unitSum p q m e r (osc m (ks/K)) (osc m (ks/L)) := by
  rw [← unit_combination]
  simp only [side,tensor,turn,Fintype.sum_bool,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_false,ofReal_mul,map_mul,conj_ofReal]
  ring

def glue (n d : ℝ) :=
  let X := side p q m l K ks e r n
  let Y := side p q m l L ks e r d
  tensor X (turn Y) false + tensor (turn X) Y false

theorem glue_eq (n d : ℝ) (hK : 0 < K) (hL : 0 < L) (hs : 0 < ks) :
    glue p q m l K L ks e r n d =
    ↑(n*d) * four p q l m (Real.log (L/K)) (AppendixA.mixedPower m K L ks) e r := by
  have u : AppendixA.mixedPower m K L ks = osc m (ks/K)*osc m (ks/L) := by
    rw [phase_power m (div_pos hs hK),phase_power m (div_pos hs hL)]
    rfl
  have A := phase_div l one_pos hK hL
  have B := phase_div m hs hK hL
  have C := phase_sum l m (Real.log (L/K))
  unfold glue
  dsimp only
  rw [turn_sum,scales,A,four,u,← C.1,← C.2,← B]
  simp only [unitSum,map_mul,map_add,conj_ofReal,starRingEnd_self_apply]
  ring
end MWZ.Ray
