module
public import MWZ.ShoreCorner
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The leftover jump at positive damping, with the earlier ordinary times integrated from minus infinity. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a : Bool) (v : ℝ)

variable {b c : ℝ} (hb : b<0) (hc : -1≤c) (t : c≤b)
def shells (a : Bool) (v b c : ℝ) :=
   wing (b:=b) p hl eq q y a v true false c

def oneWing (b c : ℝ) :=
  ∑ i : Bool, Order.basis p i c * (shells p hl eq q y true (index p.m i) b c +
    shells p hl eq q y false (index p.m i) b c)

def wingSum (b c : ℝ) :=
  (∑ y, oneWing p hl eq q y b c) +
    ∑ y, oneWing p (eq.symm ▸ hl) eq.symm q y b c

def mixLine (b c : ℝ) :=
  ∑ i : Bool, Rate.coeff p a i * Bulk.power (Δ (index p.m (!i))) c *
    OpenEnd.edge (b:=b) p hl eq q y a (index p.m i) true c

def directLine (k l : Vec) (b c : ℝ) :=
  ∑ i : Bool, Rate.coeff p a i * Bulk.power (Δ (index p.m (!i))) c *
    residue3 p q a (index p.m i) k l b c

def line (b c : ℝ) :=
  directLine p q a k l b c + ((∑ y, mixLine p (eq.symm ▸ hl) eq.symm q y a b c)
    + ∑ y, mixLine p hl eq q y a b c)

include hb hc t in
lemma mix_eq :
    mixLine p hl eq q y a b c =
      I * multiplier p * (∑ i : Bool, Order.basis p i c *
        Trace.inner p hl q y a (by norm_num : (-1:ℝ)<0) (index p.m i) (c,b)) +
      MWZ.sign a * ∑ i : Bool, Order.basis p i c * shells p hl eq q y a (index p.m i) b c := by
  rw [← act p hl eq q y a hb hc t, mixLine, Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [OpenEnd.edge,ite_true,shells,piece,Rate.coeff,Order.basis,Flux.index_not]
  ring

set_option maxHeartbeats 1800000 in
include hb hc t in
theorem jump :
    line p hl eq q true b c - line p hl eq q false b c =
      Even.stripKernel p q (eq.symm ▸ hl) hl (by norm_num : (-1:ℝ)<0) (c,b) +
      wingSum p hl eq q b c := by
  simp only [line,directLine,mix_eq _ _ _ _ _ _ hb hc t,
    residue_eq p hl eq q _ _ hb t,Even.stripKernel,Even.legDiff,
    wingSum,oneWing,Rate.coeff,Order.basis,Flux.index_not,Fintype.sum_bool,MWZ.sign,ite_true,
    Bool.false_eq_true,ite_false]
  ring
end MWZ.Shore
