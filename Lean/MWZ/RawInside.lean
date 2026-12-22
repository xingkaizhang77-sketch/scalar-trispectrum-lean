module
public import MWZ.RawOrder
/-! At zero regulator the added integral is precisely the difference
between the two finite subtractions on the ordered pair. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Tilt
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) {n : ℕ} {e h : ℝ}

/-- Seven actual time orderings. The only subtraction is the same
direct contact power as in the two independent integrals. -/
def insideOnly (i j : Vec) (G : Weight n) (r : Fin n) :=
  (∑ x : Tag, against w G r (inside w p i j q x)) -
    against w G r (Trace.emitted p (ctOnly p j q w))

include hi hj in
lemma undo (eq : mag i = mag j) {G : Weight n} (r : Fin n) (hg : acceptable w G) :
    insideOnly w p q i j G r =
      (∑ x : Tag, against w G r (clean w p i j q x)) +
        against w G r (Trace.emitted p (diff p i j q w)) := by
  have c (x : Tag) : against w G r (clean w p i j q x) =
      against w G r (inside w p i j q x) - against w G r (field w p i j q x) := by
    rw [← Order.minus w p r hi hj q x hg]
    exact against_congr w G r fun b _ ht => (at_time w p hj q b ht eq x).symm
  simp only [insideOnly,c,Finset.sum_sub_distrib,Trace.emit w p r _ hg,
    pair_integral w p i j q _ r hg]
  conv_rhs =>
    enter [1,2]
    rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← Finset.mul_sum,Order.edge_eq,ctOnly,diff,Branch.surface]
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
  abel

def lateSide (i j : Vec) (e : ℝ) (k l : Vec) (z : Tag) (h : ℝ) : ℂ :=
  if hh : 0<h then Tilt.sumEnd p q (Mean.up h k) (Mean.up h l)
    (fun _ G r => insideOnly (phys w hh) p q i j (tilt (e/h) G) r) z else 0

def timeIntegral (K : Mom) (e h : ℝ) :=
  ∑ q : Bool, ∑ z : Tag, lateSide w p q (K 0) (K 1) e (K 2) (K 3) z h

lemma regular {G : Weight n} (e : ℝ) (u : acceptable w G) : acceptable w (tilt e G) := by
  have c : Continuous (Tilt.switch (n := n) e) := by unfold Tilt.switch Tilt.length; fun_prop
  exact fun z => c.continuousOn.mul (u z)

include hi hj in
lemma restore_tag (eq : mag i = mag j) {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
    (hh : 0<h) (z : Tag) :
    lateSide w p q i j e k l z h =
      Tilt.arm w p q i j e k l z h + contribution w p q i j e k l z h := by
  rcases z with x|⟨_|_,y⟩ <;> simp only [lateSide,Tilt.sumEnd,Tilt.arm,Tilt.ordered,
    contribution,attach,edgeAt,dite_eq_left hh]
  · exact undo _ p hi hj q eq _ (regular _ _ (direct_reg _ p _ _ _ _))
  · exact undo _ p hi hj q eq _ (regular _ _ (mix_reg _ p _ _ (Mean.pos hh hl) _ _))
  · exact undo _ p hi hj q eq _ (regular _ _ (mix_reg _ p _ _ (Mean.pos hh hk) _ _))

lemma raw_input (K : Mom) (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1))
    (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3)) (eq : mag (K 0) = mag (K 1))
    (hh : 0<h) :
    timeIntegral w p K e h = rest w p K e h := by
  simp only [timeIntegral,rest,Tilt.integralSum,addition,restore_tag w p h0 h1 _ eq h2 h3 hh,
    Finset.sum_add_distrib]
end MWZ.Common
