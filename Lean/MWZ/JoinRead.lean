module
public import MWZ.JoinExpand
/-! Evaluate the actual asymptotic coefficients, with the past mean
and the later vertex switches released at the same rate. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Window.Late
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
def answer (K : Mom) :=
  packet p u (Common.arm p (K 1) q) * sumAt (index p.m (!u)) (out p (K 3) (!q))

def observe (K : Mom) : Reg :=
  fun e => observation (fun W => coeff W p q u K (min e 1)) e

lemma same_end (k l : Vec) (W : Cutoffs) (h : w.b=W.b) :
    right w p q u e k l = right W p q u e k l := by
  unfold right
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases z with x|⟨_|_,y⟩ <;> simp only [Tilt.osc,Tilt.sumEnd,Tilt.second,h]

lemma split_at (K : Mom) {x : ℝ} (hx : 0<x) :
    observe p q u K e x =
    observation (fun w => earlier p q u (K 0) (K 1) w.a) e x *
      right (frame (-1) x) p q u (min e 1) (K 2) (K 3) := by
  let g := fun w : Cutoffs => earlier p q u (K 0) (K 1) w.a
  let z := right (frame (-1) x) p q u (min e 1) (K 2) (K 3)
  have t (b : ℝ) : sampleAt (fun w => coeff w p q u K (min e 1)) x b =
      sampleAt g x b * z := by
    by_cases s : 0<x ∧ 0<b
    · simp only [sampleAt,dite_eq_left s,coeff,g,z]
      congr 1
      apply same_end
      rw [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<x from ⟨by norm_num,hx⟩)]
      rfl
    · simp [sampleAt,s]
  change average e x _ = average e x (sampleAt g x) * z
  rw [InIn.average,InIn.average,add_mul,← intervalIntegral.integral_mul_const]
  simp only [t,mul_assoc]

include H in
theorem evaluate (hl : 0<p.l) :
    let K := sortedMom (X 0)
    Evaluates (observe p q u K) (answer p q u K) := by
  intro K
  obtain ⟨L,M,N⟩ := (weighted p q u (Trace.pos H 1) (Trace.aligned H).1.1
    (Surface.early H) hl).earlier.2
  refine ⟨fun e => L e * ∑ z, Tilt.valued p q u (K 2) (K 3) (min e 1) z, ?_, ?_⟩
  · intro e he
    have b := tendsto_finsetSum Finset.univ fun z _ => Tilt.value_at p (Trace.pos H 2)
      (Trace.pos H 3) q u (lt_min he one_pos) (min_le_right _ _) (show (-1:ℝ)<0 by norm_num) z
    apply ((M e he).mul b).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (split_at p q u K (mem_Ioi.mp hx)).symm
  · apply (N.mul (Past.all_right p (Trace.pos H 2) (Trace.pos H 3)
      (Trace.aligned H).1.2 (Trace.aligned H).2 q u)).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
    rw [min_eq_left he.2.le]
end MWZ.Join
