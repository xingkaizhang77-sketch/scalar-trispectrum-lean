module
public import MWZ.RawSum
/-! At zero regulator the added integral is precisely the difference
between the two finite subtractions on the ordered pair. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Tilt
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) {n : ℕ} {e h : ℝ}

variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
lemma unweighted (hh : 0<h) (z : Tag) :
    contribution w p q i j 0 k l z h =
    outsideTag (phys w hh) p (Mean.up h k) (Mean.up h l) (!q) z
      (Trace.emitted p (diff p i j q (phys w hh))) := by
  rcases z with x|⟨_|_,y⟩ <;> simp only [contribution,attach,edgeAt,dite_eq_left hh,
    zero_div,Tilt.off,outsideTag]

include hk hl in
lemma control (hh : 0<h) (z : Tag) :
    Tendsto (fun e => contribution w p q i j e k l z h) pos0
      (𝓝 (contribution w p q i j 0 k l z h)) := by
  have r : Tendsto (fun e => e/h) pos0 pos0 := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).div_const h
    · filter_upwards [self_mem_nhdsWithin] with e he using div_pos he hh
  let V := phys w hh
  let X := diff p i j q V
  have a (b : Bool) : ContinuousOn (Trace.emitted p X b) (Icc V.a V.b) := by
    unfold Trace.emitted
    simp only [Fintype.sum_bool]
    exact ((Mean.power V _).const_mul _).add ((Mean.power V _).const_mul _)
  rw [unweighted w p q hh z]
  rcases z with x|⟨_|_,y⟩ <;> simp only [contribution,attach,edgeAt,dite_eq_left hh,outsideTag]
  · exact (Tilt.release _ 0 (direct_reg _ p _ _ _ _) a).comp r
  · exact (Tilt.release _ 0 (mix_reg _ p _ _ (Mean.pos hh hl) _ _) a).comp r
  · exact (Tilt.release _ 0 (mix_reg _ p _ _ (Mean.pos hh hk) _ _) a).comp r

def delta (K : Mom) :=
  ∑ q : Bool, Local.products p.m (diff p (K 0) (K 1) q w)
    (Local.fp p (K 2) (K 3) (!q) w) false

lemma to_product (K : Mom) (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3)) (hh : 0<h) :
    addition w p K 0 h = delta (phys w hh) p (Span.change K h) := by
  unfold addition delta
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [unweighted w p b hh]
  apply Trace.product _ p b _ (Mean.pos hh h2) (Mean.pos hh h3)
  intro v
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (weights p _ _ _ _ v))

lemma switch_off (K : Mom) (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3)) (hh : 0<h) :
    Tendsto (fun e => addition w p K e h) pos0
      (𝓝 (delta (phys w hh) p (Span.change K h))) := by
  rw [← to_product w p K h2 h3 hh]
  exact tendsto_finsetSum Finset.univ fun b _ =>
    tendsto_finsetSum Finset.univ fun z _ => control w p b h2 h3 hh z
end MWZ.Common
