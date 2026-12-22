module
public import MWZ.MoveOuter
import all MWZ.FiniteCollapsed
/-! Isolate the two nonlocal powers by a translation of log(ks).
No hard-ratio tail enters this translation. -/
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed

def shift (m s : ℝ) := s * Real.exp (Real.pi/(2*m))
lemma shift_pos (m : ℝ) {s : ℝ} (hs : 0 < s) : 0 < shift m s :=
  mul_pos hs (Real.exp_pos _)

lemma shift_phase {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    Modes.osc m (shift m s) = Modes.osc m s * I := by
  rw [shift,osc_mul m hs (Real.exp_pos _)]
  congr 1
  rw [Modes.osc,Real.log_exp,show m*(Real.pi/(2*m))=Real.pi/2 by field_simp,ix]
  push_cast
  exact exp_pi_div_two_mul_I

lemma step_amp {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (b u : Bool) :
    amp (shift m s) m b u = (if u then I else -I)*amp s m b u := by
  cases b <;> cases u <;> simp [amp,term,shift_phase hm hs] <;> ring

lemma cross_shift {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (u d f : Bool) (X Y : Block) :
    tensor (column (shift m s) m u X) (column (shift m s) m d Y) f =
    ((if u then I else -I)*(if d then I else -I)) *
    tensor (column s m u X) (column s m d Y) f := by
  cases f <;> simp only [tensor,column,step_amp hm hs,Fintype.sum_bool,
    Bool.false_eq_true,ite_true,ite_false] <;> ring

theorem difference {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (f : Bool) (X Y : Block) :
    tensor (weighted s m X) (weighted s m Y) f -
      tensor (weighted (shift m s) m X) (weighted (shift m s) m Y) f =
        2 * ∑ u : Bool, joinedAt s m u X Y := by
  have a (u : Bool) : joinedAt (shift m s) m u X Y = -joinedAt s m u X Y := by
    rw [← equal_labels _ _ _ f,cross_shift hm hs,equal_labels]
    cases u <;> simp [← sq,I_sq]
  have c (u : Bool) :
      tensor (column (shift m s) m u X) (column (shift m s) m (!u) Y) f =
      tensor (column s m u X) (column s m (!u) Y) f := by
    rw [cross_shift hm hs]
    cases u <;> simp [← sq,I_sq]
  rw [separate_labels,separate_labels]
  simp_rw [a,c,Finset.sum_neg_distrib]
  ring

lemma unique_value {F : InIn.Reg} {x y : ℂ} (a : Evaluates F x) (b : Evaluates F y) : x=y := by
  obtain ⟨_,ha,ea⟩ := a
  obtain ⟨_,hb,eb⟩ := b
  apply tendsto_nhds_unique ea
  apply eb.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact tendsto_nhds_unique (hb e he) (ha e he)

variable (p : Model) (j l : Vec)
def foldedValue (ks : ℝ) :=
  ∑ q : Bool, tensor (answer p ks j q) (answer p ks l (!q)) (decide (mag l < mag j))

def paper (ks : ℝ) : ℂ :=
  TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag j) (mag j) (mag l) (mag l) ks

theorem contrast (hj : 0 < mag j) (hl : 0 < mag l) (ha : p.α ≠ 0)
    {s t : ℝ} (hs : 0<s) (ht : 0<t) :
    paper p j l s - paper p j l t = foldedValue p j l s - foldedValue p j l t := by
  have a (k : ℝ) : Evaluates (fun e r => Ray.rectangle p e r k (mag j) (mag l))
      (foldedValue p j l k) :=
    sewing (A := fun q e r => Ray.dataAt p e r k (mag j) q)
      (B := fun q e r => Ray.dataAt p e r k (mag l) q)
      (X := answer p k j) (Y := answer p k l)
      (fun q => ray_side p q hj k) (fun q => ray_side p q hl k) _
  obtain ⟨A,x,u⟩ := Ray.clock_finite p hj hl hs ha 0
  obtain ⟨B,y,v⟩ := Ray.clock_finite p hj hl ht ha 0
  apply tendsto_nhds_unique (u.sub v)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have k := (a s).add ((a t).scale (-1))
  have g := (x h hh).add ((y h hh).scale (-1))
  simp only [neg_one_mul,← sub_eq_add_neg] at g k
  apply unique_value k
  apply g.congr
  intro e r _ _
  unfold Ray.clockIntegral
  ring
end MWZ.Moving
