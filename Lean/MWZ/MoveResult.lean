module
public import MWZ.MoveAngle
public import MWZ.MoveSwitch
open Complex Filter Asymptotics Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split

variable (p : Model)
def angular (k u ks : ℝ) :=
  (∑ q : Bool, tensor (atAngle p ks k q) (atAngle p ks u (!q)) (decide (u < k))) -
   ∑ q : Bool, tensor (atScale p ks k q) (atScale p ks u (!q)) (decide (u < k))

theorem quadratic (k u : ℝ) : small (angular p k u) := by
  have r (q : Bool) (f : Bool) :
      Near (fun x => tensor (atAngle p x k q) (atAngle p x u (!q)) f)
        (fun x => tensor (atScale p x k q) (atScale p x u (!q)) f) := by
    have A := side_near p k q
    have B := side_near p u (!q)
    cases f
    · have d (t : Bool) := (A t (!t)).mul ((B (!t) true).add (B (!t) false))
      simp only [tensor,Bool.false_eq_true,ite_false,Fintype.sum_bool]
      exact (d true).add (d false)
    · have d (t : Bool) := ((A t true).add (A t false)).mul (B (!t) t)
      simp only [tensor,ite_true,Fintype.sum_bool]
      exact (d true).add (d false)
  unfold angular
  simp only [Fintype.sum_bool]
  exact ((r true (decide (u < k))).add (r false (decide (u < k)))).delta

theorem angular_zero (k u : ℝ) : Tendsto (angular p k u) (𝓝[>] 0) (𝓝 0) := by
  apply (quadratic p k u).trans_tendsto
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
    ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).pow 2))

def joinedAngle (ks : ℝ) (i j k l : Vec) (e r : ℝ) :=
  ∑ q : Bool, tensor (withAngle p ks i j q e r) (withAngle p ks k l (!q) e r)
    (decide (mag l < mag j))

def clock (ks : ℝ) (i j k l : Vec) (n : ℕ) (h : ℝ) : InIn.Reg := fun e r =>
  joinedAngle p ks i j k l e r + Ray.tail p e r (mag j) (mag l) n h

variable {i j k l : Vec} {ks : ℝ}
variable (hj : 0 < mag j) (hl : 0 < mag l) (ij : mag i = mag j) (kl : mag k = mag l) (hs : 0 < ks)
    (left : mag (i+j)=ks) (right : mag (k+l)=ks)
include hj hl ij kl hs left right

theorem read_angle :
    Evaluates (fun e r => joinedAngle p ks i j k l e r - joined p ks i j k l e r)
      (angular p (mag j) (mag l) ks) := by
  have t := sewing (A := withAngle p ks i j) (B := withAngle p ks k l)
    (X := atAngle p ks (mag j)) (Y := atAngle p ks (mag l))
    (full_side p hj ij hs left) (full_side p hl kl hs right) (decide (mag l < mag j))
  have z := sewing (A := realSide p ks i j) (B := realSide p ks k l)
    (X := answer p ks j) (Y := answer p ks l)
    (fun q => real_side p q hj ij hs) (fun q => real_side p q hl kl hs) (decide (mag l < mag j))
  have c := t.add (z.scale (-1))
  simp only [neg_one_mul,← sub_eq_add_neg] at c
  exact c

theorem from_pairs (ha : p.α ≠ 0) (n : ℕ) :
    Ordered.EvaluatesOrdered (clock p ks i j k l n)
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag j) (mag j) (mag l) (mag l) ks +
        angular p (mag j) (mag l) ks) := by
  obtain ⟨F,a,b⟩ := finite p hj hl ij kl hs ha n
  refine ⟨_,fun h hh => ?_, b.add_const (angular p (mag j) (mag l) ks)⟩
  apply ((a h hh).add (read_angle p hj hl ij kl hs left right)).congr
  intro e r _ _
  unfold measured clock
  ring
end MWZ.Moving
