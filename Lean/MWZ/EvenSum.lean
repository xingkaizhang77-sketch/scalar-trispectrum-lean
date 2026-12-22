module
public import MWZ.EvenMove
/-! The analytic and oscillatory parts of the ordered remainder. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
    (ha : a<0) (eq : mag i = mag j) (he : 0<e) (he' : e≤1)

def bare (k l : Vec) : Weight 1 := Split.direct p k l (!q) none

def jump (ha : a<0) (k l : Vec) (e : ℝ) (x : ℝ × ℝ) :=
  test p q true hi hj ha e (mask (bare p q k l) 0 true) 0 x -
  test p q false hi hj ha e (mask (bare p q k l) 0 true) 0 x

lemma jump_eq {x : ℝ × ℝ} (hx : 0<x.1 ∧ x.2<0) (eq : mag i = mag j) :
    jump p q hi hj ha k l e x =
    against (R a x) (Tilt.tilt e (mask (bare p q k l) 0 true)) 0
      (fun _ t => val p q hi hj ha x true t - val p q hi hj ha x false t) := by
  simp only [jump,test,against,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have g := Common.regular (R a x) e (mask_reg _ true 0 (direct_reg _ p k l (!q) none))
  simp only [mul_sub,bare]
  exact (integral_sub (finite p q true hi hj ha eq hx 0 g s)
    (finite p q false hi hj ha eq hx 0 g s)).symm

lemma split_none (x : ℝ × ℝ) :
    tag p q hi hj ha k l e (.inl none) x - jump p q hi hj ha k l e x =
    test p q false hi hj ha e (bare p q k l) 0 x := by
  change row p q hi hj ha e (bare p q k l) 0 x - _ = _
  rw [parts,Fintype.sum_bool,jump,add_sub_sub_cancel]
  simp only [test,against,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases b : s 0 <;> simp [Tilt.tilt,mask,b]

include hk hl eq he he' in
theorem row_limit :
    Tendsto (fun x => (∑ z : Tag, tag p q hi hj ha k l e z x) - jump p q hi hj ha k l e x)
      joint (𝓝 0) := by
  let U := Finset.univ.erase (Sum.inl none : Tag)
  have g := tendsto_finsetSum U
    (fun z hz => regular_tag p q hi hj hk hl ha eq he he' z (Finset.mem_erase.mp hz).1)
  simp only [Finset.sum_const_zero] at g
  have d := g.add (diagonal p q false hi hj hk hl ha eq he he')
  rw [add_zero] at d
  apply d.congr
  intro x
  rw [← bare,← split_none,← add_sub_assoc]
  exact congrArg (fun y => y - _) (Finset.sum_erase_add _ _ (Finset.mem_univ (.inl none : Tag)))

include hk hl eq he he' in
theorem cycled :
    Tendsto (fun x => Mean.cycle p q x.1 *
      ((∑ z : Tag, tag p q hi hj ha k l e z x) - jump p q hi hj ha k l e x))
      joint (𝓝 0) := by
  have t := (row_limit p q hi hj hk hl ha eq he he').norm
  rw [norm_zero] at t
  apply squeeze_zero_norm' _ t
  filter_upwards [start] with x hx
  rw [norm_mul,Mean.unit p q hx.1,one_mul]

end MWZ.Even
