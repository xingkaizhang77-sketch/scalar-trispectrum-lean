module
public import MWZ.CentralOuter
/-! Decompose the ordered SK remainder before taking a boundary value.
The open branch index b is the index shared by the two ordered ends. -/
open Complex Set MeasureTheory Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order
variable (w : Cutoffs) (p : Model) {i j : Vec} (q b : Bool) (z : Tag)

def response (i j : Vec) (q : Bool) (z : Tag) (b : Bool) (t : ℝ) :=
  ∑ u : Bool, basis p u t *
    (MWZ.sign b * upper w (arm w p i j q b u z).raw t +
      side w p i j q (index p.m u) z)

lemma response_reg (i j : Vec) : Reg (response w p i j q z b) := by
  unfold response
  apply continuousOn_finsetSum
  intro u _
  have r : Reg (basis p u) :=
    (show Reg (Bulk.power (Δ (-index p.m u))) from fun t ht =>
      (power_deriv _ t ht).continuousAt.continuousWithinAt).mul continuousOn_const
  exact r.mul ((continuousOn_const.mul (upper_reg w (arm w p i j q b u z).cr)).add continuousOn_const)

variable {t : ℝ} (hj : 0 < mag j) (eq : mag i = mag j) (ht : t ∈ Icc w.a w.b)
include hj eq ht in
lemma mixed_inner (y : Bool) :
    act w p.m (Split.mixed p i j q y) 0 b t =
    ∑ u : Bool, basis p u t * (MWZ.sign b *
      upper w (waveAt (index p.m u) (sourceAt w p j q y b)) t) := by
  let d := restrictTo t w.b (ht.2.trans_lt w.hb) w.hb
  rw [act_power w p hj q y b ht eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e := source_integral w p j q b (index p.m u) hj y d
  change upper w _ t = _ at e
  rw [e]
  cases b <;> simp only [MWZ.sign,ite_true,Bool.false_eq_true,ite_false] <;> ring

include hj eq ht in
lemma inner_value :
    inside w p i j q z b t = ∑ u : Bool, basis p u t *
      (MWZ.sign b * upper w (arm w p i j q b u z).raw t) := by
  simp only [raw_arm]
  rcases z with x|⟨_|_,y⟩
  · rw [inside,direct_power w p i j q b x ht,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mono_total w p _ _ _ _ _ _ ht.2]
    change MWZ.sign b * (basis p u t * upper w _ t) = _
    ring
  · exact mixed_inner w p q b hj eq ht y
  · exact mixed_inner w p q b (eq.symm ▸ hj) eq.symm ht y

include hj eq ht in
lemma kernel_value : clean w p i j q z b t = response w p i j q z b t := by
  rw [← at_time w p hj q b ht eq z,inner_value w p q b z hj eq ht,field,response,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [basis,Flux.index_not]
  ring

def rawPiece (A B : Arm) (s : ℂ) :=
  MWZ.sign b * triangle w A.raw B.raw + s * total w B.raw

def weigh (u : Bool) := -deltaWeight p.m 1 u u

def pair (i j k l : Vec) (q b : Bool) (x z : Tag) (u : Bool) :=
  weigh p u * rawPiece w b (arm w p i j q b u x) (arm w p k l (!q) b (!u) z)
    (side w p i j q (index p.m u) x)

lemma ordered_pair (i j k l : Vec) (x : Tag) :
    total w (fun t => body w p k l (!q) b z t * response w p i j q x b t) =
    ∑ u, pair w p i j k l q b x z u := by
  let A := fun u => arm w p i j q b u x
  let B := fun u => arm w p k l (!q) b (!u) z
  let s := fun u => side w p i j q (index p.m u) x
  let f := fun u t => weigh p u *
    (MWZ.sign b * ((B u).raw t * upper w (A u).raw t) + s u * (B u).raw t)
  have h (u : Bool) : Reg (f u) := continuousOn_const.mul
    ((continuousOn_const.mul ((B u).cr.mul (upper_reg w (A u).cr))).add
      (continuousOn_const.mul (B u).cr))
  trans total w (fun t => ∑ u, f u t)
  · apply intervalIntegral.integral_congr
    intro t _
    simp only [response,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [f,B,raw_arm,waveAt,Flux.index_not,basis,weigh,A,s]
    ring
  · unfold total
    rw [intervalIntegral.integral_finsetSum (f := f) (fun u _ => integrable w (h u))]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [f]
    have h₁ : Reg (fun t => MWZ.sign b * ((B u).raw t * upper w (A u).raw t)) :=
      continuousOn_const.mul ((B u).cr.mul (upper_reg w (A u).cr))
    have h₂ : Reg (fun t => s u * (B u).raw t) := continuousOn_const.mul (B u).cr
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (integrable w h₁) (integrable w h₂),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    rfl

variable {k l : Vec}
include hj eq in
theorem ordered_tag (hw : w.a ≤ w.b) (hl : 0 < mag l) (ek : mag k = mag l) (x : Tag) :
    outsideTag w p k l (!q) z (clean w p i j q x) =
    ∑ a, ∑ u, pair w p i j k l q a x z u := by
  trans outsideTag w p k l (!q) z (response w p i j q x)
  · have g (a : Bool) (r : ℝ) (h : r ∈ Icc w.a w.b) :=
      kernel_value w p q a x hj eq h
    rcases z with _|⟨_|_,_⟩ <;> apply against_congr w _ _ g
  · rw [contract_outer w p (!q) _ (fun a => response_reg w p q a x i j) hw hl ek]
    exact Finset.sum_congr rfl fun a _ => ordered_pair w p q a z i j k l x
end MWZ.Central
