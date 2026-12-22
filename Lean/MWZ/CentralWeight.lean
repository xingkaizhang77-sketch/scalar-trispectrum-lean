module
public import MWZ.CentralPhase
/-! Direct comparison of the two charge orientations, without a cosine
projection. Both weights are fixed by the physical deltaWeight. -/
open Complex Clock Clock.Bulk Clock.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed
variable (p : Model) {k l x t : ℝ} (u : Bool)

def left (u : Bool) := normSq (BD.late (-index p.m u))
def right (u : Bool) := normSq (BD.late (index p.m u))
lemma thermal : weigh p u = (right p u:ℂ) - left p u := by
  obtain ⟨a,b,_⟩ := weights_eq p.m 1
  cases u <;> simp [weigh,a,b,right,left,index]
lemma swap : weigh p (!u) = - conj (weigh p u) := by
  cases u <;> simp [thermal,left,right,index]

def orient (k l x t : ℝ) (q u : Bool) :=
  ∑ b : Bool, weigh p u * MWZ.sign b * legAt p l (!q) b (!u) t * legAt p k q b u x

def branchKernel (h : ℝ) (u : Bool) (e X Y : ℝ) :=
  let E := endAt p u
  cis (E.w*Real.log (1/h)) * commutator E E (1/h) (left p u) (right p u) e X Y

def sumKernel (h e X Y : ℝ) :=
  ∑ u : Bool, (branchKernel p h u e X Y + conj (branchKernel p h u e X Y))

variable (hk : 0 < k) (hl : 0 < l) (hx : x < 0) (ht : t < x)
include hk hl ht in
lemma inside : 1/(k/l)*coord k x < coord l t := by
  unfold coord
  field_simp
  linarith

include hk hl hx ht
lemma positive :
    orient p k l x t true u =
    norm k l * branchKernel p (k/l) u 0 (coord k x) (coord l t) := by
  simp only [orient,branchKernel,InIn.commutator,ite_eq_left (inside hk hl ht),Fintype.sum_bool,
    Bool.not_true,backward p _ u hl (ht.trans hx),Bool.not_false,forward p _ u hk hx,
    forward p _ u hl (ht.trans hx),MWZ.sign,Bool.false_eq_true,ite_false,ite_true,
    mul_one,mul_neg,map_mul,map_neg,map_one,conj_I]
  rw [← mul_assoc (norm k l),← phase hk hl]
  simp only [thermal]
  ring_nf
  simp only [I_sq]
  ring

lemma negative :
    orient p k l x t false (!u) = conj (orient p k l x t true u) := by
  simp only [orient,Fintype.sum_bool,Bool.not_false,Bool.not_true,Bool.not_not,
    backward p _ u hk hx,backward p _ u hl (ht.trans hx),swap p u,MWZ.sign,
    Bool.false_eq_true,ite_false,ite_true,map_add,map_mul,map_neg,map_one,starRingEnd_self_apply]
  ring

theorem sk :
    kernel p k l x t = norm k l * sumKernel p (k/l) 0 (coord k x) (coord l t) := by
  have e : kernel p k l x t =
      ∑ q : Bool, ∑ u : Bool, orient p k l x t q u :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have f := negative p true hk hl hx ht
  have g := negative p false hk hl hx ht
  rw [Bool.not_true] at f
  rw [Bool.not_false] at g
  have r : conj (norm k l) = norm k l := by simp [norm,map_ofNat]
  rw [e]
  simp only [sumKernel,Fintype.sum_bool,f,g,positive p _ hk hl hx ht,map_mul,r]
  ring

end MWZ.Central
