module
public import MWZ.CentralDensity
/-! Distribute the two branch sums under one ordered integration.
The diagonal x=t has zero interval measure. -/
open Complex Set MeasureTheory Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order

def wedge (w : Cutoffs) (F : ℝ → ℝ → ℂ) :=
  ∫ t in w.a..w.b, ∫ x in t..w.b, F x t

variable (w : Cutoffs) (p : Model) (K : Mom)
theorem wedge_congr (hw : w.a ≤ w.b) {F G : ℝ → ℝ → ℂ}
    (h : ∀ x t, t < x → x < 0 → F x t = G x t) :
    wedge w F = wedge w G := by
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [uIcc_of_le hw] at ht
  rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
  apply setIntegral_congr_fun measurableSet_Ioc
  exact fun x hx => h x t hx.1 (hx.2.trans_lt w.hb)

lemma wedge_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (A B : ι → Arm) :
    (∑ i, c i * triangle w (A i).bulk (B i).bulk) =
    wedge w (fun x t => ∑ i, c i * (B i).bulk t * (A i).bulk x) := by
  let f := fun i t => c i * (B i).bulk t * upper w (A i).bulk t
  have r (i) : Reg (f i) :=
    cmul (cmul continuousOn_const (B i).cb) (upper_reg w (A i).cb)
  trans ∫ t in w.a..w.b, ∑ i, f i t
  · rw [intervalIntegral.integral_finsetSum (f := f) (fun i _ => integrable w (r i))]
    simp only [f,triangle,total,mul_assoc,intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  let d : Cutoffs := ⟨t,w.b,InIn.negInterval w.ha w.hb ht,w.hb⟩
  rw [intervalIntegral.integral_finsetSum (f := fun i x => c i * (B i).bulk t * (A i).bulk x)
    (fun i _ => (integrable d (A i).cb).const_mul _)]
  simp only [f,upper,d,intervalIntegral.integral_const_mul]

def legAt (p : Model) (k : ℝ) (q b u : Bool) (t : ℝ) :=
  I * MWZ.sign b * scaled p k q b (index p.m u) t
def kernel (k l : ℝ) (x t : ℝ) :=
  ∑ q : Bool, ∑ b : Bool, ∑ u : Bool, weigh p u * MWZ.sign b *
    legAt p l (!q) b (!u) t * legAt p k q b u x

abbrev Routing := Bool × Tag × Tag × Bool × Bool

theorem folded (hw : w.a ≤ w.b) (hj : 0 < mag (K 1)) (hl : 0 < mag (K 3))
    (eq : mag (K 0) = mag (K 1)) (eq' : mag (K 2) = mag (K 3))
    (hi : K 0 + K 1 = 0) (hz : K 2 + K 3 = 0) :
    account w p K (propagation w) = wedge w (kernel p (mag (K 1)) (mag (K 3))) := by
  let A : Routing → Arm := fun ⟨q,x,_,b,u⟩ => arm w p (K 0) (K 1) q b u x
  let B : Routing → Arm := fun ⟨q,_,z,b,u⟩ => arm w p (K 2) (K 3) (!q) b (!u) z
  let c : Routing → ℂ := fun ⟨_,_,_,b,u⟩ => weigh p u * MWZ.sign b
  trans ∑ i, c i * triangle w (A i).bulk (B i).bulk
  · simp only [Fintype.sum_prod_type,A,B,c,account,propagation,mul_assoc]
  rw [wedge_sum]
  apply wedge_congr w hw
  intro x t h hx
  simp only [Fintype.sum_prod_type,A,B,c,kernel,legAt,← density w p _ _ _ hj eq hi hx,
    ← density w p _ _ _ hl eq' hz (h.trans hx),reducedSum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs =>
    arg 2; ext a; rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

end MWZ.Central
