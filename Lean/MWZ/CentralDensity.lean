module
public import MWZ.CentralLedger
public import MWZ.CentralTail
open Complex Set MeasureTheory Clock Clock.Bulk Filter
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order
variable (w : Cutoffs) (p : Model) {i j : Vec} (q b u : Bool)

def reducedSum (i j : Vec) : Wave := fun t =>
  ∑ x : Tag, (arm w p i j q b u x).bulk t

lemma sum_reg : Reg (reducedSum w p q b u i j) :=
  continuousOn_finsetSum _ (fun x _ => (arm w p i j q b u x).cb)

lemma volume (d : Cutoffs) (hd : d.a ≤ d.b) (hj : 0 < mag j) (eq : mag i = mag j) :
    total d (reducedSum w p q b u i j) = volumePart d p i j q b (index p.m u) := by
  have mix (k : Vec) (y : Bool) (v : ℝ) :
      total d (reduced p k q b v y) =
      I * MWZ.sign b * multiplier p * pinch (Δ v) (coefficient p q y v) *
        contact d p (mag k) q b v := by
    unfold total reduced
    rw [intervalIntegral.integral_const_mul]
    rfl
  have a := direct_three d p hd hj eq q b (index p.m u)
  simp only [triplet,mono_total w p i j q b _ d hd] at a
  unfold total reducedSum
  rw [intervalIntegral.integral_finsetSum (f := fun x => (arm w p i j q b u x).bulk)
    (fun x _ => integrable d (arm w p i j q b u x).cb)]
  change (∑ x : Tag, total d (arm w p i j q b u x).bulk) = _
  simp only [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,
    arm,plain,mixedArm,ite_eq_left hj,mix,eq,volumePart,endpoint,pinch]
  linear_combination a

lemma scaled_reg (hj : 0 < mag j) (v : ℝ) :
    Reg (scaled p (mag j) q b v) := by
  let E := endpoint p q v
  let U := Dyson.leg (mag j) b
  have h (z : ℂ) : Reg (Bulk.power z) :=
    fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt
  have c : Reg (Ray.current E (mag j) (-(mag j)^2) b) :=
    (continuousOn_const.mul (U.cf.pow 2)).add (continuousOn_const.mul (ccross U U _))
  exact ((((conformal.pow 4).mul (h (ix (freq p q)))).mul (h (Δ v))).mul c).congr
    (fun t ht => (Ray.physical_density E _ v rfl hj ht b).symm)

theorem density (hj : 0 < mag j) (eq : mag i = mag j) (hz : i+j = 0)
    {t : ℝ} (ht : t < 0) :
    reducedSum w p q b u i j t = I * MWZ.sign b * scaled p (mag j) q b (index p.m u) t := by
  let d : Cutoffs := ⟨t,t/2,ht,by linarith⟩
  have h := upper_deriv d (sum_reg w p (i := i) (j := j) q b u) ht
  have k := upper_deriv d (cmul (f := fun _ => I * MWZ.sign b)
    continuousOn_const (scaled_reg p q b hj (index p.m u))) ht
  apply neg_injective
  apply h.unique
  apply k.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (show t < d.b by dsimp [d]; linarith)] with x hx
  let D : Cutoffs := ⟨x,d.b,lt_trans hx d.hb,d.hb⟩
  change total D _ = total D _
  rw [volume w p q b u D (le_of_lt hx) hj eq,physical_eq D p q b _ hj eq]
  simp only [physicalPart,correction,hz,show mag (0:Vec)=0 by simp [mag,scalar],
    ofReal_zero,zero_pow (by decide : 2≠0),zero_div,zero_mul,mul_zero,sub_zero,
    total,intervalIntegral.integral_const_mul]

end MWZ.Central
