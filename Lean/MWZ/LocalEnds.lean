module
public import MWZ.LocalPaper
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Local
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Link

variable (p : Model) (i j : Vec) (q : Bool)
def edge (w : Cutoffs) : Block := fun a v =>
  localCT p j q a v w - common p i j q a v w
def fp (w : Cutoffs) : Block := rawAt w p i j q + edge p i j q w

lemma read_fp (hj : 0 < mag j) (eq : mag i = mag j) (h : i+j=0) (a u : Bool) :
    Reads (fun w => fp p i j q w a (index p.m u)) (out p j q a (index p.m u)) := by
  apply reads_window (read_raw p hj eq q a (v := index p.m u) (by cases u <;> simp [index]))
  intro w _
  simp only [fp,edge,Pi.add_apply,cutBranch,restore,correction,h]
  have z : mag (0:Vec)=0 := by simp [mag,scalar]
  simp only [z,ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul,
    intervalIntegral.integral_zero,mul_zero,add_zero,sub_eq_add_neg,add_assoc]

lemma edge_sum (w : Cutoffs) (v : ℝ) :
    sumAt v (edge p i j q w) = 0 := by
  simp only [sumAt,edge,localCT,Moving.phase,MWZ.sign,common,Bool.false_eq_true,ite_true,ite_false]
  ring

lemma sum_right (m : ℝ) (X Y W : Block) (h : ∀ v, sumAt v W = 0) :
    products m X (Y+W) false = products m X Y false := by
  unfold products
  refine Finset.sum_congr rfl fun u _ => ?_
  have a := h (index m (!u))
  rw [sumAt,add_eq_zero_iff_eq_neg] at a
  simp only [tensor,ite_false,Bool.false_eq_true,column,Pi.add_apply,a]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma sum_left (m : ℝ) (X Y W : Block) (h : ∀ v, sumAt v W = 0) :
    products m (X+W) Y true = products m X Y true := by
  unfold products
  refine Finset.sum_congr rfl fun u _ => ?_
  have a := h (index m u)
  rw [sumAt,add_eq_zero_iff_eq_neg] at a
  simp only [tensor,ite_true,column,Pi.add_apply,a]
  refine Finset.sum_congr rfl fun _ _ => by ring

def pairCut (K : Mom) (l r : Cutoffs) :=
  ∑ q : Bool, products p.m (fp p (K 0) (K 1) q l) (fp p (K 2) (K 3) (!q) r) (flipAt K)
def earlier (K : Mom) (l r : Cutoffs) :=
  ∑ q : Bool,
    if flipAt K then
      products p.m (rawAt l p (K 0) (K 1) q) (edge p (K 2) (K 3) (!q) r) true
    else
      products p.m (edge p (K 0) (K 1) q l) (rawAt r p (K 2) (K 3) (!q)) false

lemma edge_eq (K : Mom) (l r : Cutoffs) :
    pairCut p K l r = off p K l r + earlier p K l r := by
  rw [pairCut,off,earlier,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold fp
  cases flipAt K
  · rw [sum_right _ _ _ _ (edge_sum p _ _ _ _),ite_eq_right (by decide)]
    simp only [products,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [tensor,column,Pi.add_apply,ite_false,Bool.false_eq_true,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · rw [sum_left _ _ _ _ (edge_sum p _ _ _ _),ite_eq_left rfl]
    simp only [products,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [tensor,column,Pi.add_apply,ite_true,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
end MWZ.Local
