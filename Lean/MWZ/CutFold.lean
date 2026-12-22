module
public import MWZ.CutDirect
/-! Regroup exactly the 98 routings. No dummy ordered term is omitted
when the two hard scales coincide. -/
open Complex MeasureTheory Clock Clock.Bulk
@[expose] public noncomputable section
namespace MWZ.Window.Split

abbrev Data := Bool → Bool → ℂ
def pack {n : ℕ} (w : Cutoffs) (s m : ℝ) (F : Weight n) (i : Fin n) : Data :=
  fun b a => ∑ t : Signs n, if t i = a then half w F i s m b t else 0

def tensor (A B : Data) (flip : Bool) :=
  if flip then ∑ b : Bool, (A b true + A b false) * B (!b) b
  else ∑ b : Bool, A b (!b) * (B (!b) true + B (!b) false)

lemma swap (A B : Data) (flip : Bool) :
    tensor B A (!flip) = tensor A B flip := by
  cases flip <;> simp only [tensor,Bool.not_true,Bool.not_false,ite_true,Fintype.sum_bool,
    Bool.false_eq_true,ite_false] <;> ring

lemma tensor_add (A B C : Data) (f : Bool) :
    tensor (A+B) C f = tensor A C f + tensor B C f := by
  cases f <;> simp only [tensor,ite_true,Fintype.sum_bool,Pi.add_apply,Bool.false_eq_true,ite_false] <;> ring

lemma add_tensor (A B C : Data) (f : Bool) :
    tensor A (B+C) f = tensor A B f + tensor A C f := by
  cases f <;> simp only [tensor,ite_true,Fintype.sum_bool,Pi.add_apply,Bool.false_eq_true,ite_false] <;> ring

variable (w : Cutoffs) (p : Model) (s : ℝ)
lemma pack_all {n : ℕ} (m : ℝ) (F : Weight n) (i : Fin n) (b : Bool) :
    pack w s m F i b true + pack w s m F i b false = ∑ t, half w F i s m b t := by
  simp only [pack,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by cases t i <;> simp

lemma product_eq {u v : ℕ} (F : Weight u) (G : Weight v) (i : Fin u) (j : Fin v)
    (m : ℝ) (flip : Bool) :
    product w F G i j s m flip = tensor (pack w s m F i) (pack w s m G j) flip := by
  cases flip <;> simp only [product,tensor,pack_all,Bool.false_eq_true,ite_true,ite_false]
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    unfold pack
    exact Finset.sum_congr rfl fun t _ => by cases t i <;> cases b <;> simp
  · rfl

def D (i j : Vec) (q : Bool) (x : Option Bool) :=
  pack w s p.m (direct p i j q x) 0
def H (i j : Vec) (q y : Bool) :=
  pack w s p.m (mixed p i j q y) 0

def D3 (i j : Vec) (q : Bool) : Data :=
  D w p s i j q none + (D w p s i j q (some false) + D w p s i j q (some true))
def H4 (i j : Vec) (q : Bool) : Data :=
  H w p s i j q true + H w p s i j q false +
    (H w p s j i q true + H w p s j i q false)

def stub (i j : Vec) (q : Bool) := D3 w p s i j q + H4 w p s i j q

def sew (X : Vec → Vec → Bool → Data) (k : Mom) (f : Bool) :=
  ∑ q : Bool, tensor (X (k 0) (k 1) q) (X (k 2) (k 3) (!q)) f

def flipAt (k : Mom) := decide (mag (k 2)+mag (k 3) < mag (k 0)+mag (k 1))

def tie (k : Mom) :=
  ∑ q : Bool,
    (tensor (D3 w p s (k 2) (k 3) q) (H4 w p s (k 0) (k 1) (!q)) false -
    tensor (D3 w p s (k 2) (k 3) q) (H4 w p s (k 0) (k 1) (!q)) true)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 9000 in
lemma collect_all (k : Mom) :
    halves w p s k = sew (stub w p s) k (flipAt k) +
      if mag (k 0)+mag (k 1) = mag (k 2)+mag (k 3) then tie w p s k else 0 := by
  let a := mag (k 0)+mag (k 1)
  let b := mag (k 2)+mag (k 3)
  let f := flipAt k
  let g := decide (a < b)
  have eq : halves w p s k =
      ∑ q : Bool, (tensor (D3 w p s (k 0) (k 1) q) (D3 w p s (k 2) (k 3) (!q)) f +
        tensor (D3 w p s (k 0) (k 1) q) (H4 w p s (k 2) (k 3) (!q)) f +
        tensor (D3 w p s (k 2) (k 3) q) (H4 w p s (k 0) (k 1) (!q)) g +
        tensor (H4 w p s (k 0) (k 1) q) (H4 w p s (k 2) (k 3) (!q)) f) := by
    simp only [halves,collapsed,attach,plain,pairB,pairC,choicesB,choicesC,bits,chargedChoices,
      List.map_append,List.sum_append,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.cons_append,
      List.sum_cons,List.sum_nil,joined,Item.reroute,List.getD,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,Bool.not_true,Bool.not_false,product_eq,
      D3,H4,D,H,Fintype.sum_bool,tensor_add,add_tensor,f,g,flipAt,a,b,
      add_comm (mag (k 1)) (mag (k 0)),add_comm (mag (k 3)) (mag (k 2)),add_zero]
    ac_rfl
  rw [eq]
  rcases lt_trichotomy a b with h|h|h
  · have e : g = !f := by
      change decide (a < b) = !(decide (b < a))
      simp [h,h.not_gt]
    rw [ite_eq_right h.ne]
    simp only [e,swap,sew,stub,tensor_add,add_tensor,Fintype.sum_bool,Bool.not_true,Bool.not_false,add_zero]
    ac_rfl
  · have e : g = false := decide_eq_false (not_lt_of_ge h.ge)
    have i : f = false := decide_eq_false (not_lt_of_ge h.le)
    rw [ite_eq_left h]
    simp only [e,i,show flipAt k = false from i,sew,tie,stub,tensor_add,add_tensor,
      Fintype.sum_bool,Bool.not_true,Bool.not_false,show ∀ A B, tensor A B true = tensor B A false
        from fun A B => swap B A false]
    ring
  · have e : g = !f := by
      change decide (a < b) = !(decide (b < a))
      simp [h,h.not_gt]
    rw [ite_eq_right h.ne']
    simp only [e,swap,sew,stub,tensor_add,add_tensor,Fintype.sum_bool,Bool.not_true,Bool.not_false,add_zero]
    ac_rfl
end MWZ.Window.Split
