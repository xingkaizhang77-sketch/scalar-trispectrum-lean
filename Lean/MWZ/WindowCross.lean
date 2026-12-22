module
public import MWZ.WindowPhysical

/-! Both Wick graphs of the four-vertex chain can be written using the
direct routing. The relabelling must move SK indices and times together. -/
open Clock Clock.Bulk MeasureTheory
@[expose] public noncomputable section
namespace MWZ.Window

def swapMom (k : Mom) : Mom := k ∘ Equiv.swap 0 2
def swapSites : Equiv.Perm (Fin 4) := Equiv.swap 0 1

def Conserved (k : Mom) := k 0 + k 1 + k 2 + k 3 = 0

theorem opposite_cut {k : Mom} (hk : Conserved k) :
    mag (k 2 + k 1) = mag (k 0 + k 3) := by
  have H : k 2 + k 1 = -(k 0 + k 3) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = k 0 + k 1 + k 2 + k 3 := by abel
      _ = 0 := hk
  rw [H]
  simp only [mag,scalar,Pi.neg_apply,neg_mul_neg]

set_option maxHeartbeats 1000000 in
theorem crossed_pointwise (p : Model) (k : Mom) (hk : Conserved k) (q x y : Bool)
    (a : Signs 4) (t : Times 4) :
    rhsC p k q x y true a t = rhsC p k q x y false a t +
      rhsC p (swapMom k) q x y false (a ∘ swapSites) (t ∘ swapSites) := by
  have flip := Dyson.swap_line (BD.Schlafli.mode (mag (k 0 + k 3)) p.m) (t 0) (t 1) (a 0) (a 1)
  have m1 : (Equiv.swap (0:ℕ) 2) 1 = 1 := by decide
  have m3 : (Equiv.swap (0:ℕ) 2) 3 = 3 := by decide
  have s2 : swapSites 2 = 2 := by decide
  have s3 : swapSites 3 = 3 := by decide
  have s0 : swapSites 0 = 1 := by decide
  have s1 : swapSites 1 = 0 := by decide
  simp only [rhsC,prop,Dline,swapMom,Function.comp_apply,s0,s1,s2,s3,m1,m3,
    Equiv.swap_apply_left,Equiv.swap_apply_right,opposite_cut hk,flip,
    ite_true,Bool.false_eq_true,ite_false]
  ring

theorem swap_sk (w : Cutoffs) (F : Signs 4 → Times 4 → ℂ) :
    sk (window w) (fun a t => F (a ∘ swapSites) (t ∘ swapSites)) = sk (window w) F := by
  apply Fintype.sum_equiv (swapSites.symm.arrowCongr (Equiv.refl Bool))
  intro a
  exact reorder (window w) swapSites (F (a ∘ swapSites))

theorem crossed_split {p : Model} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
    (w : Cutoffs) (k : Mom) (hk : Conserved k) (q x y : Bool)
    (h1 : 0 < mag (k 0+k 1)) (h2 : 0 < mag (k 1)) (h3 : 0 < mag (k 3))
    (h4 : 0 < mag (k 0+k 3)) :
    sk (window w) (rhsC p k q x y true) = sk (window w) (rhsC p k q x y false) +
      sk (window w) (rhsC p (swapMom k) q x y false) := by
  have reg := (diagramC h w k q x y false ⟨h1,h2,h3,by simp⟩).terms
  have all := (diagramC h w k q x y true ⟨h1,h2,h3,fun _ => h4⟩).terms
  rw [← swap_sk w (rhsC p (swapMom k) q x y false)]
  unfold sk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have eq : (fun t => rhsC p (swapMom k) q x y false (a ∘ swapSites) (t ∘ swapSites)) =
      fun t => rhsC p k q x y true a t - rhsC p k q x y false a t := by
    funext t
    rw [crossed_pointwise p k hk]
    ring
  rw [eq,integral_sub (all a) (reg a)]
  ring

end MWZ.Window
