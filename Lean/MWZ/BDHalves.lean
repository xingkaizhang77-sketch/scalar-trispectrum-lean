module
public import MWZ.BDProduct
/-! Specialize Fubini to the physical assignments. For (c), times 0
and 2 belong together, as do 1 and 3. No hard line is approximated. -/
open Complex Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Split
variable {s d D : ℝ} {k : Mom} (w : Cutoffs) (p : Model)

def direct (i j : Vec) (q : Bool) (x : Option Bool) : Weight 1 := fun a t =>
  2 * ins p (.charged q x i j) (a 0) (t 0) *
    external i (timeFlag x) (a 0) (t 0) * external j (timeFlag x) (a 0) (t 0)

def mixed (i j : Vec) (q y : Bool) : Weight 2 := fun a t =>
  ins p .current (a 0) (t 0) * ins p (.mixing q y) (a 1) (t 1) *
    external i true (a 0) (t 0) * external j y (a 1) (t 1) * prop p j a t 0 1

def crossPerm : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv.trans (Equiv.swap 1 2)

def joined (s : ℝ) (k : Mom) (q : Bool) (i : Pick) :=
  let b := decide (mag (k 2)+mag (k 3) < mag (k 0)+mag (k 1))
  match i with
  | .a x y => product w (direct p (k 0) (k 1) q x)
      (direct p (k 2) (k 3) (!q) y) 0 0 s p.m b
  | .b x y => product w (direct p (k 0) (k 1) q x)
      (mixed p (k 2) (k 3) (!q) y) 0 0 s p.m b
  | .c x y false => product w (mixed p (k 0) (k 1) q x)
      (mixed p (k 2) (k 3) (!q) y) 0 0 s p.m b
  | _ => 0

set_option maxHeartbeats 1200000 in
lemma join_eq (q : Bool) (hs : 0 < s) (hd : 0 < d) (hk : Late.HardBand d D k)
    (i : Pick) (hi : Late.allowed i = true) :
    value w p s k q false i = joined w p s k q i := by
  have h (n : ℕ) (hn : n < 4) := hd.trans_le (hk n hn).1
  have a := add_pos (h 0 (by decide)) (h 1 (by decide))
  have b := add_pos (h 2 (by decide)) (h 3 (by decide))
  let flip := decide (mag (k 2)+mag (k 3) < mag (k 0)+mag (k 1))
  cases i with
  | a x y =>
    apply factorize w (finSumFinEquiv (m := 1) (n := 1)) (H := weightA p k q x y)
      (direct p (k 0) (k 1) q x) (direct p (k 2) (k 3) (!q) y) 0 0 flip p.m hs a b
    intro i t
    simp only [weightA,direct,Function.comp_apply,
      show fst (finSumFinEquiv (m := 1) (n := 1)) 0 = 0 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 1)) 0 = 1 by rfl]
    ring
  | b x y =>
    apply factorize w (finSumFinEquiv (m := 1) (n := 2)) (H := weightB p k q x y)
      (direct p (k 0) (k 1) q x) (mixed p (k 2) (k 3) (!q) y) 0 0 flip p.m hs a b
    intro i t
    simp only [weightB,direct,mixed,prop,Dline,Function.comp_apply,
      show fst (finSumFinEquiv (m := 1) (n := 2)) 0 = 0 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 2)) 0 = 1 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 2)) 1 = 2 by rfl]
    ring
  | c x y j =>
    cases j
    · apply factorize w crossPerm (H := weightC p k q x y)
        (mixed p (k 0) (k 1) q x) (mixed p (k 2) (k 3) (!q) y) 0 0 flip p.m hs a b
      intro i t
      simp only [weightC,mixed,prop,Dline,Function.comp_apply,
        show fst crossPerm 0 = 0 by rfl, show snd crossPerm 0 = 1 by rfl,
        show fst crossPerm 1 = 2 by rfl, show snd crossPerm 1 = 3 by rfl]
      ring
    · contradiction
  | _ => contradiction

def halves (s : ℝ) (k : Mom) :=
  (collapsed.map fun i => joined w p s (i.reroute k) i.q i.d).sum

theorem ninety_eight (hs : 0 < s) (hd : 0 < d) (hk : Late.HardBand d D k)
    (hm : k 0+k 1+(k 2+k 3)=0) (eq : mag (k 0+k 1)=s) :
    Late.leadingOrders collapsed w p s k = halves w p s k + timeOrder w p k := by
  rw [all_orders w p hs hd hk hm eq]
  unfold rectangular halves
  congr 2
  apply List.map_congr_left
  intro i hi
  have j := Late.routes i hi
  exact join_eq w p i.q hs hd (Late.permute (i := i) j.1 hk hm eq).1 i.d j.2
end MWZ.Window.Split
