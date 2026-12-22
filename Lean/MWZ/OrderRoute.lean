module
public import MWZ.OrderFold
/-! Specialize the time-ordered reduction to all physical routings. -/
open Complex Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split MWZ.Window.Late
variable {s d D : ℝ} {k : Mom} (w : Cutoffs) (p : Model)
def route (k : Mom) (q : Bool) (i : Pick) :=
  let b := decide (mag (k 2)+mag (k 3) < mag (k 0)+mag (k 1))
  match i with
  | .a x y => run w p.m (Split.direct p (k 0) (k 1) q x)
      (Split.direct p (k 2) (k 3) (!q) y) 0 0 b
  | .b x y => run w p.m (Split.direct p (k 0) (k 1) q x)
      (mixed p (k 2) (k 3) (!q) y) 0 0 b
  | .c x y false => run w p.m (mixed p (k 0) (k 1) q x)
      (mixed p (k 2) (k 3) (!q) y) 0 0 b
  | _ => 0

set_option maxHeartbeats 1200000 in
lemma placed (q : Bool) (hd : 0 < d) (hk : Late.HardBand d D k)
    (i : Pick) (hi : Late.allowed i = true) :
    value w p 1 k q true i = route w p k q i := by
  have h (n : ℕ) (hn : n < 4) := hd.trans_le (hk n hn).1
  let flip := decide (mag (k 2)+mag (k 3) < mag (k 0)+mag (k 1))
  cases i with
  | a x y =>
    apply both w p.m (finSumFinEquiv (m := 1) (n := 1)) (H := weightA p k q x y)
      (Split.direct p (k 0) (k 1) q x) (Split.direct p (k 2) (k 3) (!q) y) 0 0 flip (regA p k q x y)
    intro i t
    simp only [weightA,Split.direct,Function.comp_apply,
      show fst (finSumFinEquiv (m := 1) (n := 1)) 0 = 0 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 1)) 0 = 1 by rfl]
    ring
  | b x y =>
    apply both w p.m (finSumFinEquiv (m := 1) (n := 2)) (H := weightB p k q x y)
      (Split.direct p (k 0) (k 1) q x) (mixed p (k 2) (k 3) (!q) y) 0 0 flip (regB p k q x y (h 3 (by decide)))
    intro i t
    simp only [weightB,Split.direct,Split.mixed,prop,Dline,Function.comp_apply,
      show fst (finSumFinEquiv (m := 1) (n := 2)) 0 = 0 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 2)) 0 = 1 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 2)) 1 = 2 by rfl]
    ring
  | c x y j =>
    cases j
    · apply both w p.m crossPerm (H := weightC p k q x y)
        (mixed p (k 0) (k 1) q x) (mixed p (k 2) (k 3) (!q) y) 0 0 flip (regC p k q x y (h 1 (by decide)) (h 3 (by decide)))
      intro i t
      simp only [weightC,Split.mixed,prop,Dline,Function.comp_apply,
        show fst crossPerm 0 = 0 by rfl, show snd crossPerm 0 = 1 by rfl,
        show fst crossPerm 1 = 2 by rfl, show snd crossPerm 1 = 3 by rfl]
      ring
    · contradiction
  | _ => contradiction

theorem all_routes (hd : 0 < d) (hk : HardBand d D k)
    (hm : k 0+k 1+(k 2+k 3)=0) :
    timeOrder w p k = (collapsed.map fun i => route w p (i.reroute k) i.q i.d).sum := by
  unfold timeOrder
  congr 1
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨a,b⟩ := MWZ.Window.Late.routes i hi
  exact placed w p _ hd (permute (i := i) a hk hm rfl).1 _ b
end MWZ.Order
