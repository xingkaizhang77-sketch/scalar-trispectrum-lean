module
public import MWZ.CommonBCWickFourth
/-! The two routings are obtained by separating the single-path
contraction from the unrestricted Wick entry on the finite window. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.Triad (ray radial)
open MWZ.ExchangeBox (bridge pairBase)
open MWZ.BDOrderBC (lightD lightC OpenLegs)
variable {q y e : ℝ} {K : Mom} {g : Action.Grad} {pot f U : Wave}
  {A : ℂ} {F : Cutoffs → ℂ} {j s : Vec}

open MWZ.Attach (leftC rightC HC)
def stripPath (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (o a d : Bool) (x y : ℝ) (w : Cutoffs) :=
  let k := Attach.route K q
  Attach.rawHard w (fun z u t =>
    if o then strip p (ray q) a x (leftC p K true z ![d,a,u] ![y,x,t])
      (Attach.rawOne p B k z ![d,a,u] ![y,x,t] w)
    else strip p (ray q) a x (rightC p k true z ![a,d,u] ![x,y,t])
      (Attach.rawC p B k true z ![a,d,u] ![x,y,t] w -
       Attach.rawOne p B k z ![a,d,u] ![x,y,t] w)) true

def stripCurrent (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (o : Option Bool)
    (a : Bool) (x y : ℝ) (w : Cutoffs) :=
  match o with
  | none => stripB p B K q a x y w
  | some r => ∑ d : Bool, stripPath p B K q r a d x y w

variable (h : EOM p g pot f U) (hp : Physical p P)
  (l : OpenLegs K q) (hq : 0<q) (a : Bool) (hx : x≤b) (hy : y≤b) (hb : b<0)

include h hp l hq hx hb
lemma branch (o d : Bool) (y : ℝ) (w : Cutoffs) :
    stripPath p (f 0) K q o a d x y w =
      (if o then bridge p K d a y x (K 0 + K 1)
        else bridge p K a d x y (K 0 + ray q)) * lineAt w p (K 1) true d y *
        leaf p (ray q) a x w := by
  have m : 0<mag (ray q) := by rwa [radial hq]
  let k := Attach.route K q
  have left (z : Bool) (A : Signs 3) (t : Times 3) :
      Attach.rawOne p (f 0) k z A t w =
        leftC p K true z A t * lineAt w p (ray q) false (A 1) (t 1) :=
    Attach.single h (K:=k) (l.d none) l.m m z A t w
  have right (z : Bool) (A : Signs 3) (t : Times 3) :
      Attach.rawC p (f 0) k true z A t w - Attach.rawOne p (f 0) k z A t w =
        rightC p k true z A t * lineAt w p (ray q) false (A 0) (t 0) := by
    have r : Attach.rawC p (f 0) k true z A t w =
        leftC p K true z A t * lineAt w p (ray q) false (A 1) (t 1) +
        rightC p k true z A t * lineAt w p (ray q) false (A 0) (t 0) :=
      Attach.reduceC h (k:=k) m true z (l.d none) l.m (l.d (some false)) A t w
    rw [r,left,add_sub_cancel_left]
  dsimp only [k] at left right
  rw [mul_right_comm]
  unfold stripPath
  refine pair_contract p d y (K 1) w _ ?_
  intro z u t
  cases o
  · simp only [Bool.false_eq_true,ite_false,right,Matrix.cons_val_zero,strip_eq hp m a (hx.trans_lt hb)]
    have r : prop p (k 1) ![a,d,u] ![x,y,t] 1 2 = Attach.link p (K 1) d u y t := rfl
    have n : prop p (k 0+k 3) ![a,d,u] ![x,y,t] 0 1 =
        Attach.link p (K 0+ray q) a d x y := rfl
    rw [rightC,r,n]
    simp [HC,Attach.route,bridge]
    ring
  simp only [ite_true,left,Matrix.cons_val_one]
  erw [strip_eq hp m a (hx.trans_lt hb)]
  have r : prop p (K 1) ![d,a,u] ![y,x,t] 0 2 = Attach.link p (K 1) d u y t := rfl
  have n : prop p (K 0+K 1) ![d,a,u] ![y,x,t] 0 1 =
      Attach.link p (K 0+K 1) d a y x := rfl
  simp [leftC,HC,r,n,bridge]
  ring

include hy in
theorem endCurrent (o : Option Bool) :
    WickEnd b (stripCurrent p (f 0) K q o a x y) (rawAt p K q o a b x y) := by
  cases o
  · exact endB h hp l hq a hx hb y
  rename_i o
  let V (d : Bool) := if o then bridge p K d a y x (K 0 + K 1)
    else bridge p K a d x y (K 0 + ray q)
  have r d := ((back_end hp l.m d hy hb).scale (V d)).mul
    (leaf_end hp (show 0<mag (ray q) by rwa [radial hq]) a hx hb)
  rw [rawAt,Fintype.sum_bool]
  apply ((r true).add (r false)).congr
  intro w
  simp only [stripCurrent,Fintype.sum_bool,branch h hp l hq a hx hb,V]

end MWZ.CommonBC
