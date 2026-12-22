module
public import MWZ.SampleRoute
/-! Use the established single-side moments at their actual damping rates. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

open MWZ.Moving MWZ.FiniteCollapsed
variable {n u v : ℕ}
def pair (F : Weight u) (G : Weight v) (i : Fin u) (j : Fin v) (f : Bool)
    (s m : ℝ) (same label : Bool) :=
  let X := Switch.integral w (first e δ f) F i
  let Y := Switch.integral w (last e δ f) G j
  if same then joinedAt s m label X Y
  else tensor (column 1 m label X) (column 1 m (!label) Y) f

lemma four {F : Weight u} {G : Weight v} (i : Fin u) (j : Fin v) (f : Bool)
    (hs : 0<s) (a : Order.acceptable w F) (b : Order.acceptable w G) :
    combine w e δ F G i j f s p.m false =
      (∑ z : Bool, pair w e δ F G i j f s p.m true z) +
      (∑ z : Bool, pair w e δ F G i j f 1 p.m false z) := by
  simp only [combine,Bool.false_eq_true,ite_false,product_eq,Switch.powers w p (first e δ f) i hs a,
    Switch.powers w p (last e δ f) j hs b,Local.labels,Local.products,pair,ite_true]

def entry (s : ℝ) (k : Mom) (q : Bool) (t u : Bool) : Pick → ℂ
  | .a x y => pair w e δ (Split.direct p (k 0) (k 1) q x)
      (Split.direct p (k 2) (k 3) (!q) y) 0 0 (flipAt k) s p.m t u
  | .b x y => pair w e δ (Split.direct p (k 0) (k 1) q x)
      (mixed p (k 2) (k 3) (!q) y) 0 0 (flipAt k) s p.m t u
  | .c x y false => pair w e δ (mixed p (k 0) (k 1) q x)
      (mixed p (k 2) (k 3) (!q) y) 0 0 (flipAt k) s p.m t u
  | _ => 0

lemma graph_four (q : Bool) (hs : 0<s) (hd : 0<d) (hk : HardBand d D k)
    (i : Pick) (hi : allowed i = true) :
    route w p e δ s k q false i =
      (∑ z : Bool, entry w p e δ s k q true z i) + (∑ z : Bool, entry w p e δ 1 k q false z i) := by
  have h (n : ℕ) (hn : n<4) := hd.trans_le (hk n hn).1
  cases i with
  | a x y =>
    exact four w p e δ (0 : Fin 1) (0 : Fin 1) (flipAt k) hs (direct_reg w p (k 0) (k 1) q x)
      (direct_reg w p (k 2) (k 3) (!q) y)
  | b x y =>
    exact four w p e δ (0 : Fin 1) (0 : Fin 2) (flipAt k) hs (direct_reg w p (k 0) (k 1) q x)
      (mix_reg w p (k 2) (k 3) (h 3 (by decide)) (!q) y)
  | c x y r =>
    cases r
    · exact four w p e δ (0 : Fin 2) (0 : Fin 2) (flipAt k) hs (mix_reg w p (k 0) (k 1) (h 1 (by decide)) q x)
        (mix_reg w p (k 2) (k 3) (h 3 (by decide)) (!q) y)
    · contradiction
  | _ => contradiction
end MWZ.Sample
