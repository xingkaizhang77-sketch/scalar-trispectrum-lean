module
public import MWZ.BoxSoft
/-! Estimates for the actual hard multipliers in the Wick entries. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Boxes
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
variable {w : Cutoffs} {p : Model} {K : Mom} {n : ℕ}

lemma insertion (p : Model) (j : Source) (b : Bool) (i : Fin n) :
    ContinuousOn (fun t => ins p j b (t i)) (box w n) :=
  continuousOn_const.mul (compose (continuous_factor p j) i)
lemma light (j : Vec) (s b : Bool) (i : Fin n) :
    ContinuousOn (fun t => Window.external j s b (t i)) (box w n) :=
  compose (leg_cont j s b).continuousOn i
lemma massive (p : Model) {j : Vec} (hj : 0<mag j) (a : Signs n) (i l : Fin n) :
    ContinuousOn (fun t => prop p j a t i l) (box w n) := by
  have z := BD.Schlafli.free hj (Action.mu_pos p.principal).ne'
  have hv : Bulk.Reg (BD.Schlafli.mode (mag j) p.m) :=
    fun t ht => (z.d t ht).continuousAt.continuousWithinAt
  exact ((Dyson.conformal w).line_continuous hv (a i) (a l)).comp
    (f := fun t : Times n => (t i,t l))
    ((continuous_apply i).prodMk (continuous_apply l)).continuousOn
    (fun _ ht => ⟨ht i (mem_univ _),ht l (mem_univ _)⟩)

lemma dHard (a : Signs 1) : ContinuousOn (HD p K true a) (box w 1) :=
  ((((continuousOn_const (c := (6:ℂ))).mul (insertion p (.contact true) (a 0) 0)).mul
    (light (K 0) false (a 0) 0)).mul (light (K 1) false (a 0) 0)).mul (light (K 2) false (a 0) 0)
lemma bHard (hk : 0<mag (K 0+K 1)) (z : Option Bool) (a : Signs 2) :
    ContinuousOn (HB p K true z a) (box w 2) := by
  have g : ContinuousOn (fun t : Times 2 =>
      Window.Split.direct p (K 0) (K 1) true z ![a 0] ![t 0]) (box w 2) :=
    (((continuousOn_const (c := (2:ℂ))).mul
      (insertion p (.charged true z (K 0) (K 1)) (a 0) 0)).mul
        (light (K 0) (timeFlag z) (a 0) 0)).mul (light (K 1) (timeFlag z) (a 0) 0)
  exact ((g.mul (insertion p .current (a 1) 1)).mul
    (light (K 2) true (a 1) 1)).mul (massive p hk a 0 1)
lemma eHard (hk : 0<mag (K 2)) (s d : Bool) (a : Signs 2) :
    ContinuousOn (HE p K true s d a) (box w 2) :=
  ((((((continuousOn_const (c := (2:ℂ))).mul (insertion p (.neutral s (K 0) (K 1)) (a 0) 0)).mul
    (insertion p (.mixing true d) (a 1) 1)).mul (light (K 0) (!s) (a 0) 0)).mul
    (light (K 1) (!s) (a 0) 0)).mul (light (K 2) d (a 1) 1)).mul (massive p hk a 0 1)
lemma cHard (d : Bool) (a : Signs 3) : ContinuousOn (HC p K true d a) (box w 3) :=
  (((((insertion p .current (a 0) 0).mul (insertion p .current (a 1) 1)).mul
    (insertion p (.mixing true d) (a 2) 2)).mul (light (K 0) true (a 0) 0)).mul
    (light (K 1) d (a 2) 2)).mul (light (K 2) true (a 1) 1)
lemma left (hk : 0<mag (K 0+K 1)) (hj : 0<mag (K 1)) (d : Bool) (a : Signs 3) :
    ContinuousOn (leftC p K true d a) (box w 3) :=
  ((cHard d a).mul (massive p hk a 0 1)).mul (massive p hj a 0 2)
end MWZ.Boxes
