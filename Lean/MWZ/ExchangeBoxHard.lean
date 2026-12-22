module
public import MWZ.ExchangeBoxFactors

/-! Hard factors with the same external momenta and time arguments as
the four hard kernels of Appendix B. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
variable {p : Model} {K : Mom} {r t u : ℝ} (k : Shape K r t u)

include k

lemma hard0 : 0 < mag (K 0) := k.T.symm ▸ k.pt
lemma hard1 : 0 < mag (K 1) := k.U.symm ▸ k.pu
lemma hard2 : 0 < mag (K 2) := k.R.symm ▸ k.pr
lemma pair : 0 < mag (K 0 + K 1) := k.S.symm ▸ k.pr

lemma dHard (a : Signs 1) : Uniform (HD p K true a) :=
  ((((Uniform.const 6).mul (inserted p (.contact true) (a 0) 0)).mul
    (ext_leg (hard0 k) 0 false (a 0))).mul (ext_leg (hard1 k) 0 false (a 0))).mul
    (ext_leg (hard2 k) 0 false (a 0))

lemma bHard (z : Option Bool) (a : Signs 2) : Uniform (HB p K true z a) := by
  have g : Uniform (fun y : Times 2 =>
      Window.Split.direct p (K 0) (K 1) true z ![a 0] ![y 0]) :=
    (((Uniform.const 2).mul
      (inserted p (.charged true z (K 0) (K 1)) (a 0) 0)).mul
        (ext_leg (hard0 k) 0 (timeFlag z) (a 0))).mul (ext_leg (hard1 k) 0 (timeFlag z) (a 0))
  exact ((g.mul (inserted p .current (a 1) 1)).mul
    (ext_leg (hard2 k) 1 true (a 1))).mul (static p (pair k) a 0 1)

lemma eHard (s d : Bool) (a : Signs 2) : Uniform (HE p K true s d a) :=
  ((((((Uniform.const 2).mul (inserted p (.neutral s (K 0) (K 1)) (a 0) 0)).mul
    (inserted p (.mixing true d) (a 1) 1)).mul (ext_leg (hard0 k) 0 (!s) (a 0))).mul
    (ext_leg (hard1 k) 0 (!s) (a 0))).mul (ext_leg (hard2 k) 1 d (a 1))).mul
    (static p (hard2 k) a 0 1)

lemma cHard (d : Bool) (a : Signs 3) : Uniform (HC p K true d a) :=
  (((((inserted p .current (a 0) 0).mul (inserted p .current (a 1) 1)).mul
    (inserted p (.mixing true d) (a 2) 2)).mul (ext_leg (hard0 k) 0 true (a 0))).mul
    (ext_leg (hard1 k) 2 d (a 2))).mul (ext_leg (hard2 k) 1 true (a 1))

lemma left (d : Bool) (a : Signs 3) : Uniform (leftC p K true d a) :=
  ((cHard k d a).mul (static p (pair k) a 0 1)).mul (static p (hard1 k) a 0 2)

lemma right (d : Bool) (a : Signs 3) :
    Major (fun y q => rightC p (Attach.route K q) true d a y) :=
  ((fixed (fun _ => Boxes.cHard d a) (cHard k d a)).mul (moving p (hard0 k) a 0 1)).mul
    (fixed (fun _ => Boxes.massive p (hard1 k) a 1 2) (static p (hard1 k) a 1 2))

end MWZ.ExchangeBox
