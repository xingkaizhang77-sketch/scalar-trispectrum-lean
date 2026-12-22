module
public import MWZ.CutComparison
/-! At c=1 the mixing current disappears including in the unintegrated
weights. This removes three distinct terms from the exact decomposition. -/
open Complex Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Split
variable (w : Cutoffs) (p : Model) (hc : p.c = 1) (s : ℝ) (k : Mom)
include hc

lemma no_current (i j : Vec) (q y : Bool) :
    H w p s i j q y = 0 := by
  funext b a
  simp [H,pack,half,mixed,ins,factor,hc]

theorem no_tie : tie w p s k = 0 := by
  simp [tie,H4,no_current w p hc,tensor]

theorem no_surface : Link.surfaces w p s k = 0 := by
  have e (i j : Vec) (q : Bool) : boundaryEnd w p s i j q = 0 := by
    funext b a
    simp [boundaryEnd,weighted,edgePart,multiplier,hc]
  simp [Link.surfaces,Link.inserts,e,tensor]

theorem no_gradient : Link.gradients w p s k = 0 := by
  have e (i j : Vec) (q : Bool) : spatialEnd w p s i j q = 0 := by
    funext b a
    simp [spatialEnd,weighted,correction,endpoint,gradCoef,charge,hc]
  simp [Link.gradients,Link.inserts,e,tensor]

theorem direct_remainder (X : MWZ.Late.Legs) (e r h : ℝ) (j : ℕ) :
    let K := Link.mom X.p X.q X.r X.s
    Link.remainder p X s e r j h w =
      Link.complementary w p K + (timeOrder w p K - Ray.tail p e r (mag X.q) (mag X.s) j h) +
      Link.changeWindow w p s e r K := by
  simp [Link.remainder,no_tie w p hc,no_gradient w p hc,no_surface w p hc]
end MWZ.Window.Split
