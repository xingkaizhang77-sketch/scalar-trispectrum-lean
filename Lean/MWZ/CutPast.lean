module
public import MWZ.CutFull
import all Clock.OuterCut
/-! Distinct weights at the past edge for a fixed inner source window.
No interchange of the common and the iterated past limits. -/
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Window.Split
variable (c : Cutoffs) {r m : ℝ} (V : Vacuum r m) (F G : Wave) (A B : ℂ)

def earlyFlux (T : ℝ) :=
  let W := c.window 0 m
  let H := V.kernel
  let X := OuterCut.frozen c.a c.b (forward W H G) F c.a
  let Y := OuterCut.frozen c.a c.b (backward W H F) G c.a
  let U := Bulk.external r (-1) (by norm_num)
  let K := Bulk.external r 1 (by norm_num)
  A * flux (Δ m) (Bulk.power (Δ m)) U.f U.v X.f X.v (-T) -
    B * flux (Δ m) (Bulk.power (Δ m)) K.f K.v Y.f Y.v (-T)

theorem unequal_past {R : ℝ} (hR : 0 < R) :
    Tendsto (fun e => ∫ T in Ioi R, weightAt e T * earlyFlux c V F G A B T)
      (𝓝[>] 0) (𝓝 0) := by
  let D := V.kernel
  let p := OuterCut.inner c D.u F - OuterCut.inner c D.u G
  let q := OuterCut.inner c D.v F - OuterCut.inner c D.v G
  have j : earlyFlux c V F G A B = OuterCut.initial D (A*p) (B*q) := by
    funext T
    obtain ⟨a,b,d,f⟩ := OuterCut.past_data c D F G (-T)
    simp only [earlyFlux,OuterCut.initial,flux,D] at a b d f ⊢
    rw [a,b,d,f]
    unfold p q D
    ring
  rw [j]
  exact OuterCut.initial_zero V (A*p) (B*q) hR

theorem both_past (p : Model) {j : Vec} (hj : 0 < mag j) (q y : Bool)
    {v : ℝ} (hv : v^2 = p.m^2) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun e => ∫ T in Ioi R, weightAt e T *
      earlyFlux c (asVacuum (vacuumAt p hj) hv) (source p (mag j) q y true)
        (source p (mag j) q y false) A B T) (𝓝[>] 0) (𝓝 0) :=
  unequal_past c _ _ _ A B hR
end MWZ.Window.Split
