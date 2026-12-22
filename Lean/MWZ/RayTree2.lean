module
public import MWZ.RayBounds
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Uniform switch control for the 2-vertex graph. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable (w : Cutoffs) {θ σ : ℝ} (h : Allowed θ θ) (p : Model) (q : Bool)
    {K : Mom} (B : Balanced K σ)
include h B

theorem lips2 (X : Option Bool) (Y : Option Bool) (a : Signs 2) :
    Lips K σ (fun k s e δ => ∫ t : Times 2, twoBody (ray w θ) (a 0) (a 1) s p.m
      (LogPlane.pair p (a 0) (rates k e δ).1 q (k 0) (k 1) X)
      (LogPlane.pair p (a 1) (rates k e δ).2 (!q) (k 2) (k 3) Y) (t 0) (t 1) ∂base (Span.past w.b) 2) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,hA,P⟩ := Ray.uniform hm
  obtain ⟨C0,N0,U0⟩ := (cap_pair w h hA p (a 0) q (B.pos 0 (by decide)) X B.low)
  obtain ⟨C1,N1,U1⟩ := (cap_pair w h hA p (a 1) (!q) (B.pos 2 (by decide)) Y B.high)
  have M := mass_nn w 2
  refine ⟨mass w 2 * 4 * (C0*C1),by positivity,?_⟩
  intro k s e δ f γ m hs hs' he hd hf hg
  have u0 := m 0 (by decide)
  have u1 := (m 1 (by decide)).trans B.left
  have u2 := m 2 (by decide)
  have u3 := (m 3 (by decide)).trans B.right
  have u := (B.pos 0 (by decide)).trans_eq u0.symm
  have j := (B.pos 0 (by decide)).trans_eq u1.symm
  have z := (B.pos 2 (by decide)).trans_eq u2.symm
  have v := (B.pos 2 (by decide)).trans_eq u3.symm
  have f0 : 3*s<4*(mag (k 0)+mag (k 1)) := by linarith [B.low]
  have g0 : 3*s<4*(mag (k 2)+mag (k 3)) := by linarith [B.high]
  obtain ⟨l,r⟩ := rates_nn k he hd
  obtain ⟨l',r'⟩ := rates_nn k hf hg
  obtain ⟨dl,dr⟩ := gap_rates k e δ f γ
  have H (x y : ℝ) (l : 0≤(rates k x y).1) (r : 0≤(rates k x y).2) :=
    (two h hA w (a 0) (a 1) hm hs P
      (left h hA p (a 0) q l u j X f0)
      (left h hA p (a 1) (!q) r z v Y g0)).1
  rw [show mass w 2 * 4 * (C0*C1) * gap e δ f γ =
       mass w 2 * ((4 * gap e δ f γ) * (C0*C1)) by ring]
  apply compare (H e δ l r) (H f γ l' r')
  intro t ht
  have t0 : t 0≤w.b := ht 0 (mem_univ _)
  have t1 : t 1≤w.b := ht 1 (mem_univ _)
  have Y0 := pairNear h p (a 0) q t0 l l' dl u0 u1 X
  have Y1 := pairNear h p (a 1) (!q) t1 r r' dr u2 u3 Y
  have T := bondCap h (a 0) (a 1) t0 t1 hm hA hs (P hs) hs'
  have d := Y0.mul (Y1.mul T)
  have T0 := U0 _ t0
  have T1 := U1 _ t1
  have bnd := (mul_le_mul T0 T1 (by unfold cap budget height Ray.radiusPower; positivity) (by positivity))
  have nd := gap_nn e δ f γ
  convert d.raise (le_trans (le_of_eq (by ring)) bnd) (by positivity) using 1 <;> first | rfl | ring
end MWZ.Pure
