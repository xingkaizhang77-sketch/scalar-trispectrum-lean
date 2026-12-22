module
public import MWZ.RayTree2
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Uniform switch control for the 3-vertex graph. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable (w : Cutoffs) {θ σ : ℝ} (h : Allowed θ θ) (p : Model) (q : Bool)
    {K : Mom} (B : Balanced K σ)
include h B

theorem lips3 (X : Option Bool) (Y : Bool) (a : Signs 3) :
    Lips K σ (fun k s e δ => ∫ t, threeBody (ray w θ) (a 0) (a 1) (a 2) s p.m (mag (k 3))
      (LogPlane.pair p (a 0) (rates k e δ).1 q (k 0) (k 1) X)
      (LogPlane.center p (a 1) (rates k e δ).2 (k 2))
      (LogPlane.mix p (a 2) (rates k e δ).2 (!q) (k 3) Y) t ∂base (Span.past w.b) 3) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,hA,P⟩ := Ray.uniform hm
  obtain ⟨C0,N0,U0⟩ := (cap_pair w h hA p (a 0) q (B.pos 0 (by decide)) X B.low)
  obtain ⟨C1,N1,U1⟩ := (cap_mid w h hA p (a 1) (B.pos 2 (by decide)) B.high)
  obtain ⟨C2,N2,U2⟩ := (cap_last w h hA p (a 2) (!q) (B.pos 2 (by decide)) Y)
  have M := mass_nn w 3
  refine ⟨mass w 3 * 6 * (C0*C1*C2),by positivity,?_⟩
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
  have g1 : 3*(s+mag (k 3))<4*mag (k 2) := by linarith [B.high]
  obtain ⟨l,r⟩ := rates_nn k he hd
  obtain ⟨l',r'⟩ := rates_nn k hf hg
  obtain ⟨dl,dr⟩ := gap_rates k e δ f γ
  have H (x y : ℝ) (l : 0≤(rates k x y).1) (r : 0≤(rates k x y).2) :=
    (three h hA w (a 0) (a 1) (a 2) hm hs v P
      (left h hA p (a 0) q l u j X f0)
      (mid h hA p (a 1) r z g1)
      (last h hA p (a 2) (!q) r v Y)).1
  rw [show mass w 3 * 6 * (C0*C1*C2) * gap e δ f γ =
       mass w 3 * ((6 * gap e δ f γ) * (C0*C1*C2)) by ring]
  apply compare (H e δ l r) (H f γ l' r')
  intro t ht
  have t0 : t 0≤w.b := ht 0 (mem_univ _)
  have t1 : t 1≤w.b := ht 1 (mem_univ _)
  have t2 : t 2≤w.b := ht 2 (mem_univ _)
  have Y0 := pairNear h p (a 0) q t0 l l' dl u0 u1 X
  have Y1 := midNear h p (a 1) t1 r r' dr u2
  have Y2 := endNear h p (a 2) (!q) t2 r r' dr u3 Y
  have T := bondCap h (a 0) (a 1) t0 t1 hm hA hs (P hs) hs'
  have R := bondCap h (a 1) (a 2) t1 t2 hm hA v (P v) u3.le
  have d := (Y0.mul (Y1.mul (Y2.mul R))).mul T
  have T0 := U0 _ t0
  have T1 := U1 _ t1
  have T2 := U2 _ t2
  have bnd := (mul_le_mul (mul_le_mul T0 T1 (by unfold cap budget height Ray.radiusPower; positivity) (by positivity)) T2 (by unfold cap budget height Ray.radiusPower; positivity) (by positivity))
  have nd := gap_nn e δ f γ
  convert d.raise (le_trans (le_of_eq (by ring)) bnd) (by positivity) using 1 <;> first | rfl | ring
end MWZ.Pure
