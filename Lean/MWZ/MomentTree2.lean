module
public import MWZ.MomentScene
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

variable {κ L θ : ℝ} (ht : Allowed θ θ) (p : Model) (n : ℕ) (q : Bool)
include ht
theorem graph2 (X : Option Bool) (Y : Option Bool) (a : Signs 2) :
    Quote κ L n (fun w k s h dir δ => ∫ t : Times 2, twoBody (ray w θ) (a 0) (a 1) s p.m
      (LogPlane.pair p (a 0) (rates k (dir.first δ) (dir.extra h δ)).1 q (k 0) (k 1) X)
      (LogPlane.pair p (a 1) (rates k (dir.first δ) (dir.extra h δ)).2 (!q) (k 2) (k 3) Y) (t 0) (t 1) ∂base (Span.past w.b) 2) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,hA,P⟩ := Ray.uniform hm
  obtain ⟨C0,N0,U0⟩ := cap2 (κ:=κ) (L:=L) ht hA (a 0) p n q X
  obtain ⟨C1,N1,U1⟩ := cap2 (κ:=κ) (L:=L) ht hA (a 1) p n (!q) Y
  refine ⟨C0*C1,by positivity,?_⟩
  intro w k s h d dir B hs hs' hd
  have u := B.positive.trans_le B.low
  have j := u.trans_eq B.left.symm
  have z := B.positive.trans_le B.high
  have v := z.trans_eq B.right.symm
  have f0 : 3*s<4*(mag (k 0)+mag (k 1)) := by linarith [B.low,B.left]
  have g0 : 3*s<4*(mag (k 2)+mag (k 3)) := by linarith [B.high,B.right]
  obtain ⟨bl,br⟩ := B.selected dir
  apply bound w (m:=2) (by decide) (by positivity) hd
  · intro x hx
    exact (two ht hA w (a 0) (a 1) hm hs P
      (left ht hA p (a 0) q (bl.pos _ hx) u j X f0)
      (left ht hA p (a 1) (!q) (br.pos _ hx) z v Y g0)).1
  intro t hx
  have t0 : t 0≤w.b := hx 0 (mem_univ _)
  have t1 : t 1≤w.b := hx 1 (mem_univ _)
  let v0 := Scene.place t0 B.positive (k 0) (k 1) B.low B.left B.leftCap
  have Y0 := Moment.pair ht n (a 0) p q v0 bl X
  let v1 := Scene.place t1 B.positive (k 2) (k 3) B.high B.right B.rightCap
  have Y1 := Moment.pair ht n (a 1) p (!q) v1 br Y
  have T := Seed.const (n:=n) (bondCap ht (a 0) (a 1) t0 t1 hm hA hs (P hs) hs').xle
  have E1 : 0≤bump v1 ^ n * ‖node (ray v1.w θ) (a 1) (LogPlane.pair p (a 1) 0 (!q) v1.i v1.j Y) v1.t‖ * soft θ A v1 := by
    have := bump_pos v1
    unfold soft Pure.budget height Ray.radiusPower; positivity
  have J := (mul_le_mul (U0 v0) (U1 v1) E1 (by positivity))
  apply (Y0.mul (Y1.mul T)).weaken
  refine le_trans (le_of_eq ?_) J
  simp only [unit,soft,v0,v1,Scene.place]
  ring

end MWZ.Moment

