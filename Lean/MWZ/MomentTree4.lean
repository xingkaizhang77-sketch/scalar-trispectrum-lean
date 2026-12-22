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
theorem graph4 (X : Bool) (Y : Bool) (a : Signs 4) :
    Quote κ L n (fun w k s h dir δ => ∫ t, fourBody (ray w θ) (a 0) (a 1) (a 2) (a 3)
      s p.m (mag (k 1)) (mag (k 3))
      (LogPlane.center p (a 0) (rates k (dir.first δ) (dir.extra h δ)).1 (k 0)) (LogPlane.center p (a 1) (rates k (dir.first δ) (dir.extra h δ)).2 (k 2))
      (LogPlane.mix p (a 2) (rates k (dir.first δ) (dir.extra h δ)).1 q (k 1) X) (LogPlane.mix p (a 3) (rates k (dir.first δ) (dir.extra h δ)).2 (!q) (k 3) Y)
      t ∂base (Span.past w.b) 4) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,hA,P⟩ := Ray.uniform hm
  obtain ⟨C0,N0,U0⟩ := cap1 (κ:=κ) (L:=L) ht hA (a 0) p n
  obtain ⟨C1,N1,U1⟩ := cap1 (κ:=κ) (L:=L) ht hA (a 1) p n
  obtain ⟨C2,N2,U2⟩ := cap0 (κ:=κ) (L:=L) ht hA (a 2) p n q X
  obtain ⟨C3,N3,U3⟩ := cap0 (κ:=κ) (L:=L) ht hA (a 3) p n (!q) Y
  refine ⟨C0*C1*C2*C3,by positivity,?_⟩
  intro w k s h d dir B hs hs' hd
  have u := B.positive.trans_le B.low
  have j := u.trans_eq B.left.symm
  have z := B.positive.trans_le B.high
  have v := z.trans_eq B.right.symm
  have f1 : 3*(s+mag (k 1))<4*mag (k 0) := by linarith [B.low,B.left]
  have g1 : 3*(s+mag (k 3))<4*mag (k 2) := by linarith [B.high,B.right]
  obtain ⟨bl,br⟩ := B.selected dir
  apply bound w (m:=4) (by decide) (by positivity) hd
  · intro x hx
    exact (Pure.four ht hA w (a 0) (a 1) (a 2) (a 3) hm hs j v P
      (Pure.mid ht hA p (a 0) (bl.pos _ hx) u f1)
      (Pure.mid ht hA p (a 1) (br.pos _ hx) z g1)
      (Pure.last ht hA p (a 2) q (bl.pos _ hx) j X)
      (Pure.last ht hA p (a 3) (!q) (br.pos _ hx) v Y)).1
  intro t hx
  have t0 : t 0≤w.b := hx 0 (mem_univ _)
  have t1 : t 1≤w.b := hx 1 (mem_univ _)
  have t2 : t 2≤w.b := hx 2 (mem_univ _)
  have t3 : t 3≤w.b := hx 3 (mem_univ _)
  let v0 := Scene.place (L:=L) t0 B.positive (k 0) (k 0) B.low rfl B.leftCap
  have Y0 := Moment.mid ht n (a 0) p v0 bl
  let v1 := Scene.place (L:=L) t1 B.positive (k 2) (k 2) B.high rfl B.rightCap
  have Y1 := Moment.mid ht n (a 1) p v1 br
  let v2 := Scene.place (L:=L) t2 B.positive (k 1) (k 1) (by rw [B.left];exact B.low) rfl (by rw [B.left];exact B.leftCap)
  have Y2 := Moment.last ht n (a 2) p q v2 (show FitsRate κ (mag (k 1)) (fun x => (rates k (dir.first x) (dir.extra h x)).1) by rw [B.left];exact bl) X
  let v3 := Scene.place (L:=L) t3 B.positive (k 3) (k 3) (by rw [B.right];exact B.high) rfl (by rw [B.right];exact B.rightCap)
  have Y3 := Moment.last ht n (a 3) p (!q) v3 (show FitsRate κ (mag (k 3)) (fun x => (rates k (dir.first x) (dir.extra h x)).2) by rw [B.right];exact br) Y
  have T := Seed.const (n:=n) (bondCap ht (a 0) (a 1) t0 t1 hm hA hs (P hs) hs').xle
  have F := Seed.const (n:=n) (bondCap ht (a 0) (a 2) t0 t2 hm hA j (P j) le_rfl).xle
  have G := Seed.const (n:=n) (bondCap ht (a 1) (a 3) t1 t3 hm hA v (P v) le_rfl).xle
  have E1 : 0≤bump v1 ^ n * ‖node (ray v1.w θ) (a 1) (LogPlane.center p (a 1) 0 v1.i) v1.t‖ * (soft θ A v1 * hard θ A v1) := by
    have := bump_pos v1
    unfold soft hard Pure.budget height Ray.radiusPower; positivity
  have E2 : 0≤bump v2 ^ n * ‖node (ray v2.w θ) (a 2) (LogPlane.mix p (a 2) 0 q v2.i X) v2.t‖ * hard θ A v2 := by
    have := bump_pos v2
    unfold hard Pure.budget height Ray.radiusPower; positivity
  have E3 : 0≤bump v3 ^ n * ‖node (ray v3.w θ) (a 3) (LogPlane.mix p (a 3) 0 (!q) v3.i Y) v3.t‖ * hard θ A v3 := by
    have := bump_pos v3
    unfold hard Pure.budget height Ray.radiusPower; positivity
  have J := (mul_le_mul (mul_le_mul (mul_le_mul (U0 v0) (U1 v1) E1 (by positivity)) (U2 v2) E2 (by positivity)) (U3 v3) E3 (by positivity))
  apply (((Y0.mul (Y2.mul F)).mul (Y1.mul (Y3.mul G))).mul T).weaken
  refine le_trans (le_of_eq ?_) J
  simp only [unit,soft,hard,v0,v1,v2,v3,Scene.place,B.left,B.right]
  ring

end MWZ.Moment

