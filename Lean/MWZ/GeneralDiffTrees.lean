module
public import MWZ.GeneralDiffCaps
/-! All signs and vertex kinds, with actual unequal external lengths. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.ExchangeDiff
open MWZ.Window.Late (Band HardBand)

def Bound (M : ℕ) (d D : ℝ) (F : Cutoffs → Mom → ℝ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ (w : Cutoffs), -1 ≤ w.b → ∀ {k : Mom} {s e t : ℝ},
    Config d D k → 0<s → s≤d/4 → 0≤e → 0≤t →
      ‖diff e (F w k s) M t‖ ≤ C*((2*e)^M/(-w.b)^12)

variable (M : ℕ) {θ d D : ℝ} (h : Allowed θ θ) (hd : 0<d) (p : Model) (q : Bool)
include h hd

set_option maxHeartbeats 1000000 in
theorem tree2 (X : Option Bool) (Y : Option Bool) (a : Signs 2) :
    Bound M d D (fun w k s e => ∫ t : Times 2, twoBody (ray w θ) (a 0) (a 1) s p.m
      (LogPlane.pair p (a 0) (rates k e 0).1 q (k 0) (k 1) X)
      (LogPlane.pair p (a 1) (rates k e 0).2 (!q) (k 2) (k 3) Y) (t 0) (t 1) ∂base (Span.past w.b) 2) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,hA,P⟩ := Ray.uniform hm
  obtain ⟨C0,N0,U0⟩ := pairCap M (D:=D) h hd hA p (a 0) q (by decide : 0<4) (by decide : 1<4) X
  obtain ⟨C1,N1,U1⟩ := pairCap M (D:=D) h hd hA p (a 1) (!q) (by decide : 2<4) (by decide : 3<4) Y
  refine ⟨C0*C1,by positivity,?_⟩
  intro w hw k s e t m hs hs' he ht
  have u := m.legal hd 0 (by decide)
  have j := m.legal hd 1 (by decide)
  have z := m.legal hd 2 (by decide)
  have v := m.legal hd 3 (by decide)
  have room := m.room hd hs'
  have f0 : 3*s<4*(mag (k 0)+mag (k 1)) := by linarith [room.first]
  have g0 : 3*s<4*(mag (k 2)+mag (k 3)) := by linarith [room.second]
  have H (x y : ℝ) (l : 0≤(rates k x y).1) (r : 0≤(rates k x y).2) :=
    (Pure.two h hA w (a 0) (a 1) hm hs P
      (Pure.left h hA p (a 0) q l u j X f0)
      (Pure.left h hA p (a 1) (!q) r z v Y g0)).1
  refine integrated hw (by decide) he ht (by positivity) ?_ ?_
  · intro x hx
    exact H x 0 (rates_nn k hx le_rfl).1 (rates_nn k hx le_rfl).2
  intro t ht
  have t0 : t 0≤w.b := ht 0 (mem_univ _)
  have t1 : t 1≤w.b := ht 1 (mem_univ _)
  have Y0 := GeneralDiff.pairProfile M h p (a 0) q t0 (k 0) (k 1) X
  have Y1 := GeneralDiff.pairProfile M h p (a 1) (!q) t1 (k 2) (k 3) Y
  have T := Profile.fixed M (bondCap h (a 0) (a 1) t0 t1 hm hA hs (P hs) hs').xle
  have d := Y0.mul (Y1.mul T)
  have T0 := U0 k m w hw _ t0
  have T1 := U1 k m w hw _ t1
  have bnd := (mul_le_mul T0 T1 (by unfold ExchangeDiff.cost budget height Ray.radiusPower; positivity) (by positivity))
  simp only [rates,Sample.first,Sample.last,add_zero,ite_self]
  apply d.mono
  exact le_trans (le_of_eq (by unfold ExchangeDiff.cost; ring)) bnd

set_option maxHeartbeats 1000000 in
theorem tree3 (X : Option Bool) (Y : Bool) (a : Signs 3) :
    Bound M d D (fun w k s e => ∫ t, threeBody (ray w θ) (a 0) (a 1) (a 2) s p.m (mag (k 3))
      (LogPlane.pair p (a 0) (rates k e 0).1 q (k 0) (k 1) X)
      (LogPlane.center p (a 1) (rates k e 0).2 (k 2))
      (LogPlane.mix p (a 2) (rates k e 0).2 (!q) (k 3) Y) t ∂base (Span.past w.b) 3) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,hA,P⟩ := Ray.uniform hm
  obtain ⟨C0,N0,U0⟩ := pairCap M (D:=D) h hd hA p (a 0) q (by decide : 0<4) (by decide : 1<4) X
  obtain ⟨C1,N1,U1⟩ := midCap M (D:=D) h hd hA p (a 1) (by decide : 2<4) (j:=3) (fun _ c => c.gaps.2)
  obtain ⟨C2,N2,U2⟩ := lastCap M (D:=D) h hd hA p (a 2) (!q) (by decide : 3<4) Y
  refine ⟨C0*C1*C2,by positivity,?_⟩
  intro w hw k s e t m hs hs' he ht
  have u := m.legal hd 0 (by decide)
  have j := m.legal hd 1 (by decide)
  have z := m.legal hd 2 (by decide)
  have v := m.legal hd 3 (by decide)
  have room := m.room hd hs'
  have f0 : 3*s<4*(mag (k 0)+mag (k 1)) := by linarith [room.first]
  have g1 : 3*(s+mag (k 3))<4*mag (k 2) := by linarith [room.second]
  have H (x y : ℝ) (l : 0≤(rates k x y).1) (r : 0≤(rates k x y).2) :=
    (Pure.three h hA w (a 0) (a 1) (a 2) hm hs v P
      (Pure.left h hA p (a 0) q l u j X f0)
      (Pure.mid h hA p (a 1) r z g1)
      (Pure.last h hA p (a 2) (!q) r v Y)).1
  refine integrated hw (by decide) he ht (by positivity) ?_ ?_
  · intro x hx
    exact H x 0 (rates_nn k hx le_rfl).1 (rates_nn k hx le_rfl).2
  intro t ht
  have t0 : t 0≤w.b := ht 0 (mem_univ _)
  have t1 : t 1≤w.b := ht 1 (mem_univ _)
  have t2 : t 2≤w.b := ht 2 (mem_univ _)
  have Y0 := GeneralDiff.pairProfile M h p (a 0) q t0 (k 0) (k 1) X
  have Y1 := midProfile M h (a 1) t1 p (rfl : mag (k 2) = mag (k 2))
  have Y2 := endProfile M h (a 2) t2 p (!q) (rfl : mag (k 3) = mag (k 3)) Y
  have T := Profile.fixed M (bondCap h (a 0) (a 1) t0 t1 hm hA hs (P hs) hs').xle
  have R := Profile.fixed M (bondCap h (a 1) (a 2) t1 t2 hm hA v (P v) le_rfl).xle
  have d := (Y0.mul (Y1.mul (Y2.mul R))).mul T
  have T0 := U0 k m w hw _ t0
  have T1 := U1 k m w hw _ t1
  have T2 := U2 k m w hw _ t2
  have bnd := (mul_le_mul (mul_le_mul T0 T1 (by unfold ExchangeDiff.cost budget height Ray.radiusPower; positivity) (by positivity)) T2 (by unfold ExchangeDiff.cost budget height Ray.radiusPower; positivity) (by positivity))
  simp only [rates,Sample.first,Sample.last,add_zero,ite_self]
  apply d.mono
  exact le_trans (le_of_eq (by unfold ExchangeDiff.cost; ring)) bnd

set_option maxHeartbeats 1000000 in
theorem tree4 (X : Bool) (Y : Bool) (a : Signs 4) :
    Bound M d D (fun w k s e => ∫ t, fourBody (ray w θ) (a 0) (a 1) (a 2) (a 3)
      s p.m (mag (k 1)) (mag (k 3))
      (LogPlane.center p (a 0) (rates k e 0).1 (k 0)) (LogPlane.center p (a 1) (rates k e 0).2 (k 2))
      (LogPlane.mix p (a 2) (rates k e 0).1 q (k 1) X) (LogPlane.mix p (a 3) (rates k e 0).2 (!q) (k 3) Y)
      t ∂base (Span.past w.b) 4) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,hA,P⟩ := Ray.uniform hm
  obtain ⟨C0,N0,U0⟩ := midCap M (D:=D) h hd hA p (a 0) (by decide : 0<4) (j:=1) (fun _ c => c.gaps.1)
  obtain ⟨C1,N1,U1⟩ := midCap M (D:=D) h hd hA p (a 1) (by decide : 2<4) (j:=3) (fun _ c => c.gaps.2)
  obtain ⟨C2,N2,U2⟩ := lastCap M (D:=D) h hd hA p (a 2) q (by decide : 1<4) X
  obtain ⟨C3,N3,U3⟩ := lastCap M (D:=D) h hd hA p (a 3) (!q) (by decide : 3<4) Y
  refine ⟨C0*C1*C2*C3,by positivity,?_⟩
  intro w hw k s e t m hs hs' he ht
  have u := m.legal hd 0 (by decide)
  have j := m.legal hd 1 (by decide)
  have z := m.legal hd 2 (by decide)
  have v := m.legal hd 3 (by decide)
  have room := m.room hd hs'
  have f1 : 3*(s+mag (k 1))<4*mag (k 0) := by linarith [room.first]
  have g1 : 3*(s+mag (k 3))<4*mag (k 2) := by linarith [room.second]
  have H (x y : ℝ) (l : 0≤(rates k x y).1) (r : 0≤(rates k x y).2) :=
    (Pure.four h hA w (a 0) (a 1) (a 2) (a 3) hm hs j v P
      (Pure.mid h hA p (a 0) l u f1)
      (Pure.mid h hA p (a 1) r z g1)
      (Pure.last h hA p (a 2) q l j X)
      (Pure.last h hA p (a 3) (!q) r v Y)).1
  refine integrated hw (by decide) he ht (by positivity) ?_ ?_
  · intro x hx
    exact H x 0 (rates_nn k hx le_rfl).1 (rates_nn k hx le_rfl).2
  intro t ht
  have t0 : t 0≤w.b := ht 0 (mem_univ _)
  have t1 : t 1≤w.b := ht 1 (mem_univ _)
  have t2 : t 2≤w.b := ht 2 (mem_univ _)
  have t3 : t 3≤w.b := ht 3 (mem_univ _)
  have Y0 := midProfile M h (a 0) t0 p (rfl : mag (k 0) = mag (k 0))
  have Y1 := midProfile M h (a 1) t1 p (rfl : mag (k 2) = mag (k 2))
  have Y2 := endProfile M h (a 2) t2 p q (rfl : mag (k 1) = mag (k 1)) X
  have Y3 := endProfile M h (a 3) t3 p (!q) (rfl : mag (k 3) = mag (k 3)) Y
  have T := Profile.fixed M (bondCap h (a 0) (a 1) t0 t1 hm hA hs (P hs) hs').xle
  have L := Profile.fixed M (bondCap h (a 0) (a 2) t0 t2 hm hA j (P j) le_rfl).xle
  have R := Profile.fixed M (bondCap h (a 1) (a 3) t1 t3 hm hA v (P v) le_rfl).xle
  have d := ((Y0.mul (Y2.mul L)).mul (Y1.mul (Y3.mul R))).mul T
  have T0 := U0 k m w hw _ t0
  have T1 := U1 k m w hw _ t1
  have T2 := U2 k m w hw _ t2
  have T3 := U3 k m w hw _ t3
  have bnd := (mul_le_mul (mul_le_mul (mul_le_mul T0 T1 (by unfold ExchangeDiff.cost budget height Ray.radiusPower; positivity) (by positivity)) T2 (by unfold ExchangeDiff.cost budget height Ray.radiusPower; positivity) (by positivity)) T3 (by unfold ExchangeDiff.cost budget height Ray.radiusPower; positivity) (by positivity))
  simp only [rates,Sample.first,Sample.last,add_zero,ite_self]
  apply d.mono
  exact le_trans (le_of_eq (by unfold ExchangeDiff.cost; ring)) bnd
end MWZ.GeneralDiff
