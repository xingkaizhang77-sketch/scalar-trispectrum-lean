module
public import MWZ.OrigCurrent

/-! The normalized Green kernel on both parts of the outer interval.
The cubic IBP surface is separated at finite endpoints, before either
the time regulator or the large-parameter limit is taken. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge

variable {k z t : ℂ} {F : Wave}
def factor (z : ℂ) (c l : ℝ) := 2*I*(z+ix l)+2*c*l

/-- Integrate the actual current on either side of the lower inner cutoff.
The displayed endpoints are the IBP subtraction, not an identity setting
the unregulated surface equal to zero. -/
def projected (w : Clock.Bulk.Window z t) (U : Leg) (L : Kernel k z)
    (hf : Reg F) (c l p : ℝ) :=
  let R := OuterCut.frozen w.a w.b L F w.a
  let G := w.solve L F hf
  (∫ x in p..w.a, vertex U z c l R.f R.v x) +
  (∫ x in w.a..w.b, vertex U z c l G.f G.v x) +
    I*(surface U (combined z G.f G.v) w.b - surface U (combined z R.f R.v) p)

private lemma join_algebra (A B C J K D : ℂ) :
    -I*(B-A) + D*J + (-I*(C-B)+D*K) + I*(C-A) = D*(J+K) := by ring

theorem joined (w : Clock.Bulk.Window z t) (U : Leg) (L : Kernel k z)
    (hf : Reg F) (c l : ℝ) {p : ℝ} (hp : p ≤ w.a) (hab : w.a ≤ w.b)
    (hs : w.S = power z) :
    projected w U L hf c l p = factor z c l *
      ∫ x in p..w.b, lhs w.S U.v (OuterCut.ordered w.a w.b L F) x
    := by
  let R := OuterCut.frozen w.a w.b L F w.a
  let G := w.solve L F hf
  let J := OuterCut.ordered w.a w.b L F
  have hx := hp.trans_lt w.ha
  have j₁ : EqOn J R.f (uIcc p w.a) := by
    rw [uIcc_of_le hp]
    intro x hx
    simp only [J,R,OuterCut.ordered,OuterCut.clip,max_eq_left ((min_le_left x w.b).trans hx.2),OuterCut.frozen]
  have j₂ : EqOn J G.f (uIcc w.a w.b) := by
    rw [uIcc_of_le hab]
    intro x hx
    simp only [J,G,OuterCut.ordered,OuterCut.clip,min_eq_left hx.2,max_eq_right hx.1,
      Clock.Bulk.Window.solve,InIn.combine]
  have i {a b : ℝ} (ha : a < 0) (hb : b < 0) {Q : Wave}
      (M : Sol k z Q) (j : EqOn J M.f (uIcc a b)) :
      IntervalIntegrable (lhs w.S U.v J) volume a b ∧
      (∫ x in a..b, lhs w.S U.v J x) = (∫ x in a..b, lhs (power z) U.v M.f x) := by
    have ca : Reg (fun x : ℝ => -1/(x:ℂ)) :=
      continuousOn_const.div continuous_ofReal.continuousOn fun _ h => ofReal_ne_zero.mpr (mem_Iio.mp h).ne
    have s := InIn.negInterval ha hb
    refine ⟨(((((ca.pow 3).mul w.cs).mul U.cv).mono s).mul
      ((M.cont.mono s).congr j)).intervalIntegrable,?_⟩
    apply intervalIntegral.integral_congr
    intro x h
    simp only [hs,lhs,j h]
  obtain ⟨i₁,e₁⟩ := i hx w.ha R j₁
  obtain ⟨i₂,e₂⟩ := i w.ha w.hb G j₂
  have mid : surface U (combined z R.f R.v) w.a =
      surface U (combined z G.f G.v) w.a := by
    simp only [surface,combined,Pi.mul_apply,R,G,OuterCut.frozen,Clock.Bulk.Window.solve,InIn.combine]
  dsimp only [projected]
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,e₁,e₂,
    current_ibp U c l R hx w.ha,current_ibp U c l G w.ha w.hb,mid]
  exact join_algebra _ _ _ _ _ _
end MWZ.Original.Bridge
