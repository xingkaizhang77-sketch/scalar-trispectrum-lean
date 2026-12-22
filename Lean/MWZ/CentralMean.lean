module
public import MWZ.MeanShared
/-! Sew the two possible Wightman weights directly. Do not extract
the cross terms by a second limit or compare with a target formula. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CentralMean
open MWZ.Local MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed

theorem along_real (P Q : End) (l m L : ℝ) (X B z : ℂ)
    (h : Evaluates (fun e r => B * Ray.four P Q l m L X e r) z) :
    Evaluates (fun e r => B * BD.exchangeEnds P Q l m L X e r) z := by
  let d := normSq (BD.late m)
  let f := normSq (BD.late (-m))
  let u := conj (BD.late (-m))*BD.late m*X
  have a := ((((Ray.difference P P d f).scale (cis ((l-m)*L))).add
    ((Ray.difference Q Q f d).scale (cis ((l+m)*L)))).add
    ((Ray.difference Q P 1 1).scale (cis (l*L)*u))).add
    ((Ray.difference P Q 1 1).scale (cis (l*L)*conj u))
  have t := h.add ((a.add a.bar).scale (-B))
  simp only [mul_zero,add_zero,map_zero] at t
  apply t.congr
  intro e r hr hr'
  simp only [Ray.four,BD.exchangeEnds,inin_eq _ _ _ _ _ _ _ hr hr',d,f,u,map_add,map_mul,map_sub]
  ring

variable (p : Model) (K : Mom)

lemma local_only (hj : 0 < mag (K 1)) (hl : 0 < mag (K 3))
    (h : mag (K 0) = mag (K 1)) (t : mag (K 2) = mag (K 3)) (z : K 0+K 1=0) (v : K 2+K 3=0) :
    Shared.Joint (pairCut p K) (Local.selected p (K 1) (K 3) (decide (mag (K 3) < mag (K 1)))) := by
  have e : flipAt K = decide (mag (K 3) < mag (K 1)) := by
    simp [flipAt,h,t,show mag (K 3)+mag (K 3) < mag (K 1)+mag (K 1) ↔
      mag (K 3) < mag (K 1) by constructor <;> intro <;> linarith]
  have a (q : Bool) := Shared.crossed_joint (X := fp p (K 0) (K 1) q)
    (Y := fp p (K 2) (K 3) (!q)) (A := out p (K 1) q) (B := out p (K 3) (!q)) (m := p.m)
    (read_fp p _ _ q hj h z) (read_fp p _ _ (!q) hl t v) (flipAt K)
  rw [← e]
  unfold pairCut
  simp only [Local.selected,Fintype.sum_bool]
  exact (a true).add (a false)

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
include H
lemma cross_only (s : ℝ) :
    Shared.Joint (diagonal p s (X 0)) (∑ u : Bool, signalPair p (X 0 1) (X 0 3) s u) := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have z : mag (X 0 0 + X 0 1) = 0 := by rw [H.zero.1];simp [mag,scalar]
  have t : mag (X 0 2 + X 0 3) = 0 := by rw [H.zero.2];simp [mag,scalar]
  have pair (u q : Bool) : Shared.Joint (paired p s (X 0) u q)
      (joinedAt s p.m u (out p (X 0 1) q) (out p (X 0 3) (!q))) := by
    have e := Shared.product ((direct_read p j H.pairs.1 z q u).scale (amplitude s p.m u))
      (direct_read p l H.pairs.2 t (!q) u)
    simp only [sumAt,score,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,
      Pi.smul_apply,smul_eq_mul,mul_assoc] at e
    unfold paired joinedAt sumAt
    exact e
  unfold diagonal
  simp only [signalPair,Fintype.sum_bool]
  exact ((pair true true).add (pair true false)).add ((pair false true).add (pair false false))

theorem direct (s : ℝ) :
    Shared.Joint (Local.four p s (X 0)) (foldedValue p (X 0 1) (X 0 3) s) := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have c := local_only p _ j l H.pairs.1 H.pairs.2 H.zero.1 H.zero.2
  have e : foldedValue p (X 0 1) (X 0 3) s =
      Local.selected p (X 0 1) (X 0 3) (decide (mag (X 0 3) < mag (X 0 1))) +
      ∑ u : Bool, signalPair p (X 0 1) (X 0 3) s u := by
    simp only [foldedValue,answer,labels,Finset.sum_add_distrib,signalPair,Local.selected]
    rw [Finset.sum_comm,add_comm]
  rw [e]
  exact c.add (cross_only p H s)

end MWZ.CentralMean
