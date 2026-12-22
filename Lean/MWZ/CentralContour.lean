module
public import MWZ.CentralRegulator
public import MWZ.CentralMean
/-! A single real-axis contour. The unmasked part has the endpoint
counterterm of InIn.inin. The two masked parts use the same End.k. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Original.Bridge
variable (p : Model) (K : Mom)

def mixedPhase (s : ℝ) :=
  AppendixA.mixedPower p.m (mag (K 1)+mag (K 1)) (mag (K 3)+mag (K 3)) s

def rectangle (s : ℝ) : InIn.Reg := fun e r =>
  units (low K) (high K) * BD.exchangeEnds (endAt p false) (endAt p true)
    p.l p.m (Real.log (1/ratio K)) (mixedPhase p K s) e r

def windowValue (s : ℝ) := Moving.paper p (K 1) (K 3) s

lemma units_order : units (low K) (high K) = units (mag (K 1)) (mag (K 3)) := by
  unfold low high Order.sortedMom
  split
  · exact congrArg ofReal (mul_comm (hardScale (mag (K 3)) (mag (K 3)))
      (hardScale (mag (K 1)) (mag (K 1))))
  · rfl

open Clock.AppendixA in
theorem real_axis (ha : p.α ≠ 0) {k l s : ℝ} (hk : 0 < k) (hl : 0 < l) (hs : 0 < s) :
    Evaluates (fun e r => units k l * BD.exchangeEnds
      (Split.endpoint p true (-p.m)) (Split.endpoint p true p.m)
      p.l p.m |Real.log ((l+l)/(k+k))| (mixedPower p.m (k+k) (l+l) s) e r)
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k l l s) := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  have f := Ray.bulk_coeff p ha (neg_sq p.m)
  have g := Ray.bulk_coeff p ha (v := p.m) rfl
  rw [← sub_eq_add_neg] at f
  rw [← Paper.FiniteMatch.collapsed_eq]
  simp only [units,AppendixA.signal,← AppendixA.assemble,
    ← normalization p.α p.Λ p.m k k l l p.scale_pos hm hk hk hl hl,
    mixedPower_eq p.m _ _ s (add_pos hk hk) (add_pos hl hl) hs,ofReal_mul,mul_assoc]
  have t := (Original.Bridge.products _ _ p.l p.m |Real.log ((l+l)/(k+k))|
    (mixedPower p.m (k+k) (l+l) s) _ _ hm (by simp [Split.endpoint,Split.freq,sub_eq_add_neg]) rfl f g).scale
      (↑(hardScale k k * hardScale l l):ℂ)
  rw [both_scales,mixedPower_eq p.m _ _ s (add_pos hk hk) (add_pos hl hl) hs] at t
  rw [← hardScale_eq _ _ _ _ _ _ (add_pos hk hk) (add_pos hl hl)]
  simpa only [ofReal_mul,mul_assoc,mul_left_comm,mul_comm] using t

lemma loc (u : Bool) (h e x y : ℝ) (hh : 0 < h) :
    let E := endAt p u
    let a := left p u
    let b := right p u
    let R := Real.exp (Real.log (1/h))
    cis (E.w * Real.log (1/h)) * contour E E R a b e x y =
      cis (E.w * Real.log (1/h)) *
        (contour E E R a b e x y - InIn.commutator E E R a b e x y) +
      branchKernel p h u e x y := by
  dsimp only [branchKernel]
  rw [Real.exp_log (one_div_pos.mpr hh)]
  ring

lemma mixed (P Q : End) (R e x y : ℝ) :
    InIn.commutator P Q R 1 1 e x y = 0 := by simp [InIn.commutator]

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Probe.Family Y X a d D)
include H
theorem read_rectangle (ha : p.α ≠ 0) {s : ℝ} (hs : 0<s) :
    Evaluates (rectangle p (X 0) s) (windowValue p (X 0) s) := by
  have k := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  unfold rectangle
  simp only [units_order,(sorted H).2.2]
  exact real_axis p ha k l hs

open MWZ.Moving in
theorem same_ends {s : ℝ} (hs : 0<s) :
    Evaluates (fun e r => Shared.simultaneous (Local.four p s (X 0)) e r -
      rectangle p (X 0) s e r) 0 := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have q : Evaluates (fun e r => Ray.rectangle p e r s (mag (X 0 1)) (mag (X 0 3)))
      (foldedValue p (X 0 1) (X 0 3) s) :=
    sewing (A := fun u e r => Ray.dataAt p e r s (mag (X 0 1)) u)
      (B := fun u e r => Ray.dataAt p e r s (mag (X 0 3)) u)
      (X := answer p s (X 0 1)) (Y := answer p s (X 0 3))
      (fun u => ray_side p u j s) (fun u => ray_side p u l s) _
  have a : Evaluates (rectangle p (X 0) s) (foldedValue p (X 0 1) (X 0 3) s) := by
    unfold rectangle
    simp only [units_order,(sorted H).2.2]
    apply CentralMean.along_real
    apply q.congr
    intro e r _ _
    rw [Ray.rectangle_eq p e r j l hs]
    rfl
  simpa only [neg_one_mul,← sub_eq_add_neg,sub_self] using
    (CentralMean.direct p H s).limit.add (a.scale (-1))

end MWZ.Central
