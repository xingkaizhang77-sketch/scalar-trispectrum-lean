module
public import MWZ.ExchangePinchReference
public import MWZ.ExchangeChargedRhs
public import MWZ.ExchangeSurfaceReading
/-! Exact fixed hard coefficients of (b) and both placements of (c)
as a single SK reading after pinching the charged hard line. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.Window (Model Vec mag)
open MWZ.External MWZ.ExchangeCarrier MWZ.Spectrum
open MWZ.ExchangeCharged (hard)
open MWZ.ExchangeSqueezed (D D' defect adjusted companion weighted regulator)
variable {p : Model} {P F : Bool → Wave} {R v x : ℝ} {a : Bool} {V : Wave}
  (s : Setup p P R F) (hv : v^2=p.m^2)

open MWZ.ExchangeCharged (reference source charged_weighted_int rightReg)

lemma cost_eq (p : Model) (c : Bool) (v : ℝ) (B : ℂ) :
    cost p c v B = factor p c * Triad.factor p v / (-2*Δ v) * B := by
  simp only [cost,pinch,div_eq_mul_inv,neg_mul,inv_neg]
  ring

theorem read {p : Model} {P : Bool → Wave} {r t v : ℝ} {i : Vec}
    (hp : Physical p P) (ha : p.α≠0) (c : Bool) (hr : 0<r) (ht : 0<t)
    (hi : 0<mag i) (hs : r<t+mag i) (hv : v^2=p.m^2) :
    SK.Reads (fun w => ∫ x in w.a..w.b, cost p c v (W r v (source p c r t i) x))
      (∑ a : Bool, limUnder pos0 (reference p c a r t i v)) := by
  let F := source p c r t i
  let B := factor p c * Triad.factor p v / (-2*Δ v)
  have u := setup hp ha c hr ht hi hs
  have w : Reg (W r v F) := (rightReg r v true ((u.loc true).regular true 0)).sub
    (rightReg r v false ((u.loc false).regular false 0))
  have j (e : ℝ) (he : 0<e) : IntegrableOn (fun x => D e x * W r v F x) (Iio 0) :=
    charged_weighted_int hp ha c hr ht hi v he
  simp only [cost_eq]
  apply ExchangeSurface.ordinary (continuousOn_const.mul w)
  · intro e he
    apply ((j e he).const_mul B).congr
    filter_upwards with x
    change B*(D e x * W r v F x) = D e x*(B*W r v F x)
    ring
  have g := (hard_test u v).vanish (Δ v)
  have k := (fixed_lim hv hp ha c hr ht hi hs).add (g.lim.const_mul B)
  rw [mul_zero,add_zero] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [fixed_eq hp ha c hr ht hi hs v he]
  have m := green_read u hv he (j e he)
  have h : (∫ x in Iio (0:ℝ), damping e (-x)*(B*W r v F x)) =
      B * ∫ x in Iio (0:ℝ), D e x * W r v F x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)
  change _ = ∫ x in Iio (0:ℝ), damping e (-x)*(B*W r v F x)
  rw [h]
  have n : Δ v ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  rw [← eq_sub_iff_add_eq,← mul_sub,← m]
  unfold B
  field_simp

end MWZ.ExchangePinch
