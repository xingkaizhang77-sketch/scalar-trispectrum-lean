module
public import MWZ.CrossSingle
public import MWZ.CrossCompact
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open MWZ.Moment (path)
open MWZ.Shore (Ready grouped cell masks growth_mask arc fibre power_phase masks_add signed across)
variable (p : Model) (q : Bool) {s t : Vec} (ss : 0<mag s) (st : 0<mag t)
open MWZ.Shore (extra half arith dominated extra_int wing_fixed wingSum Good)
variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) {m : ℕ} {c : ℝ} (hc : 0<c)
set_option maxHeartbeats 800000 in
include hl eq ss st hc in
lemma extra_bound :
    ∃ M : ℝ, 0≤M ∧ ∀ x : ℝ × ℝ, 0<x.1 → x.1≤1 → ∀ u ∈ Ico (-1:ℝ) 0,
      ‖Shore.extra p q hl eq s t (Moment.path m c x.1) x u‖ ≤ M*x.1^2*Shore.half u := by
  obtain ⟨A,a,g⟩ := bounded p q ss st ![true]
  obtain ⟨C,hC,f⟩ := Shore.bound p hl eq q
  refine ⟨A*C,by positivity,fun x hh h u hu => ?_⟩
  have y : -1≤x.1*u := by nlinarith [mul_le_mul_of_nonneg_left hu.1 hh.le]
  have j := f (x.1*x.2) (x.1*u) y (mul_neg_of_pos_of_neg hh hu.2)
  simp only [Shore.extra,arc,Matrix.cons_val_zero,norm_mul,norm_div,Mean.unit p q hh,one_mul]
  rw [← arith hu.2 hh]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (g _ (Moment.positive_path m hc hh) _ hu) (div_le_div_of_nonneg_right j (norm_nonneg _)) (by positivity) a)
    (norm_nonneg _)

include hl eq ss st hc in
theorem integrated :
    Good (fun x => ∫ u in (-1:ℝ)..x.2, Shore.extra p q hl eq s t (Moment.path m c x.1) x u) ∧
    ∀ᶠ x : ℝ × ℝ in Wedge.joint, IntervalIntegrable (Shore.extra p q hl eq s t (Moment.path m c x.1) x) volume (-1) x.2 := by
  obtain ⟨M,hM,g⟩ := extra_bound (m:=m) p q ss st hl eq hc
  apply dominated (fun x => Shore.extra p q hl eq s t (Moment.path m c x.1) x) hM
    (fun x => extra_int p q hl eq s t (Moment.path m c x.1)) g
  intro h hh h1 u hu
  have a : -1 ≤ h*u := by nlinarith [mul_le_mul_of_nonneg_left hu.1.le hh.le]
  obtain ⟨z,r⟩ := wing_fixed p hl eq q a
  have v : Inner.has (fun b => wingSum p hl eq q (h*b) (h*u)) := ⟨z,r.comp (Wedge.one hh)⟩
  exact (((v.divide (Strip.diameter h)).scale (Mean.cycle p q h)).scale
    (Strip.late p q ![true] s t (Moment.path m c h) u)).scale (Strip.weightTime u)


end MWZ.Cross
