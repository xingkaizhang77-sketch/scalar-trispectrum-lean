module
public import MWZ.ExchangePinchDefect
/-! Exact matching of branch weights, keeping the signs of the
two fixed-reference physical charged diagrams. -/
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

open MWZ.ExchangeCharged (reference source amplitude bFactor cFactor resolved)
open MWZ.ExchangeSqueezed (phase_eq)
variable {t e : ℝ} {i : Vec}
  (hp : Physical p P) (ha : p.α≠0) (c : Bool)
  (hr : 0<R) (ht : 0<t) (hi : 0<mag i) (hs : R<t+mag i)

lemma fixed_pair (p : Model) (c : Bool) (R t : ℝ) (i : Vec) (v e x : ℝ) :
    ExchangeCharged.weight p c false R R t i e x * Attach.wave p v x +
    ExchangeCharged.weight p c true R R t i e x * Attach.wave p v x =
      factor p c * Triad.factor p v * (D e x * L p (source p c R t i) R v x) := by
  simp only [ExchangeCharged.weight,ExchangeCharged.amplitude,cFactor,bFactor,Attach.wave,MWZ.sign,
    Bool.false_eq_true,ite_false,ite_true,D,L,Lone,lhs,Dyson.leg,Bulk.external,
    light,plane,phase_eq,speed,factor]
  by_cases h : x=0
  · simp [h]
  cases c <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;>
    field_simp [ofReal_ne_zero.mpr h] <;> ring

include hp ha hr ht hi hs

theorem fixed_result (a : Bool) :
    Result p P a (origin (ExchangeCharged.weight p c a R R t i))
      (ExchangeCharged.weight p c a R R t i) := by
  have u := setup hp ha c hr ht hi hs
  exact (resolved (A:=fun _ => ExchangeCharged.amplitude p c a R) tendsto_const_nhds hr
    (scale_one hr) (u.route a) (u.loc a) tendsto_const_nhds hp ha).2

theorem fixed_eq (v : ℝ) (he : 0<e) :
    (∑ a : Bool,reference p c a R t i v e) =
    factor p c * Triad.factor p v * ∫ x in Iio (0:ℝ), D e x * L p (source p c R t i) R v x := by
  have j (a : Bool) : IntegrableOn (fun x =>
      ExchangeCharged.weight p c a R R t i e x * Attach.wave p v x) (Iio 0) :=
    ((fixed_result hp ha c hr ht hi hs a).ref e he).2.1 v
  rw [Fintype.sum_bool,add_comm]
  simp only [reference,ExchangeCarrier.coefficient,origin,
    ← integral_add (j false) (j true),fixed_pair,integral_const_mul]

include hv in
theorem fixed_lim :
    Tendsto (fun e => ∑ a : Bool,reference p c a R t i v e) pos0
      (𝓝 (∑ a : Bool,limUnder pos0 (reference p c a R t i v))) := by
  apply tendsto_finsetSum
  intro a _
  obtain ⟨A,h,_⟩ := (fixed_result hp ha c hr ht hi hs a).terminal v hv
  change Tendsto (reference p c a R t i v) pos0 (𝓝 A) at h
  rw [h.limUnder_eq]
  exact h

end MWZ.ExchangePinch
