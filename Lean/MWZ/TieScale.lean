module
public import MWZ.TieDirect
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Exact rescaling on the infinite past. The cancellation in the nonoscillatory term takes place before integration. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable {n : ℕ} {F G : Weight n} {b δ h : ℝ} (p : Model) (q i : Bool) (j : Fin n)
    (hh : 0<h) (hb : b<0)

def Scaled (p : Model) (q : Bool) (h : ℝ) (F G : Weight n) : Prop :=
  ∀ a t, Tilt.neg t → F a (Mean.stretch h t) =
    (h:ℂ)^(3*n+3) * (h:ℂ)^ix (Split.freq p (!q)) * G a t

variable (hs : Scaled p q h F G)

include hh hs in
lemma switch_shift (a : Signs n) {x : Times n} (hx : Tilt.neg x) :
    (h:ℂ)⁻¹^(3*n) * Tilt.tilt (δ/h) F a (Mean.stretch h x) =
      Mean.dilation p h (!q) * Tilt.tilt δ G a x := by
  have t : Tilt.length (Mean.stretch h x) = h*Tilt.length x := by
    simp only [Tilt.length,Finset.mul_sum,Mean.stretch,norm_mul,Real.norm_of_nonneg hh.le]
  have g := ofReal_ne_zero.mpr hh.ne'
  rw [Tilt.tilt,Tilt.switch,t,← mul_assoc (δ/h),div_mul_cancel₀ _ hh.ne',hs _ _ hx,
    pow_add,inv_pow,Mean.dilation,Tilt.tilt,Tilt.switch]
  field_simp

include hh hb hs in
lemma pull (a : Signs n) (V : Wave) :
    final (h*b) (δ/h) F j (index p.m (!i)) a V =
    Join.normPhase p q i h * final b δ G j (index p.m (!i)) a (fun t => V (h*t)) := by
  rw [final,scale hh hb,final,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Span.supp b hb] with x hx
  have t : Tilt.neg x := fun j => (hx j (mem_univ _)).trans_lt hb
  rw [← mul_assoc,← mul_assoc,switch_shift p q hh hs _ t,
    show Mean.stretch h x j = h*x j from rfl,Mean.expand _ hh (t j),Join.normPhase,
    ← Spectrum.scaling p q i hh]
  ring

include hh hs in
lemma second (W : Cutoffs) :
    OpenEnd.right (h*W.b) (δ/h) (index p.m (!i)) F j =
      Join.normPhase p q i h * Tilt.second W δ (index p.m (!i)) G j := by
  simp only [OpenEnd.right,pull p q i j hh W.hb hs,← Finset.mul_sum]
  simp only [final,mul_one,Tilt.second]

include hh hs in
lemma first (W : Cutoffs) (k : ℝ) :
    Tilt.first (Span.phys W hh) p q k (δ/h) F j =
      (h:ℂ)^3 * Tilt.first W p q k δ G j := by
  rw [Tilt.first,Tilt.first,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (Span.phys W hh).b=h*W.b from rfl,scale hh W.hb,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Span.supp W.b W.hb] with x hx
  have t : Tilt.neg x := fun j => (hx j (mem_univ _)).trans_lt W.hb
  rw [← mul_assoc,switch_shift p q hh hs _ t,show Mean.stretch h x j = h*x j from rfl]
  simp only [Mean.plain,Trace.directPhase,Mean.expand _ hh (t j),Mean.dilation]
  have m := Mean.cancel p q hh
  unfold Mean.cycle at m
  conv_rhs => lhs; rw [← mul_one ((h:ℂ)^3),← m]
  ring

end MWZ.Tie

