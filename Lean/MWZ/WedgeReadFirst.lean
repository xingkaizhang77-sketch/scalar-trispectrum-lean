module
public import MWZ.WedgeExact
/-! Use the actual finite-difference and frequency projection in each order, without projecting any target phase into the input. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable {K : Mom} (hk : 0<mag (K 2)) (hl : 0<mag (K 3)) (he : 0<e) (he' : e≤1)
    {L : Input} {a : ℝ} (ha : a<0) {A : Amps} (g : regular L a A)
def before (F : Cutoffs → ℝ → ℂ) (a h : ℝ) := limUnder future (fun b => F (W a b) h)

include hk hl he he' ha in
theorem measured (x : ℝ) (F : Cutoffs → ℝ → ℂ)
    (k : ∀ h : ℝ, 0<h → Tendsto (fun b => F (W a b) h) future (𝓝 (closed p K a e h A))) :
    Join.rebuild p (before F a) x = synthesis p (coeff p K e A) x := by
  refine reconstruct p _ _ 0 ?_ x
  apply (closed_limit p hk hl he he' ha A).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [mul_zero,sub_zero,before,(k h hh).limUnder_eq]

include hk hl he he' ha g in
theorem first_read (x : ℝ) :
    Join.rebuild p (before (fun v h => pair v p K e h L) a) x =
      synthesis p (coeff p K e A) x :=
  measured p hk hl he he' ha x _ fun _ hh => first p hk hl he he' ha g hh

include hk hl he g in
lemma fixed_limit (h0 : w.a = a) :
    Tendsto (fun h : ℝ => pair w p K e h L / (h:ℂ)^(9/2:ℂ) -
      synthesis p (fun q u => A q u * Join.right w p q u e (K 2) (K 3)) h)
      pos0 (𝓝 0) := by
  have t (b c : Bool) : Tendsto (fun h => term w p b c K e h L) pos0
      (𝓝 (A b c * Join.right w p b c e (K 2) (K 3))) := by
    apply (((g b c).comp (Mean.towards w.hb)).mul
      (Join.right_limit w p b c hk hl he)).congr'
    filter_upwards [(Mean.towards w.hb).eventually (Ioo_mem_nhdsLT w.ha),
      self_mem_nhdsWithin] with h hw hh
    rw [term,dite_eq_left (mem_Ioi.mp hh),dite_eq_left (mem_Ioi.mp hh),
      scale w p b c hk hl he (mem_Ioi.mp hh) hw.1.le]
    simp only [Function.comp_apply,← h0,window_eq w.ha hw.2,phys]
  apply (faithful p (R:=id) (F:=fun h b c => term w p b c K e h L) self_mem_nhdsWithin t).congr'
  filter_upwards [(Mean.towards w.hb).eventually (Ioo_mem_nhdsLT w.ha),
    self_mem_nhdsWithin] with h hw hh
  change 0<h at hh
  rw [divide w p hk hl he hh hw.1.le,mul_div_cancel_left₀ _
    (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hh.ne')))]
  rfl

include hk hl he g in
lemma h_first (h0 : w.a = a) (x : ℝ) :
    Join.rebuild p (fun t => pair w p K e t L) x =
      synthesis p (fun q u => A q u * Join.right w p q u e (K 2) (K 3)) x := by
  refine reconstruct p _ _ 0 ?_ x
  simp only [mul_zero,sub_zero]
  exact fixed_limit w p hk hl he g h0

end MWZ.Wedge
