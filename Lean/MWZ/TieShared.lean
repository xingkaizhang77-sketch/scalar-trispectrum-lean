module
public import MWZ.TieNonlocal
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! One sampling prescription for both parts of the trispectrum. Only the sign of the second triple changes. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (p : Model) (hp : 0<p.l) {k r s h x δ : ℝ} (hk : 0<k) (hr : 0<r)
  (hs : 0<s) (hh : 0<h) (kr : k<r/h) (hd : 0<δ) (hx : 0<x)

def input (k r s δ x : ℝ) (z : Bool) (h : ℝ) :=
  pairRead p k (r/h) s (δ/h) (h*x) z

def localRead (k r s δ h : ℝ) :=
  limUnder pos0 (fun x => Join.rebuild p (input p k r s δ x false) h)

def farRead (k r s δ h : ℝ) :=
  limUnder pos0 (fun x => input p k r s δ x true h)

def total (k r s h : ℝ) := limUnder pos0 fun δ =>
  (h:ℂ)^(9/2:ℂ) * localRead p k r s δ h + farRead p k r s δ h

include hp hk hr hs hd hx in
lemma same_samples :
    input p k r s δ x false =ᶠ[pos0] rawSignal (frame (-1) x) p k r δ := by
  have ne := well
  have ne' : NeBot (pos0.curry pos0) := (path_tends p hs).neBot
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hk),Ioo_mem_nhdsGT (one_div_pos.mpr hx)] with h hg hv
  have qr : k<r/h := (lt_div_iff₀ hg.1).mpr ((mul_comm k h).trans_lt ((lt_div_iff₀ hk).mp hg.2))
  have f : frame (-1) (h*x) = Span.phys (frame (-1) x) hg.1 := by
    simp only [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<x from ⟨by norm_num,hx⟩),
      dite_eq_left (show (-1:ℝ)<0 ∧ 0<h*x from ⟨by norm_num,mul_pos hg.1 hx⟩),
      Span.phys,restrictTo,mul_neg]
  have u : -1 ≤ (frame (-1) (h*x)).b := by
    rw [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<h*x from ⟨by norm_num,mul_pos hg.1 hx⟩)]
    exact neg_le_neg ((lt_div_iff₀ hx).mp hv.2).le
  have j := joint (frame (-1) (h*x)) u p hp hk qr hs (div_pos hd hg.1)
  rw [nhds_prod_eq] at j
  rw [input,pairRead,rawSignal]
  have y : Tendsto (samples (frame (-1) x) p k r h δ) (pos0.curry pos0)
      (𝓝 (OpenEnd.value p hk qr (frame (-1) (h*x)).b (δ/h))) := by
    rw [f] at u ⊢
    apply (OpenEnd.read _ u p hp (div_pos hd hg.1) hk qr).congr'
    filter_upwards with v
    rw [samples,dite_eq_left hg.1]
  exact j.fst.limUnder_eq.trans y.limUnder_eq.symm

include hp hk hr hs hd hx in
lemma reconstruct (h : ℝ) :
    Join.rebuild p (input p k r s δ x false) h = recovered p k r δ x h := by
  have f := full (frame (-1) x) p hp hk hr hd
  have g : Tendsto (fun t : ℝ =>
    (input p k r s δ x false t - (t:ℂ)^3 * Tilt.leading p (Geometry.quad k r 0) (frame (-1) x) δ) /
      (t:ℂ)^(9/2:ℂ) - Wedge.synthesis p (modes (frame (-1) x) p (Geometry.quad k r 0) δ) t)
      pos0 (𝓝 0) := by
    apply f.congr'
    filter_upwards [same_samples p hp hk hr hs hd hx] with t ht
    rw [ht]
  rw [Wedge.reconstruct p _ _ _ g h,recovered,Wedge.reconstruct p _ _ _ f h]

include hp hk hr hs hd in
lemma local_read (small : δ≤1) (h : ℝ) : localRead p k r s δ h = delayed p k r δ h := by
  have a := surface p hp hk hr hd small h
  refine Eq.trans ?_ a.limUnder_eq.symm
  apply Tendsto.limUnder_eq
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (reconstruct p hp hk hr hs hd hx h).symm

include hp hk hs hh kr hd in
lemma far_read (small : δ/h≤1) : farRead p k r s δ h = paired p k (r/h) s (δ/h) := by
  have a := pairs_end p hp hk kr hs (div_pos hd hh) small
  exact ((a.comp (Spectrum.shrink hh)).limUnder_eq).trans a.limUnder_eq.symm


include hp hk hr hs hh kr in
lemma total_limit (ha : p.α ≠ 0) :
    Tendsto (fun δ => (h:ℂ)^(9/2:ℂ) * localRead p k r s δ h + farRead p k r s δ h)
      pos0 (𝓝 (signal p k r h + (a24 p.α p.Λ p.c p.l p.m k (r/h) s : ℂ))) := by
  have g : Tendsto (fun d : ℝ => d/h) pos0 pos0 := by
    simpa only [div_eq_mul_inv,mul_comm] using Spectrum.shrink (inv_pos.mpr hh)
  have y := ((release p hp hk hr h).const_mul ((h:ℂ)^(9/2:ℂ))).add
    ((equals_a24 p hp hk kr hs ha).comp g)
  rw [signal,(release p hp hk hr h).limUnder_eq]
  apply y.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos,g.eventually (Ioo_mem_nhdsGT one_pos)] with d v t
  rw [local_read p hp hk hr hs v.1 v.2.le,far_read p hp hk hs hh kr v.1 t.2.le]
  rfl

end MWZ.Tie

