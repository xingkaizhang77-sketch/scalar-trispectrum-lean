module
public import MWZ.TiePhysical
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Read the signed waveform from the integrals and take the surface and residual damping limits in this order. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) (p : Model) (hp : 0<p.l) {k r h δ : ℝ}
  (hk : 0<k) (hr : 0<r) (hd : 0<δ)

def recovered (k r δ x h : ℝ) :=
  Join.rebuild p (rawSignal (frame (-1) x) p k r δ) h

def delayed (k r δ h : ℝ) := limUnder pos0 (fun x => recovered p k r δ x h)

def signal (k r h : ℝ) :=
  (h:ℂ)^(9/2:ℂ) * limUnder pos0 (fun δ => delayed p k r δ h)

def atEnd (K : Mom) (δ : ℝ) : Wedge.Amps := fun q i =>
  Join.packet p i (Common.arm p (K 1) q) * ∑ z, Tilt.valued p q i (K 2) (K 3) δ z

include hp hk hr hd in
theorem tones (w : ℝ) :
    Tendsto (Join.measured p w (rawSignal W p k r δ)) pos0
      (𝓝 (Wedge.group p (modes W p (Geometry.quad k r 0) δ) w)) :=
  Wedge.extract p _ w _ _ (full W p hp hk hr hd)

include hp hk hr hd in
theorem surface (hd' : δ≤1) (h : ℝ) :
    Tendsto (fun x => recovered p k r δ x h) pos0
      (𝓝 (Wedge.synthesis p (atEnd p (Geometry.quad k r 0) δ) h)) := by
  let K := Geometry.quad k r 0
  obtain ⟨_,_,_,m,n,_⟩ := quad hk hr
  have a := tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun i _ =>
    ((tendsto_finsetSum Finset.univ fun z _ =>
      Tilt.value_at p m n q i hd hd' (by norm_num : (-1:ℝ)<0) z).const_mul
        (Join.packet p i (Common.arm p (K 1) q))).const_mul (wave p q i h)
  apply a.congr'
  filter_upwards with x
  rw [recovered,Wedge.reconstruct p _ _ _ (full (frame (-1) x) p hp hk hr hd)]
  rfl

include hp hk hr in
theorem release (h : ℝ) :
    Tendsto (fun δ => delayed p k r δ h) pos0 (𝓝 (Join.sum p (Geometry.quad k r 0) h)) := by
  let K := Geometry.quad k r 0
  obtain ⟨_,_,_,m,n,d,f,_⟩ := quad hk hr
  have a := tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun i _ =>
    ((Past.all_right p m n d f q i).const_mul
      (Join.packet p i (Common.arm p (K 1) q))).const_mul (wave p q i h)
  apply a.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hd
  rw [delayed,(surface p hp hk hr hd.1 hd.2.le h).limUnder_eq]
  rfl

include hp hk hr in
theorem compare (ha : p.α≠0) (hh : 0<h) (kr : k≤r/h) :
    signal p k r h =
      Local.printedLocal p k (r/h) - (h:ℂ)^(9/2:ℂ) * Spectrum.released p (Geometry.quad k r 0) h := by
  obtain ⟨l,_,_,_,n,_,_,a,b⟩ := quad hk hr
  have m := Join.compare p (Geometry.quad k r 0) l n ha hh (by rw [a,b];exact kr)
  rw [signal,(release p hp hk hr h).limUnder_eq,m,a,b]


end MWZ.Tie

