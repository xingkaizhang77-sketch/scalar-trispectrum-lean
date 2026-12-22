module
public import MWZ.RateAll
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The new comparison integral is built directly from common-maximum weights, without using any hypothetical waveform or coefficient. The contour and the two full Hankel modes occur on the other side. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
open MWZ.Moving MWZ.FiniteCollapsed
variable (W : Cutoffs) {n : ℕ} {G : Weight n} {r : ℝ} {F : Times 2 → ℂ}

open MWZ.Probe
variable (p : Model) {k r δ : ℝ}
def anchored (k r d δ : ℝ) :=
  limUnder atBot fun x => localPart (Sector.clip W x) p d δ true (Geometry.quad k r 0)

theorem compare (hk : 0<k) (kr : k<r) (hd : 0<δ) :
    (∀ᶠ d in pos0, Tendsto (fun x => localPart (Sector.clip W x) p d δ true (Geometry.quad k r 0))
      atBot (𝓝 (anchored W p k r d δ))) ∧
    Tendsto (fun d => Sector.target W p k r d δ 1 false - anchored W p k r d δ)
      pos0 (𝓝 0) := by
  have hr := hk.trans kr
  let K := Geometry.quad k r 0
  obtain ⟨a,b,c,f⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
  have ord : mag (K 0)+mag (K 1)<mag (K 2)+mag (K 3) := by
    simp [K,Geometry.quad,Link.mom,a,b,c,f,add_lt_add kr kr]
  have t := all W p K (b.symm ▸ hk : 0<mag (Geometry.left k 0 (-1))) (a.trans b.symm)
    (c.symm ▸ hr : 0<mag (Geometry.right r 0 1)) (f.symm ▸ hr : 0<mag (Geometry.right r 0 (-1))) hd
  obtain ⟨g,h,m⟩ := t
  have x : ∀ᶠ d in pos0, Tendsto (fun x => localPart (Sector.clip W x) p d δ true K)
      atBot (𝓝 (Sector.target W p k r d δ 1 false - g d)) := by
    filter_upwards [m,Ioo_mem_nhdsGT one_pos] with d j u
    have s := Sector.exists_target W p hk hr one_pos u.1 u.2.le hd.le false
    apply (s.sub j).congr'
    filter_upwards with t
    change Sample.independent (Sector.clip W t) p d δ K - (_ - _) = _
    rw [original _ _ _ _ _ ord,sub_sub_cancel]
  constructor
  · filter_upwards [x] with d j
    rw [anchored,j.limUnder_eq]
    exact j
  apply h.congr'
  filter_upwards [x] with d j
  rw [anchored,j.limUnder_eq,sub_sub_cancel]

theorem read (hk : 0<k) (kr : k<r) (hd : 0<δ) :
    Tendsto (fun v : ℝ × ℝ =>
      Sector.six W p k r (v.1^((1:ℝ)/24)) δ v.2 v.1 false -
      anchored W p k r (v.1^((1:ℝ)/24)) δ) (pos0.curry pos0) (𝓝 0) := by
  have h := ((compare W p hk kr hd).2.comp Tilt.diagonal_rate.1).comp
    (show Tendsto Prod.fst (pos0.curry pos0) pos0 from tendsto_fst.mono_left curry_le_prod)
  have s := Sector.diagonal p hk (hk.trans kr) false (fun _ => W) δ hd.le
  have j := s.add h
  rw [zero_add] at j
  apply j.congr' (.of_forall fun v => ?_)
  change _ - Sector.target W p k r _ δ 1 false + (Sector.target W p k r _ δ 1 false - _) = _
  exact sub_add_sub_cancel _ _ _
end MWZ.Rate
