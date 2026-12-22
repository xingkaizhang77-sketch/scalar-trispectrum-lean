module
public import MWZ.ExchangeSqueezedPathDCT

/-! Sum the direct terms and both placements of both hard mixing
vertices. The local source at the instantaneous hard momenta is
separated exactly before comparing the oscillatory coefficients. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.External MWZ.Spectrum
open MWZ.FiniteCollapsed MWZ.ExchangeBox MWZ.Span

variable {n : ℕ} {p : Model} {P : Bool → Wave} {e x : ℝ}
    (hp : Physical p P) (he : 0<e) (hx : 0<x)

include hp he hx
lemma stable_sums {G : ℝ → Weight n} {G₀ : Weight n}
    (H : Stable G G₀) (r : Fin n) (a : ∀ w, acceptable w G₀) (b : ∀ j, Uniform (G₀ j)) :
    Tendsto (fun k => External.arm p P (G k) r e x k - External.arm p P G₀ r e x k) pos0 (𝓝 0) ∧
    Tendsto (fun k => External.pedestal p (G k) r e x - External.pedestal p G₀ r e x) pos0 (𝓝 0) := by
  have z (j : Signs n) (t : Times n) (ht : Tilt.neg t) :
      Tendsto (fun k => G k j t - G₀ j t) pos0 (𝓝 0) := by
    simpa using (H.point j t ht).sub_const (G₀ j t)
  have v (j : Signs n) := fixed (fun w => a w j) (b j)
  constructor
  · have u := tendsto_finsetSum Finset.univ fun j _ =>
      dominated he hx (H.major j) (v j) (waveMajor hp (j r) r) (z j)
    simpa only [External.arm,Finset.sum_const_zero,Finset.sum_sub_distrib] using u
  · have u := tendsto_finsetSum Finset.univ fun j _ =>
      dominated he hx (H.major j) (v j) (pedestalMajor p r) (z j)
    simpa only [External.pedestal,Finset.sum_const_zero,Finset.sum_sub_distrib] using u

variable {i j s : ℝ → Vec} {R : ℝ} {u v : Vec}
  (hR : 0<R) (c : Moving R i j s) (hu : mag u=R) (hv : mag v=R) (hz : u+v=0)
include hR c hu hv hz

lemma stable_tags (z : Tag) :
    Tendsto (fun k => measuredTag p P (i k) (j k) e x k z -
      measuredTag p P u v e x k z) pos0 (𝓝 0) ∧
    Tendsto (fun k => constantTag p (i k) (j k) e x z -
      constantTag p u v e x z) pos0 (𝓝 0) := by
  have h := hR.trans_eq hu.symm
  have l := hR.trans_eq hv.symm
  rcases z with z|⟨_|_,y⟩
  · exact stable_sums hp he hx (direct_stable p hR c hu hv hz z) 0
      (fun w => direct_reg w p u v true z) (direct_growth p l h true z)
  · exact stable_sums hp he hx (mixed_stable p hR c hu hv y) 0
      (fun w => mix_reg w p u v l true y) (mixed_growth p l h true y)
  · exact stable_sums hp he hx (mixed_stable p hR c.swap hv hu y) 0
      (fun w => mix_reg w p v u h true y) (mixed_growth p h l true y)

lemma stable_arms :
    Tendsto (fun k => posArm p P (i k) (j k) e x k - posArm p P u v e x k)
      pos0 (𝓝 0) ∧
    Tendsto (fun k => baseline p (i k) (j k) e x) pos0 (𝓝 (baseline p u v e x)) := by
  have d := stable_tags hp he hx hR c hu hv hz
  have z := tendsto_finsetSum Finset.univ fun b _ => (d b).1
  have w := tendsto_finsetSum Finset.univ fun b _ => (d b).2
  simp only [Finset.sum_sub_distrib,Finset.sum_const_zero] at z w
  constructor
  · simpa only [posArm,External.oriented,mul_sub] using vanishes p.l z
  have a := w.add_const (∑ b, constantTag p u v e x b)
  simp only [sub_add_cancel,zero_add] at a
  exact a.add (continuous_conj.continuousAt.tendsto.comp a)

end MWZ.ExchangeSqueezed
