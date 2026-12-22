module
public import MWZ.RawEmit
/-! Uniform control of the finite edge against each signed,
regulated moment of the second pair. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Tilt
variable (w : Cutoffs) (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) {n : ℕ} {e h : ℝ}


lemma attached (he : 0<e) (eq : mag i = mag j)
    (r : Fin n) (F : ℝ → Weight n) (G : Weight n)
    (hf : ∀ h : ℝ, ∀ hh : 0<h, acceptable (phys w hh) (F h))
    (hg : ∀ w, acceptable w G) (bnd : ∀ a, Uniform (G a))
    (j' : ∀ h : ℝ, ∀ hh : 0<h, w.a ≤ h*w.b →
      ∀ f : Times n → ℂ, ContinuousOn f (box (Mean.resize (back w h) hh) n) →
        (∫ t, f t ∂Window.base (window (Mean.resize (back w h) hh)) n) = (h:ℂ)⁻¹^(3*n) *
          ∫ t, f (Mean.stretch h t) ∂Window.base (window (back w h)) n)
    (k : ∀ h : ℝ, 0<h → ∀ a t, t ∈ box (back w h) n →
      F h a (Mean.stretch h t) = (h:ℂ)^(3*n+3) * (h:ℂ)^ix (Split.freq p (!q)) * G a t) :
    Tendsto (fun h : ℝ => attach w p q i j e F r h / (h:ℂ)^(9/2:ℂ) -
       ∑ u : Bool, wave p q u h * (Spectrum.left p hj q w.a u *
         Tilt.second w e (index p.m (!u)) G r)) pos0 (𝓝 0) := by
  have a (u : Bool) := (approach w p hj q eq u).mul
    (Tilt.moment w he (index p.m (!u)) r hg bnd)
  have d (u : Bool) : Tendsto (fun h => wave p q u h *
      (load w p q i j u h * closeEnd w (aux e G) r (index p.m (!u)) e h) -
      wave p q u h * (Spectrum.left p hj q w.a u * Tilt.second w e (index p.m (!u)) G r))
      pos0 (𝓝 0) := by
    have t := ((a u).sub_const
      (Spectrum.left p hj q w.a u * Tilt.second w e (index p.m (!u)) G r)).norm
    rw [sub_self,norm_zero] at t
    apply squeeze_zero_norm' _ t
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [← mul_sub,norm_mul,Spectrum.unit p q u (mem_Ioi.mp hh),one_mul]
  have f := tendsto_finsetSum Finset.univ fun u _ => d u
  rw [Finset.sum_const_zero] at f
  apply f.congr'
  filter_upwards [self_mem_nhdsWithin,(Mean.towards w.hb).eventually
    (Ioo_mem_nhdsLT w.ha)] with h hh u
  have hp := mem_Ioi.mp hh
  have n : (h:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hp.ne'))
  rw [attach_eq w p q he r F G hp (hf h hp) (hg _) (j' h hp u.1.le) (k h hp),
    mul_div_cancel_left₀ _ n,Finset.sum_sub_distrib]
end MWZ.Common
