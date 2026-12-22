module
public import MWZ.WedgePair
/-! Uniform over independent positive scale ratios and negative endpoints, also valid after taking the endpoint first. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

lemma faithful {ι : Type*} {D : Filter ι} {R : ι → ℝ} {F : ι → Amps} {A : Amps}
    (hr : ∀ᶠ t in D, 0 < R t)
    (g : ∀ q u, Tendsto (fun t => F t q u) D (𝓝 (A q u))) :
    Tendsto (fun t => synthesis p (F t) (R t) - synthesis p A (R t)) D (𝓝 0) := by
  have f (q u : Bool) : Tendsto (fun t => wave p q u (R t) * F t q u -
      wave p q u (R t) * A q u) D (𝓝 0) := by
    have k := ((g q u).sub_const (A q u)).norm
    rw [sub_self,norm_zero] at k
    apply squeeze_zero_norm' _ k
    filter_upwards [hr] with t ht
    rw [← mul_sub,norm_mul,Spectrum.unit p q u ht,one_mul]
  have h := tendsto_finsetSum Finset.univ fun q _ =>
    tendsto_finsetSum Finset.univ fun u _ => f q u
  simp only [synthesis,Finset.sum_sub_distrib,Finset.sum_const_zero] at h ⊢
  exact h

variable {K : Mom} (hk : 0<mag (K 2)) (hl : 0<mag (K 3)) (he : 0<e) (he' : e≤1)
    {L : Input} {a : ℝ} (ha : a<0) {A : Amps}
include hk hl he he' ha

theorem simultaneous (g : regular L a A) :
    Tendsto (fun x : ℝ × ℝ => pair (W a x.2) p K e x.1 L / (x.1:ℂ)^(9/2:ℂ) -
      synthesis p (coeff p K e A) x.1) joint (𝓝 0) := by
  have t := faithful p (F := fun x q u => term (W a x.2) p q u K e x.1 L)
    (R:=Prod.fst) (start.mono fun _ hx => hx.1)
    (fun q u => limit p q u hk hl he he' ha g)
  apply t.congr'
  filter_upwards [start,both.eventually (Ioo_mem_nhdsLT ha)] with x hx hw
  rw [divide _ p hk hl he hx.1 (by rw [window_eq ha hx.2]; exact hw.1.le),
    mul_div_cancel_left₀ _ (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne')))]

theorem closed_limit (A : Amps) :
    Tendsto (fun h : ℝ => closed p K a e h A / (h:ℂ)^(9/2:ℂ) -
      synthesis p (coeff p K e A) h) pos0 (𝓝 0) := by
  apply (faithful p (F:=fun h q u => A q u * cutArm p (a/h) (K 2) (K 3) (!q) (!u) e)
    (R:=id) self_mem_nhdsWithin (A:=coeff p K e A)
    (fun q u => (cut_limit p (!q) (!u) ha hk hl he he').const_mul (A q u))).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [closed,mul_div_cancel_left₀ _ (cpow_ne_zero_iff.mpr (.inl
    (ofReal_ne_zero.mpr (mem_Ioi.mp hh).ne')))]
  rfl

end MWZ.Wedge
