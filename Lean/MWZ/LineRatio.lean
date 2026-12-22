module
public import MWZ.LineThree
/-! Convert the actual hard Fourier scale and soft-line amplitudes to
the momentum convention of Appendix C, before taking the real part. -/
open Complex Filter Clock Clock.Bulk Clock.InIn Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.FiniteCollapsed MWZ.Spectrum MWZ.Moving
variable {p : Model} {j : Vec} {r k v : ℝ}

lemma ratio (l v : ℝ) (hr : 0 < r) (hk : 0 < k) :
    (k:ℂ)^ix l * (k:ℂ)^ix v * (2*(r:ℂ))^(-Clock.s (l+v)) =
      (↑(k^(3/2:ℝ)):ℂ) * (↑((r+r)/k:ℝ):ℂ)^3 * phasePower ((r+r)/k) l (-v) := by
  have d : 0<(r+r)/k := by positivity
  have t := ofReal_ne_zero.mpr hk.ne'
  have b : (2*(r:ℂ))^(-Clock.s (l+v)) =
      (↑((r+r)/k:ℝ):ℂ)^(-Clock.s (l+v)) * (k:ℂ)^(-Clock.s (l+v)) := by
    rw [← mul_cpow_ofReal_nonneg d.le hk.le,← ofReal_mul,div_mul_cancel₀ _ hk.ne',ofReal_add,two_mul]
  rw [← soft_phase d,softAt_scale d,sub_neg_eq_add,b,← cpow_add _ _ t,ofReal_cpow hk.le,
    show ix l + ix v = ix (l+v) by simp [ix,add_mul],
    show (↑(3/2:ℝ):ℂ) = ix (l+v) + -Clock.s (l+v) by unfold Clock.s;push_cast;ring,
    cpow_add _ _ t]
  have dn := ofReal_ne_zero.mpr d.ne'
  generalize (↑((r+r)/k:ℝ):ℂ) = y at *
  field_simp

def oneWave (p : Model) (j : Vec) (k v : ℝ) :=
  (k:ℂ)^ix p.l * (channel p k v * sumAt v (out p j true))

set_option maxHeartbeats 800000 in
lemma wave_eq (ha : p.α ≠ 0) (hj : 0 < mag j) (hk : 0<k) (hv : v^2=p.m^2) :
    oneWave p j k v = (↑(k^(3/2:ℝ) * squeezedNorm p.α p.Λ (mag j) (mag j) k):ℂ) / 2 *
      (phasePower ((mag j+mag j)/k) p.l (-v) * AppendixC.coef .total p.α p.c p.l p.m v) := by
  have r := ratio p.l v hj hk
  have h : (↑(extNorm (mag j)).re:ℂ) = extNorm (mag j) := by
    rw [(external_factor _).1,extNorm];push_cast;rfl
  simp only [oneWave,channel,Flux.y_eq,Ray.bulk_coeff p ha hv,pref,Moving.size,squeezedNorm,
    ofReal_mul,h,ofReal_div,ofReal_ofNat,ofReal_pow,ofReal_neg,AppendixC.coef,AppendixC.weight,
    Clock.sk,InIn.angle]
  rw [show (↑(mag j+mag j:ℝ):ℂ)/(k:ℂ) = ↑((mag j+mag j)/k:ℝ) by rw [ofReal_div]]
  generalize (↑((mag j+mag j)/k:ℝ):ℂ) = z at *
  linear_combination ((p.α:ℂ)/p.Λ * p.c * BD.g p.l p.m v * I * extNorm (mag j)^2 *
    (2 * Complex.sinh ((Real.pi:ℂ)*(↑(p.l+v:ℝ):ℂ)/2-I*Real.pi/4)) * (-(p.α:ℂ)/(p.Λ:ℂ)^2) *
    Clock.V (↑(1-p.c:ℝ)) (ix p.l) (Δ v) * J (p.l+v)) * r
end MWZ.External
