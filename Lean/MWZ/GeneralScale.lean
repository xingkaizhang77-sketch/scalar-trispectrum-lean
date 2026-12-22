module
public import MWZ.ExchangeMain

/-! Exact normalizations relating the oriented Wick rows and their physical waveforms. -/
open Complex Filter Clock Clock.Bulk MWZ MWZ.Window MWZ.Spectrum
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralScale
variable (D : Central.Data) (p : Model)
theorem B_norm (ha : p.α ≠ 0) :
    (ExchangeSingle.prefactor D p:ℂ) * SK.Triangle.norm (D.x/ExchangeSingle.total D) (D.y/ExchangeSingle.total D) (D.z/ExchangeSingle.total D) * Attach.norm p / External.pref p = 2 / (ExchangeSingle.total D:ℂ)^9 := by
  have h1 := D.hx
  have h2 := D.hy
  have h3 := D.hz
  have h4 : (p.Λ:ℂ) ≠ 0 := ofReal_ne_zero.mpr p.scale_pos.ne'
  have h5 : (p.α:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  have hp : (ExchangeSingle.total D:ℂ) ≠ 0 := ofReal_ne_zero.mpr (add_pos (add_pos D.hx D.hy) D.hz).ne'
  have x := ofReal_ne_zero.mpr h1.ne'
  have y := ofReal_ne_zero.mpr h2.ne'
  have z := ofReal_ne_zero.mpr h3.ne'
  unfold ExchangeSingle.prefactor SK.Triangle.norm Attach.norm External.pref
  push_cast
  field_simp
  ring
theorem C_norm (ha : p.α ≠ 0) :
    ExchangeGradient.amplitude p * ((p.Λ:ℂ)^2/(I*p.α)) / External.pref p = 1 := by
  have h4 : (p.Λ:ℂ) ≠ 0 := ofReal_ne_zero.mpr p.scale_pos.ne'
  have h5 : (p.α:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  unfold ExchangeGradient.amplitude External.pref
  have hI := Complex.I_ne_zero
  field_simp

end MWZ.GeneralScale
