module
public import MWZ.ExchangeSingleSum
public import MWZ.CentralSignals
/-! Reconstruct both signed frequencies and restore the momentum
normalization of the single-soft signal. Here q = k₄/(D.x + D.y + D.z).
The denominator is the sum of the limiting hard magnitudes. The
three moving hard magnitudes need not have a constant sum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Paper
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSingle
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel
open MWZ.ExchangeBox Clock.Bulk.SK

def total (D : Central.Data) := D.x + D.y + D.z
def prefactor (D : Central.Data) (p : Model) :=
  p.α^2 / (4 * p.Λ^4 * D.x^2 * D.y^2 * D.z^2 * (total D)^3)
def observable (D : Central.Data) (p : Model) (B : ℂ) (X : ℝ → Mom) (q : ℝ) :=
  prefactor D p * (tone p.l q * limUnder pos0
    (integrated p B X (D.x/total D) (D.y/total D) (D.z/total D) q)).re

def target (D : Central.Data) (p : Model) (q : ℝ) :=
  q^(3/2:ℝ) * TeX.singleFinite p.α p.Λ p.c p.l p.m D.x D.y D.z (total D * q)

def value (D : Central.Data) (p : Model) (v : ℝ) :=
  AppendixB.coef p.c p.l p.m v (D.x/total D) (D.y/total D) (D.z/total D)

lemma phase {q : ℝ} (hq : 0<q) (l v : ℝ) :
    phasePower q⁻¹ l v = ↑(q^(3/2:ℝ)) * (tone l q * tone (-v) q) := by
  rw [phasePower,Real.log_inv,Real.inv_rpow hq.le,
    Real.rpow_neg hq.le,inv_inv,tone,tone,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'),← ofReal_log hq.le,← Complex.exp_add]
  congr 2
  simp only [ix,ofReal_neg,ofReal_mul,ofReal_sub]
  ring

lemma formula (D : Central.Data) (p : Model) {q : ℝ} (hq : 0<q) :
    target D p q = prefactor D p * (tone p.l q *
      (tone p.m q * value D p (-p.m) + tone (-p.m) q * value D p p.m)).re := by
  have g : 0<total D := add_pos (add_pos D.hx D.hy) D.hz
  have s : (D.x+D.y+D.z)/(total D*q) = q⁻¹ := by change total D / _ = _;field_simp
  rw [target,← FiniteMatch.single_eq,← AppendixB.signal_eq (show 0<p.m from Action.mu_pos p.principal)
    D.hx D.hy D.hz D.ax D.ay D.az]
  simp only [AppendixB.signal,s]
  rw [← AppendixC.wave_re,← sub_neg_eq_add p.l p.m,← AppendixC.wave_re,
    phase hq,phase hq,neg_neg]
  have k : q^(3/2:ℝ) * q^(3/2:ℝ) = q^3 := by
    rw [← Real.rpow_add hq,show (3/2:ℝ)+3/2 = (3:ℕ) by norm_num,Real.rpow_natCast]
  have E (z : ℂ) : ((q^(3/2:ℝ):ℝ) * z).re = q^(3/2:ℝ) * z.re := by simp
  simp only [prefactor,value,total,mul_assoc,E,add_re,mul_add,mul_pow]
  generalize q^(3/2:ℝ) = y at *
  have hy : y≠0 := by intro h; rw [h,zero_mul] at k;exact (pow_ne_zero 3 hq.ne') k.symm
  rw [← k]
  field_simp
  ring

theorem restore (D : Central.Data) (p : Model) (B : ℂ) (K : Mom) (X : ℝ → Mom)
    (f : ∀ v : ℝ, (-v)^2=p.m^2 →
      Placed p B K X (D.x/total D) (D.y/total D) (D.z/total D) v) :
    Tendsto (fun q => observable D p B X q - target D p q) pos0 (𝓝 0) := by
  have a := (f (-p.m) (by rw [neg_neg])).physical
  rw [neg_neg] at a
  have b := (f p.m (neg_sq _)).physical
  have z := vanishes p.l (Terminal.waveform (show 0<p.m from Action.mu_pos p.principal).ne' a b)
  have j := (continuous_re.continuousAt.tendsto.comp z).const_mul (prefactor D p)
  rw [zero_re,mul_zero] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [formula D p hq,observable]
  simp only [Function.comp_apply,mul_sub,sub_re,tone,value]

end MWZ.ExchangeSingle
