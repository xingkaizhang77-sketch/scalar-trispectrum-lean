module
public import MWZ.FluxPair
/-! The surviving coefficients are constants after removing the hard
power law and the two logarithmic phases. -/
open Complex Clock Clock.Bulk Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.Local MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} {k r : ℝ}
def envelope (k : ℝ) := (k:ℂ)^(-(9/2:ℂ))

lemma prep (hk : 0 < k) (w : ℝ) :
    extNorm k * (k:ℂ)^(-(3/2:ℂ) + ix w) =
    1/2 * envelope k * (k:ℂ)^ix w := by
  have n := ofReal_ne_zero.mpr hk.ne'
  have e : (k:ℂ)^(-(3/2:ℂ)) = envelope k * (k:ℂ)^3 := by
    rw [envelope,← cpow_natCast,← cpow_add _ _ n]
    norm_num
  rw [cpow_add _ _ n,e,extNorm]
  field_simp

lemma tail (hr : 0 < r) (w : ℝ) :
    Moving.size r w = (2:ℂ)^(-s w) / 4 * envelope r * (r:ℂ)^(-ix w) := by
  have n := ofReal_ne_zero.mpr hr.ne'
  have e : (r:ℂ)^(-s w) = envelope r * (r:ℂ)^6 * (r:ℂ)^(-ix w) := by
    rw [envelope,← cpow_natCast,← cpow_add _ _ n,← cpow_add _ _ n]
    unfold s
    push_cast
    congr 1
    ring
  rw [Moving.size,show (2:ℂ) = ↑(2:ℝ) by norm_num,mul_cpow_ofReal_nonneg (by norm_num) hr.le,e,extNorm,
    ofReal_ofNat]
  field_simp
  ring

lemma ratio (hk : 0 < k) (hr : 0 < r) (w : ℝ) :
    (k:ℂ)^ix w * (r:ℂ)^(-ix w) = (↑(r/k:ℝ):ℂ)^(-ix w) := by
  rw [ofReal_div,div_cpow_ofReal_nonneg hr.le hk.le,cpow_neg,cpow_neg,div_inv_eq_mul]
  ring

def strength (p : Model) (v : ℝ) :=
  let w := p.l-v
  (-1/(2*(v:ℂ))) *
   (-(Moving.phase true * multiplier p * pinch (Δ v)
     (2 * (1/2 * (p.α/p.Λ:ℂ) * p.c * (-2*ix v) * BD.g p.l p.m (-v))))) *
   (I * ((2:ℂ)^(-s w)/4) * (2 * Complex.sinh (InIn.angle w)) * (Split.endpoint p true (-v)).coeff)

theorem exact_phase (hi : 0 < mag i) (hj : 0 < mag j) (u : Bool) :
    amplitude p i j u =
      envelope (mag i) * envelope (mag j) *
      (↑(mag j / mag i:ℝ):ℂ)^(-ix (p.l-index p.m u)) * strength p (index p.m u) := by
  rw [amplitude,join,y_eq,← ratio hi hj,← sub_eq_add_neg,tail hj]
  have r (v : ℝ) : final p (mag i) false v =
      (1/2 * envelope (mag i) * (mag i:ℂ)^ix (p.l-v)) * (p.α/p.Λ:ℂ) * p.c * (-2*ix v) *
        BD.g p.l p.m (-v) := by
    rw [← prep hi]
    simp only [final,signed,chem,Split.freq,Bool.false_eq_true,ite_false,neg_neg]
    ring
  rw [residue,spread,r]
  simp only [strength,pinch]
  ring

theorem strength_ne (hi : 0 < mag i) (hj : 0 < mag j) (hl : 0 < p.l) (ha : p.α ≠ 0)
    (hz : 0 < p.c) (hc : p.c < 1) (u : Bool) : strength p (index p.m u) ≠ 0 := by
  have e := survives p u hi hj hl ha hz hc
  rw [exact_phase p hi hj] at e
  exact right_ne_zero_of_mul e
end MWZ.Flux
