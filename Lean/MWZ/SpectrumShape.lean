module
public import MWZ.SpectrumUnique
/-! The regulated integral produces genuine oscillations in the ratio.
This conclusion does not require resolving the difference tone at threshold. -/
open Complex Filter Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.FiniteCollapsed MWZ.Moving
variable (p : Model) (K : Mom) (hj : 0<mag (K 1)) (hl : 0<mag (K 3))
  {h : ℝ}

include hj hl in
theorem mode_scale (hh : 0<h) (u : Bool) :
    Trace.mode p (change K h) u = (h:ℂ)^(9/2:ℂ) *
      ((h:ℂ)^ix (p.l-index p.m u) * Trace.mode p K u) := by
  unfold Trace.mode Flux.envelope
  rw [show change K h 1 = K 1 by rfl,show change K h 3 = Mean.up h (K 3) by rfl,Mean.size hh,
    div_right_comm (mag (K 3)) h (mag (K 1)),ofReal_div (mag (K 3)) h,
    ofReal_div (mag (K 3) / mag (K 1)) h,div_cpow_ofReal_nonneg hl.le hh.le,
    div_cpow_ofReal_nonneg (div_pos hl hj).le hh.le,cpow_neg (h:ℂ),cpow_neg (h:ℂ),
    div_inv_eq_mul,div_inv_eq_mul]
  ring

include hj hl in
theorem exact_scale (hh : 0<h) :
    Trace.harmonics p (change K h) = (h:ℂ)^(9/2:ℂ) * released p K h := by
  rw [identify p K hj hl hh,Finset.mul_sum,Trace.harmonics]
  refine Finset.sum_congr rfl fun u _ => ?_
  have v : conj ((h:ℂ)^(9/2:ℂ)) = (h:ℂ)^(9/2:ℂ) := by
    have t := cpow_conj (h:ℂ) (9/2:ℂ) (by rw [arg_ofReal_of_nonneg hh.le];exact Real.pi_ne_zero.symm)
    simpa [map_ofNat] using t.symm
  rw [mode_scale p K hj hl hh u,map_mul,v,pair,mul_add]

def freqAt (i : Bool × Bool) := Split.freq p (!i.1) + index p.m (!i.2)
def weightAt (i : Bool × Bool) := finalCoeff p K i.1 i.2

theorem frequency_sum (h : ℝ) :
    released p K h = ∑ i : Bool × Bool, tone (freqAt p i) h * weightAt p K i := by
  rw [Fintype.sum_prod_type];rfl

include hj hl in
theorem distinct (hlam : 0<p.l) (ha : p.α ≠ 0) (hc : 0<p.c) (h1 : p.c < 1) (z : ℂ) :
    ¬Tendsto (released p K) (𝓝[>] 0) (𝓝 z) := by
  intro e
  let i := (false,false)
  have hm : 0<p.m := Action.mu_pos p.principal
  have r : freqAt p i = p.l+p.m := rfl
  have h := unique_tone (freqAt p) (freqAt p i) (by rw [r];positivity)
    (Finset.univ.erase i) (by
      rintro ⟨_|_,_|_⟩ g <;> simp [i] at g <;> rw [r] <;>
        simp only [freqAt,Split.freq,index,Bool.not_false,Bool.not_true,ite_true,
          Bool.false_eq_true,ite_false] <;> linarith)
    (weightAt p K) (weightAt p K i) z (by
      apply e.congr
      intro x
      rw [frequency_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ i)])
  have g : weightAt p K i = Trace.mode p K false := Flux.exact_phase p hj hl false
  exact Trace.nonzero p K hj hl hlam ha hc h1 false (g.symm.trans h)
end MWZ.Spectrum
