module
public import MWZ.LineRatio
/-! Complete squeezed waveform, including both massive frequencies,
with the external k^(3/2) multiplying the difference. -/
open Complex Filter Clock Clock.Bulk Clock.InIn Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.FiniteCollapsed MWZ.Spectrum MWZ.Moving
variable {p : Model} {P : Bool → Wave} {i j : Vec} {k : ℝ}

def prediction (p : Model) (j : Vec) (k : ℝ) :=
  ∑ b : Bool, oneWave p j k (index p.m b)

lemma expectation (ha : p.α ≠ 0) (hj : 0 < mag j) (hk : 0<k) :
    prediction p j k + conj (prediction p j k) =
      (↑(k^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag j) (mag j) k):ℂ) := by
  rw [← FiniteMatch.squeezed_eq,prediction,Fintype.sum_bool]
  simp only [index,ite_true,Bool.false_eq_true,ite_false,wave_eq ha hj hk (neg_sq p.m),
    wave_eq ha hj hk (v := p.m) rfl]
  rw [← mul_add,Complex.add_conj,← ofReal_ofNat,← ofReal_div]
  rw [mul_re,add_re,AppendixC.wave_re,AppendixC.wave_re]
  simp only [ofReal_re,ofReal_im,zero_mul,sub_zero,neg_neg,
    sub_neg_eq_add,AppendixC.signal,squeezed_norm _ _ _ _ _ p.scale_pos hj hj hk]
  push_cast
  ring

def posArm (p : Model) (P : Bool → Wave) (i j : Vec) (e x k : ℝ) :=
  (k:ℂ)^ix p.l * oriented p P i j e x k

lemma arm_predict (hp : Physical p P) (hi : 0<mag i) (hj : 0 < mag j)
    (eq : mag i = mag j) (hz : i+j=0) :
    Tendsto (fun t => posArm p P i j t.1.1 t.1.2 t.2 - prediction p j t.2)
      sequential (𝓝 0) := by
  have a := (oriented_limit hp hi hj eq hz).norm
  rw [norm_zero] at a
  apply squeeze_zero_norm' _ a
  have d : Tendsto (fun t => t.2) sequential pos0 := tendsto_snd.mono_left curry_le_prod
  filter_upwards [d.eventually self_mem_nhdsWithin] with t ht
  simp only [posArm,prediction,oneWave,← Finset.mul_sum,← mul_sub,norm_mul,amp_unit p.l ht,one_mul]
  exact le_rfl

theorem squeezed (hp : Physical p P) (ha : p.α ≠ 0) (hi : 0<mag i) (hj : 0 < mag j)
    (eq : mag i = mag j) (hz : i+j=0) :
    Tendsto (fun t => posArm p P i j t.1.1 t.1.2 t.2 + conj (posArm p P i j t.1.1 t.1.2 t.2) -
      ↑(t.2^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag j) (mag j) t.2))
        sequential (𝓝 0) := by
  have a := arm_predict hp hi hj eq hz
  have b := a.add (Complex.continuous_conj.continuousAt.tendsto.comp a)
  rw [map_zero,zero_add] at b
  apply b.congr'
  have d : Tendsto (fun t => t.2) sequential pos0 := tendsto_snd.mono_left curry_le_prod
  filter_upwards [d.eventually self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply,map_sub,← expectation ha hj (Set.mem_Ioi.mp ht)]
  abel
end MWZ.External
