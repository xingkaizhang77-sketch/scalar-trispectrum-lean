module
public import MWZ.SectorModes
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Uniform bounds on a half strip in logarithmic time. The width can depend on the switching rate. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

variable {b : ℝ} {f g : ℂ → ℂ}

def Bdd (b : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ θ : ℝ in 𝓝 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, b ≤ z.re → |z.im| ≤ |θ| → ‖f z‖ ≤ C

def Slow (b : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → Bdd b (fun z => exp (e*eta z)*f z)

lemma Bdd.mul (hf : Bdd b f) (hg : Bdd b g) : Bdd b (fun z => f z*g z) := by
  filter_upwards [hf,hg] with θ h k
  obtain ⟨C,c,H⟩ := h
  obtain ⟨D,d,K⟩ := k
  refine ⟨C*D,mul_nonneg c d,fun z u v => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (H z u v) (K z u v) (norm_nonneg _) c

lemma Bdd.add (hf : Bdd b f) (hg : Bdd b g) : Bdd b (fun z => f z+g z) := by
  filter_upwards [hf,hg] with θ h k
  obtain ⟨C,c,H⟩ := h
  obtain ⟨D,d,K⟩ := k
  exact ⟨C+D,add_nonneg c d,fun z u v =>
    (norm_add_le _ _).trans (add_le_add (H z u v) (K z u v))⟩

lemma Slow.mul (hf : Slow b f) (hg : Slow b g) : Slow b (fun z => f z*g z) := by
  intro e he
  have h := (hf _ (half_pos he)).mul (hg _ (half_pos he))
  convert h using 2
  rename_i z
  rw [mul_mul_mul_comm,← Complex.exp_add,← add_mul,← ofReal_add,add_halves]

lemma Slow.add (hf : Slow b f) (hg : Slow b g) : Slow b (fun z => f z+g z) := by
  intro e he
  simp only [mul_add]
  exact (hf _ he).add (hg _ he)

lemma band {P : ℝ → Prop} (hp : ∀ᶠ y in 𝓝 0, P y) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∀ y : ℝ, |y| ≤ |θ| → P y := by
  obtain ⟨c,hc,h⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hc] with θ ht
  simp only [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  intro y hy
  apply h
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hy.trans_lt ht

lemma cosine : ∀ᶠ θ : ℝ in 𝓝 0, ∀ y : ℝ, |y| ≤ |θ| → 1/2 ≤ Real.cos y :=
  band ((Real.continuous_cos.tendsto 0).eventually (le_mem_nhds (by norm_num)))

lemma sw_re (e : ℝ) (z : ℂ) : ((e:ℂ)*eta z).re = -e * Real.exp z.re * Real.cos z.im := by
  simp [eta,exp_re]; ring

lemma Bdd.slow (h : Bdd b f) : Slow b f := by
  intro e he
  apply Bdd.mul _ h
  filter_upwards [cosine] with θ ht
  refine ⟨1,zero_le_one,fun z _ hz => ?_⟩
  rw [norm_exp,Real.exp_le_one_iff,sw_re]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
    ((by norm_num : (0:ℝ) ≤ 1/2).trans (ht _ hz))

lemma fixed (c : ℂ) : Slow b (fun _ => c) :=
  Bdd.slow (Eventually.of_forall fun _ => ⟨‖c‖, norm_nonneg _, fun _ _ _ => le_rfl⟩)

lemma Slow.neg (hf : Slow b f) : Slow b (fun z => -f z) := by
  simpa using (fixed (-1)).mul hf

lemma Slow.pow (hf : Slow b f) (n : ℕ) : Slow b (fun z => (f z)^n) := by
  induction n with
  | zero => simpa using (fixed (b := b) 1)
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma weakEta : Slow b eta := by
  intro e he
  filter_upwards [cosine] with θ ht
  refine ⟨(e/2)⁻¹,by positivity,fun z _ hz => ?_⟩
  rw [norm_mul,norm_exp,sw_re,eta,norm_neg,norm_exp]
  have h := mul_le_mul_of_nonneg_left (ht _ hz) (mul_pos he (Real.exp_pos z.re)).le
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (show -e*Real.exp z.re*Real.cos z.im ≤ -(e/2*Real.exp z.re) by linarith)) (Real.exp_pos _).le).trans
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith [Real.add_one_le_exp (e/2*Real.exp z.re)]
end MWZ.Sector
