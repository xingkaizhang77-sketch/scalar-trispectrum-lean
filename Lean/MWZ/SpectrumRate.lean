module
public import MWZ.SpectrumSqueezed
/-! The coefficient is finite at fixed parameters. Along the mass and
chemical potential rays used in the manuscript it is subleading. -/
open Complex Filter Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed Clock.Paper
variable {α Λ c l m v : ℝ}

def rateValue (α Λ c l m v : ℝ) :=
  (1-c)^2*l^2*α^4/(2*Λ^8*v^2) *
    (c^2 * BD.G l m * normSq (Clock.V (↑(1-c:ℝ)) (ix l) (ix (-v))) * (Real.pi/8))

lemma transfer_limit (α c l : ℝ) (hΛ : 0<Λ) (hv : v ≠ 0) :
    Tendsto (fun n : ℝ => normSq (transfer α Λ c (n*l) (n*v))) atTop
      (𝓝 ((1-c)^2*l^2*α^4/(2*Λ^8*v^2))) := by
  have u : Tendsto (fun n : ℝ => 2*Λ^8*(v^2+9/4*n⁻¹^2)) atTop (𝓝 (2*Λ^8*v^2)) := by
    simpa using ((((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul
      (9/4:ℝ)).const_add (v^2)).const_mul (2*Λ^8)
  apply ((tendsto_const_nhds (x := (1-c)^2*l^2*α^4)).div u (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply,transfer_mod,BD.D]
  have b : (n*v)^2+9/4 = n^2 * (v^2+9/4*n⁻¹^2) := by field_simp
  rw [b,mul_pow n l,← mul_assoc (2*Λ^8),mul_right_comm (2*Λ^8)]
  field_simp

theorem residue_rate (α c : ℝ) (hΛ : 0<Λ) (hl : 0<l) (hm : 0<m) (h : l ≠ m)
    (hv : v=m ∨ v= -m) :
    Tendsto (fun n : ℝ => n^4 * normSq (extra α Λ c (n*l) (n*m) (n*v)) /
      Clock.decay (n*AppendixC.gap l m (-v))^2) atTop (𝓝 (rateValue α Λ c l m v)) := by
  have z : v ≠ 0 := by rcases hv with rfl|rfl <;> linarith
  have s : -v=m ∨ -v= -m := by rcases hv with rfl|rfl <;> simp
  have a := (transfer_limit α c l hΛ z).mul (AppendixC.rate (α := α) (c := c) hl hm h s)
  apply a.congr
  intro n
  rw [extra,normSq_mul,mul_neg]
  ring

theorem sum_decay (α c : ℝ) (hΛ : 0<Λ) (hl : 0<l) (hm : 0<m) (h : l ≠ m) (k : ℕ) :
    Tendsto (fun n : ℝ => (n:ℂ)^k * extra α Λ c (n*l) (n*m) (-(n*m))) atTop (𝓝 0) := by
  have b := residue_rate α c hΛ hl hm h (Or.inr (rfl : -m= -m))
  rw [neg_neg,(AppendixC.gaps hl hm).1] at b
  simpa only [mul_neg] using AppendixC.rapid hm k b

theorem diff_decay (α c : ℝ) (hΛ : 0<Λ) (hl : m<l) (hm : 0<m) :
    Tendsto (fun n : ℝ => (n:ℂ) * extra α Λ c (n*l) (n*m) (n*m)) atTop (𝓝 0) := by
  have b := residue_rate α c hΛ (hm.trans hl) hm hl.ne' (Or.inl (rfl : m=m))
  simp only [(AppendixC.gaps (hm.trans hl) hm).2,max_eq_right (sub_nonpos.mpr hl.le),
    mul_zero,show Clock.decay 0=1 by simp [Clock.decay],one_pow,div_one] at b
  have g := (b.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)).sqrt
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,Real.sqrt_zero] at g
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.sqrt_sq (norm_nonneg ((n:ℂ) * extra α Λ c (n*l) (n*m) (n*m))),
    ← normSq_eq_norm_sq,normSq_mul,normSq_ofReal]
  congr 1
  field_simp
end MWZ.Spectrum
