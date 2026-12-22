module
public import MWZ.SpectrumTotal
/-! Real exponential switching at each later vertex. A comparison
multiplier allows reuse of the polynomial estimates on expanding boxes.
The physical integrand has no maximum-time survival factor. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.Spectrum
variable {n : ℕ} {G : Weight n} {e h b : ℝ}

def length (y : Times n) := ∑ j, ‖y j‖
def switch (e : ℝ) (y : Times n) : ℂ := ↑(Real.exp (-(e * length y)))
def tilt (e : ℝ) (G : Weight n) : Weight n := fun a y => switch e y * G a y
lemma product (e : ℝ) (y : Times n) :
    switch e y = ∏ j, (Real.exp (-(e * ‖y j‖)) : ℂ) := by
  simp only [switch,length,Finset.mul_sum,← Finset.sum_neg_distrib,Real.exp_sum,ofReal_prod]

lemma above (y : Times n) : ‖y‖ ≤ length y := by
  unfold length
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

def adjust (e : ℝ) (y : Times n) : ℂ :=
  ↑(Real.exp (-(e * (length y - ‖y‖))) / (1 + e*‖y‖))
def aux (e : ℝ) (G : Weight n) : Weight n := fun a y => adjust e y * G a y

lemma adjust_bound (he : 0 ≤ e) (y : Times n) : ‖adjust e y‖ ≤ 1 := by
  rw [adjust,norm_real,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg he
    (sub_nonneg.mpr (above y))))).trans (le_add_of_nonneg_right (by positivity))

lemma balance (he : 0 ≤ e) (y : Times n) :
    damping e ‖y‖ * adjust e y = switch e y := by
  have a : damping e ‖y‖ = ↑(Real.exp (-(e*‖y‖)) * (1 + e*‖y‖)) := by
    simp [damping,ofReal_exp,neg_mul]
  rw [a,adjust,switch,← ofReal_mul]
  congr 1
  have m : 1+e*‖y‖ ≠ 0 := by positivity
  rw [mul_assoc,mul_div_cancel₀ _ m,← Real.exp_add]
  congr 1
  ring

lemma tilt_aux (he : 0 ≤ e) (G : Weight n) : damp e (aux e G) = tilt e G := by
  funext a y
  rw [damp,aux,← mul_assoc,balance he]
  rfl

lemma same_adjust (e : ℝ) (hh : 0<h) (t : Times n) :
    adjust (e/h) (Mean.stretch h t) = adjust e t := by
  have u : ‖Mean.stretch h t‖ = h*‖t‖ := by
    change ‖h • t‖ = _
    rw [norm_smul,Real.norm_of_nonneg hh.le]
  have g : length (Mean.stretch h t) = h*length t := by
    simp only [length,Finset.mul_sum,Mean.stretch,norm_mul,Real.norm_of_nonneg hh.le]
  rw [adjust,u,g,← mul_sub,← mul_assoc,div_mul_cancel₀ _ hh.ne',
      ← mul_assoc,div_mul_cancel₀ _ hh.ne',adjust]

lemma scaled (hh : 0<h) {F : Weight n} {z : ℂ} {a : Signs n} {t : Times n}
    (s : F a (Mean.stretch h t) = z * G a t) :
    aux (e/h) F a (Mean.stretch h t) = z * aux e G a t := by
  rw [aux,same_adjust e hh,s,aux,mul_left_comm]

lemma regular (he : 0 ≤ e) {w : Cutoffs} (c : acceptable w G) :
    acceptable w (aux e G) := by
  have a : Continuous (adjust (n := n) e) := by
    unfold adjust length
    fun_prop (disch := intros; positivity)
  exact fun u => a.continuousOn.mul (c u)

lemma control (he : 0 ≤ e) {a : Signs n} (v : Uniform (G a)) :
    Uniform (aux e G a) := by
  obtain ⟨C,d,c,s⟩ := v
  refine ⟨C,d,c,fun t x hx h => ?_⟩
  rw [aux,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (adjust_bound he t)).trans (s t x hx h)

lemma bound (he : 0 ≤ e) {a : Signs n} (u : ∀ a, Uniform (G a)) (hb : b < 0) :
    Growth b (aux e G a) := by
  obtain ⟨C,d,c,s⟩ := control (G := G) he (u a)
  exact ⟨C,d,c,fun y hy => s y b hb hy⟩
end MWZ.Tilt
