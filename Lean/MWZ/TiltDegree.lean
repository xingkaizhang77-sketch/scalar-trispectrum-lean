module
public import MWZ.TiltMeasure
/-! Count powers in the SK-summed error bound, not in the individual
branch integrals. The estimates are sufficient, not sharp. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Late
def Degree (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ‖f L‖ ≤ C * L^d
namespace Degree
variable {f g : ℝ → ℝ} {j k : ℕ}
lemma const (z : ℝ) : Degree 0 (fun _ => z) := ⟨‖z‖,norm_nonneg _,by simp⟩
lemma var : Degree 1 (fun L => L) :=
  ⟨1,one_pos.le,fun _ t => by rw [Real.norm_of_nonneg (by linarith),pow_one,one_mul]⟩
lemma lift (a : Degree j f) (u : j ≤ k) : Degree k f := by
  obtain ⟨C,c,h⟩ := a
  exact ⟨C,c,fun L l => (h L l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l u) c)⟩
lemma add (a : Degree j f) (b : Degree k g) : Degree (max j k) (fun L => f L+g L) := by
  obtain ⟨C,c,h⟩ := a.lift (le_max_left j k)
  obtain ⟨D,d,v⟩ := b.lift (le_max_right j k)
  refine ⟨C+D,add_nonneg c d,fun L l => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h L l) (v L l))
lemma mul (a : Degree j f) (b : Degree k g) : Degree (j+k) (fun L => f L*g L) := by
  obtain ⟨C,c,h⟩ := a
  obtain ⟨D,d,v⟩ := b
  refine ⟨C*D,mul_nonneg c d,fun L l => ?_⟩
  have t : 0 < L := by linarith
  rw [norm_mul,pow_add,mul_mul_mul_comm C]
  exact mul_le_mul (h L l) (v L l) (norm_nonneg _) (by positivity)
lemma pow (a : Degree j f) (u : ℕ) : Degree (j*u) (fun L => f L^u) := by
  obtain ⟨C,c,h⟩ := a
  refine ⟨C^u,by positivity,fun L l => ?_⟩
  rw [norm_pow,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h L l) _
end Degree

lemma costs {p : Model} (R : Profile p) (d D : ℝ) :
    Degree 17 (R.aCost d D) ∧ Degree 20 (R.bCost d D) ∧ Degree 23 (R.cCost d D) := by
  let z := Degree.const
  have x := Degree.var
  have a : Degree 2 (legCost d D R.a R.b) :=
    (((z 2).mul ((z (1/(2*d^3)*(R.a+R.b)*D^2)).mul (x.pow 2))).add
      (((z (D^2)).mul x).mul (z (1/(2*d^3))))).add (z (1/(2*d^3)))
  have b : Degree 6 (R.leftCost d D) :=
    ((z _).mul ((z 2).mul (a.pow 2))).add ((z 2).mul
      ((((z _).mul (x.pow 2)).mul (z (D^2+1))).mul (a.pow 2)))
  have c : Degree 9 (R.armCost d D) :=
    (((z 4).mul (((z _).mul x).mul a)).mul
      (((z _).mul a).add ((z 2).mul (((z _).mul x).mul a)))).mul ((x.pow 3).mul (z _))
  have s : Degree 5 R.softCost :=
    (((x.pow 3).mul (z R.e)).mul (z R.v)).mul (x.pow 2)
  exact ⟨((z 16).mul (b.pow 2)).mul s,(((z 8).mul b).mul c).mul s,((z 4).mul (c.pow 2)).mul s⟩

lemma degree_bound {C : ℝ → ℝ} {d : ℕ} (g : Degree d C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ e : ℝ, 0<e → e ≤ 1 → ∀ n : ℕ, ∀ t : Times n,
      ‖switch e t‖ * C (Span.rad t) ≤ D / e^d := by
  obtain ⟨A,a,f⟩ := g
  obtain ⟨B,b,k⟩ := Span.exp_bound one_pos d
  refine ⟨A*B,mul_nonneg a b,fun e he h n t => ?_⟩
  rw [switch,norm_real,Real.norm_of_nonneg (by positivity),le_div_iff₀ (by positivity)]
  have l := k (e*length t) (mul_nonneg he.le ((norm_nonneg _).trans (above t)))
  rw [one_mul] at l
  have j : e*Span.rad t ≤ 1 + e*length t := by
    rw [Span.rad,mul_add,mul_one]
    exact add_le_add h (mul_le_mul_of_nonneg_left (above t) he.le)
  have u := (le_abs_self _).trans (f _ (Span.big t))
  have y := Span.pos t
  calc
    _ ≤ Real.exp (-(e*length t)) * (A*Span.rad t ^ d) * e^d := by gcongr
    _ = A * (Real.exp (-(e*length t)) * (e*Span.rad t)^d) := by rw [mul_pow];ring
    _ ≤ A * (Real.exp (-(e*length t)) * (1+e*length t)^d) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left l a
end MWZ.Tilt
