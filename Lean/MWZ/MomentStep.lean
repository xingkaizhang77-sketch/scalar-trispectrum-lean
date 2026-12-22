module
public import MWZ.MomentCap
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

/-- Forward differences starting at the physical switch value.
The zeroth sample has coefficient one. -/
def diff (d : ℝ) (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0, x => f x
  | n+1, x => diff d f n x - diff d f n (x+d)

def Seed (n : ℕ) (f : ℝ → ℂ) (C : ℝ) :=
  ∃ z : ℂ, z.re≤0 ∧ (∀ d, f d = exp (d*z) * f 0) ∧ (1+‖z‖)^n * ‖f 0‖ ≤ C

variable {n : ℕ} {f g : ℝ → ℂ} {B C d : ℝ}

lemma Seed.const {a : ℂ} (h : ‖a‖≤B) : Seed n (fun _ => a) B :=
  ⟨0,le_rfl,by simp,by simpa using h⟩

lemma Seed.weaken (t : Seed n f B) (h : B≤C) : Seed n f C := by
  obtain ⟨z,u,l,p⟩ := t
  exact ⟨z,u,l,p.trans h⟩

lemma Seed.mul (t : Seed n f B) (s : Seed n g C) : Seed n (fun d => f d*g d) (B*C) := by
  obtain ⟨z,u,l,p⟩ := t
  obtain ⟨y,v,k,q⟩ := s
  refine ⟨z+y,add_nonpos u v,fun d => ?_,?_⟩
  · dsimp only
    rw [l d,k d,mul_add,exp_add];ring
  rw [norm_mul]
  apply le_trans _ (mul_le_mul p q (by positivity) (le_trans (by positivity) p))
  rw [mul_mul_mul_comm _ _ ((1+‖y‖)^n),← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith [norm_add_le z y, mul_nonneg (norm_nonneg z) (norm_nonneg y)]) _

lemma Seed.bound (t : Seed n f B) (hd : 0≤d) :
    ‖diff d f n 0‖ ≤ (2*d)^n * B := by
  obtain ⟨z,u,l,p⟩ := t
  have a (m : ℕ) (x : ℝ) :
      diff d f m x = exp (x*z) * (1-exp (d*z))^m * f 0 := by
    induction m generalizing x with
    | zero => simpa only [diff,pow_zero,mul_one] using l x
    | succ m ih =>
      rw [diff,ih,ih,ofReal_add,add_mul,exp_add,pow_succ];ring
  have k : (↑d*z).re≤0 := by simpa using mul_nonpos_of_nonneg_of_nonpos hd u
  have v : ‖1-exp (d*z)‖≤2*d*(1+‖z‖) := by
    rw [norm_sub_rev]
    apply (exp_gap k).trans
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    nlinarith
  rw [a,ofReal_zero,zero_mul,exp_zero,one_mul,norm_mul,norm_pow]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v n) (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left p (by positivity)

lemma sub_int {α : Type} [MeasurableSpace α] {μ : Measure α}
    {F : ℝ → α → ℂ} (i : ∀ x, 0≤x → Integrable (F x) μ) (hd : 0≤d) (m : ℕ)
    (x : ℝ) (hx : 0≤x) :
    Integrable (fun t => diff d (fun y => F y t) m x) μ ∧
    diff d (fun y => ∫ t, F y t ∂μ) m x =
      ∫ t, diff d (fun y => F y t) m x ∂μ := by
  induction m generalizing x with
  | zero => exact ⟨i x hx,rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih x hx
    obtain ⟨u,v⟩ := ih (x+d) (add_nonneg hx hd)
    simp only [diff,b,v]
    exact ⟨a.sub u,(integral_sub a u).symm⟩

lemma bound_integral {m : ℕ} (w : Cutoffs) {F : ℝ → Times m → ℂ}
    (i : ∀ x, 0≤x → Integrable (F x) (base (Span.past w.b) m))
    (s : ∀ t ∈ Span.region w.b m, Seed n (fun y => F y t) C)
    (hd : 0≤d) :
    ‖diff d (fun y => ∫ t, F y t ∂base (Span.past w.b) m) n 0‖ ≤ mass w m * ((2*d)^n*C) := by
  have := Span.total w.hb
  rw [(sub_int i hd n 0 le_rfl).2]
  have r : Integrable (fun _ : Times m => (2*d)^n*C) (base (Span.past w.b) m) := integrable_const _
  apply (norm_integral_le_of_norm_le r ((Span.supp w.b w.hb).mono
    (fun t ht => (s t ht).bound hd))).trans
  rw [integral_const,smul_eq_mul];exact le_rfl

end MWZ.Moment

