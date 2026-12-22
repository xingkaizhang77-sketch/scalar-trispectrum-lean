module
public import MWZ.ExchangePast
/-! Repeated forward differences of the common real switch. The order is
a free natural number, independent of the number of interaction times. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Window MWZ.Pure

def diff (e : ℝ) (F : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0, x => F x
  | n+1, x => diff e F n x - diff e F n (x+e)

variable {e x C D : ℝ} {m n : ℕ} {F G : ℝ → ℂ}

lemma diff_sub (e : ℝ) (F G : ℝ → ℂ) (m : ℕ) (x : ℝ) :
    diff e (fun y => F y - G y) m x = diff e F m x - diff e G m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [diff,diff,diff,ih,ih];ring

lemma diff_add (e : ℝ) (F G : ℝ → ℂ) (m : ℕ) (x : ℝ) :
    diff e (fun y => F y + G y) m x = diff e F m x + diff e G m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [diff,diff,diff,ih,ih];ring

lemma diff_smul (e : ℝ) (F : ℝ → ℂ) (m : ℕ) (x : ℝ) (a : ℂ) :
    diff e (fun y => a * F y) m x = a * diff e F m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [diff,diff,ih,ih,mul_sub]

lemma diff_sum {ι : Type} [Fintype ι] (e : ℝ) (F : ι → ℝ → ℂ) (m : ℕ) (x : ℝ) :
    diff e (fun y => ∑ i, F i y) m x = ∑ i, diff e (F i) m x := by
  induction m generalizing x with
  | zero => simp only [diff]
  | succ m ih => simp only [diff,ih,Finset.sum_sub_distrib]

lemma diff_int {α : Type} [MeasurableSpace α] {μ : Measure α} (f : ℝ → α → ℂ)
    (h : ∀ y, 0≤y → Integrable (f y) μ) (he : 0≤e) (m : ℕ) (hx : 0≤x) :
    Integrable (fun t => diff e (fun y => f y t) m x) μ ∧
    diff e (fun y => ∫ t, f y t ∂μ) m x = ∫ t, diff e (fun y => f y t) m x ∂μ := by
  induction m generalizing x with
  | zero => exact ⟨h x hx,rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih hx
    obtain ⟨c,d⟩ := ih (add_nonneg hx he)
    exact ⟨a.sub c, by simp only [diff,b,d,integral_sub a c]⟩

def Profile (m : ℕ) (F : ℝ → ℂ) (C : ℝ) : Prop :=
  ∃ z : ℂ, z.re ≤ 0 ∧ (∀ x : ℝ, F x = exp (x*z) * F 0) ∧ (1+‖z‖)^m * ‖F 0‖ ≤ C

lemma Profile.pos (f : Profile m F C) : 0≤C := by
  obtain ⟨z,_,_,b⟩ := f
  exact le_trans (by positivity) b

lemma Profile.mul (f : Profile m F C) (g : Profile m G D) :
    Profile m (fun y => F y * G y) (C*D) := by
  have c := f.pos
  obtain ⟨z,hz,u,v⟩ := f
  obtain ⟨w,hw,s,t⟩ := g
  refine ⟨z+w,add_nonpos hz hw,fun x => ?_,?_⟩
  · dsimp only; rw [mul_add,exp_add,u x,s x];ring
  · dsimp only; rw [norm_mul]
    apply le_trans _ (mul_le_mul v t (by positivity) c)
    rw [mul_mul_mul_comm,← mul_pow]
    have j : 1+‖z+w‖ ≤ (1+‖z‖)*(1+‖w‖) := by
      nlinarith [norm_add_le z w,mul_nonneg (norm_nonneg z) (norm_nonneg w)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) j m) (by positivity)

lemma Profile.fixed {z : ℂ} (m : ℕ) (h : ‖z‖ ≤ C) : Profile m (fun _ => z) C :=
  ⟨0,le_rfl,by simp,by simpa using h⟩

lemma Profile.mono (f : Profile m F C) (h : C ≤ D) : Profile m F D := by
  obtain ⟨z,a,b,c⟩ := f
  exact ⟨z,a,b,c.trans h⟩

lemma exp_diff (e : ℝ) (m : ℕ) (x : ℝ) {z : ℂ} (a : ∀ y : ℝ, F y = exp (y*z)*F 0) :
    diff e F m x = (1-exp (e*z))^m * F x := by
  induction m generalizing x with
  | zero => simp [diff]
  | succ m ih =>
    rw [diff,ih,ih,a (x+e),a x,ofReal_add,add_mul,exp_add,pow_succ]; ring

lemma Profile.bound_shift (he : 0≤e) (hx : 0≤x) (f : Profile m F C) :
    ‖diff e F m x‖ ≤ (2*e)^m*C := by
  obtain ⟨z,a,b,c⟩ := f
  have j := exp_gap (show ((e:ℂ)*z).re ≤ 0 by simpa using mul_nonpos_of_nonneg_of_nonpos he a)
  rw [norm_mul,norm_real,Real.norm_of_nonneg he] at j
  have k : ‖1-exp (e*z)‖ ≤ 2*e*(1+‖z‖) := by rw [norm_sub_rev]; linarith
  have le : ‖F x‖ ≤ ‖F 0‖ := by
    rw [b x,norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [norm_exp,Real.exp_le_one_iff]
    simpa using mul_nonpos_of_nonneg_of_nonpos hx a
  rw [exp_diff e m x b,norm_mul,norm_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left c (by positivity))
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) k m) le (norm_nonneg _) (by positivity)

lemma Profile.bound (he : 0≤e) (f : Profile m F C) :
    ‖diff e F m 0‖ ≤ (2*e)^m*C := f.bound_shift he le_rfl

lemma volume_bound (w : Cutoffs) (hw : -1 ≤ w.b) (hn : n ≤ 4) :
    mass w n ≤ 1/(-w.b)^12 := by
  have z := neg_pos.mpr w.hb
  have j := Spectrum.mass z n 1
  rw [neg_neg,integral_const,smul_eq_mul,one_mul,pow_succ] at j
  have t : mass w n * (-w.b)^(3*n) = 1/3^n := by
    apply mul_right_cancel₀ z.ne'
    rw [mul_assoc]
    exact j
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one z.le (by linarith : -w.b≤1) (show 3*n≤12 by omega)) (mass_nn w n)).trans
  rw [t]
  exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num : (1:ℝ)≤3)) |>.trans_eq (by norm_num)

lemma integrated {w : Cutoffs} (hw : -1 ≤ w.b) (hn : n ≤ 4) (he : 0≤e) (hx : 0≤x)
    {f : ℝ → Times n → ℂ} (hc : 0≤C)
    (a : ∀ y, 0≤y → Integrable (f y) (base (Span.past w.b) n))
    (h : ∀ t ∈ Span.region w.b n, Profile m (fun x => f x t) C) :
    ‖diff e (fun y => ∫ t, f y t ∂base (Span.past w.b) n) m x‖ ≤ C*((2*e)^m/(-w.b)^12) := by
  have := Span.total w.hb
  rw [(diff_int f a he m hx).2]
  have u : Integrable (fun _ : Times n => (2*e)^m*C) (base (Span.past w.b) n) := integrable_const _
  apply (norm_integral_le_of_norm_le u ((Span.supp w.b w.hb).mono fun t ht => (h t ht).bound_shift he hx)).trans
  rw [integral_const,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (volume_bound w hw hn) (by positivity : 0 ≤ (2*e)^m*C)).trans
  exact le_of_eq (by ring)
end MWZ.ExchangeDiff
