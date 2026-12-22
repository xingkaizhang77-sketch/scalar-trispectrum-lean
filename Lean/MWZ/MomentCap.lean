module
public import MWZ.MomentLight
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

variable {κ L θ A : ℝ} (ht : Allowed θ θ) (na : 0≤A) (a : Bool) (p : Model) (n : ℕ)
def bump (v : Point κ L) := 1 + κ⁻¹*(mag v.i*|v.t|)
lemma bump_pos (v : Point κ L) : 0<bump v := by
  unfold bump
  have := v.hk
  have := v.pos
  positivity
lemma bump_pace : Pace (κ:=κ) (L:=L) (fun v => (bump v:ℂ)^n) := by
  apply Pace.pow
  simpa only [bump,ofReal_add,ofReal_one,ofReal_mul] using
    (Pace.const 1).add ((Pace.const ((κ⁻¹:ℝ):ℂ)).mul (Pace.travel (κ:=κ) (L:=L)))
include na in
lemma height_pace : Pace (κ:=κ) (L:=L) (fun v => (height A v.t:ℂ)) := by
  apply ((Pace.const (A:ℂ)).mul ((Pace.const 1).add (Pace.time.pow 2))).dom
  intro v
  let t := v.t
  have n : 0 < -t := neg_pos.mpr v.neg
  have d : Ray.radiusPower (Real.log (-t)) ≤ 1+t^2 := by
    unfold Ray.radiusPower
    rcases le_total (Real.log (-t)) 0 with l|l
    · exact (Real.exp_le_one_iff.mpr (by linarith)).trans (le_add_of_nonneg_right (sq_nonneg t))
    have i : Real.exp (2*Real.log (-t)) = t^2 := by
      rw [two_mul,Real.exp_add,Real.exp_log n];ring
    exact (Real.exp_le_exp.mpr (by linarith : 3/2*Real.log (-t)≤2*Real.log (-t))).trans
      (i.le.trans (le_add_of_nonneg_left zero_le_one))
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (Pure.nn na v.t),← ofReal_pow,← ofReal_one,
    ← ofReal_add,← ofReal_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left d na

def soft (θ A : ℝ) (v : Point κ L) := budget v.w.b θ A (κ/4) v.t
def hard (θ A : ℝ) (v : Point κ L) := budget v.w.b θ A (mag v.i) v.t
include ht na
lemma soft_bound : Fall (κ:=κ) (L:=L) (fun v => (soft θ A v:ℂ)) (θ/8) := by
  refine ⟨_,height_pace na,fun v => ?_⟩
  dsimp only [soft]
  rw [norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (ok na _ _ _ _),abs_of_nonneg (Pure.nn na v.t),Pure.budget]
  apply mul_le_mul_of_nonneg_left _ (Pure.nn na v.t)
  rw [Real.exp_le_exp,Point.x]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right v.lo ht.pos.le)
    (sub_nonneg.mpr v.ht.2)]
omit ht in
lemma hard_bound : Fall (κ:=κ) (L:=L) (fun v => (hard θ A v:ℂ)) (θ/2) := by
  refine ⟨_,height_pace na,fun v => ?_⟩
  dsimp only [hard]
  rw [norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (ok na _ _ _ _),abs_of_nonneg (Pure.nn na v.t),Pure.budget,Point.x]
  exact le_of_eq (by ring_nf)

lemma cap2 (q : Bool) (x : Option Bool) :
    ∃ C : ℝ, 0≤C ∧ ∀ v : Point κ L,
    bump v^n * ‖node (ray v.w θ) a (LogPlane.pair p a 0 q v.i v.j x) v.t‖ *
      soft θ A v ≤ C := by
  obtain ⟨C,c,u⟩ := (((bump_pace (κ:=κ) (L:=L) n).left (pair_decay ht a p q x)).mul
    (soft_bound ht na)).closed (by linarith [ht.pos])
  refine ⟨C,c,fun v => ?_⟩
  simpa only [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos (bump_pos v),
    soft,abs_of_nonneg (ok na _ _ _ _),diag] using u v

lemma cap1 :
    ∃ C : ℝ, 0≤C ∧ ∀ v : Point κ L,
    bump v^n * ‖node (ray v.w θ) a (LogPlane.center p a 0 v.i) v.t‖ *
      (soft θ A v * hard θ A v) ≤ C := by
  obtain ⟨C,c,u⟩ := (((bump_pace (κ:=κ) (L:=L) n).left (mid_decay ht a p)).mul
    ((soft_bound ht na).mul (hard_bound (θ:=θ) na))).closed (by linarith [ht.pos])
  refine ⟨C,c,fun v => ?_⟩
  simpa only [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos (bump_pos v),
    soft,hard,abs_of_nonneg (ok na _ _ _ _),diag] using u v

lemma cap0 (q y : Bool) :
    ∃ C : ℝ, 0≤C ∧ ∀ v : Point κ L,
    bump v^n * ‖node (ray v.w θ) a (LogPlane.mix p a 0 q v.i y) v.t‖ *
      hard θ A v ≤ C := by
  obtain ⟨C,c,u⟩ := (((bump_pace (κ:=κ) (L:=L) n).left (mix_decay ht a p q y)).mul
    (hard_bound (θ:=θ) na)).closed (by linarith [ht.pos])
  refine ⟨C,c,fun v => ?_⟩
  simpa only [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos (bump_pos v),
    hard,abs_of_nonneg (ok na _ _ _ _),diag] using u v

end MWZ.Moment

