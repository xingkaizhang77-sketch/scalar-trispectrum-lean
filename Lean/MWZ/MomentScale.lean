module
public import MWZ.RayEffects
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

/-- The frequency and the late endpoint can vary together.
The bounds use a fixed lower frequency and an upper bound on their product. -/
structure Point (κ L : ℝ) where
  w : Cutoffs
  t : ℝ
  i : Vec
  j : Vec
  ht : t ∈ Icc w.a w.b
  hk : 0 < κ
  lo : κ ≤ mag i
  eq : mag j = mag i
  hi : mag i * (-w.b) ≤ L

variable {κ L : ℝ}
namespace Point
def x (v : Point κ L) := mag v.i*(v.w.b-v.t)
lemma pos (v : Point κ L) : 0<mag v.i := v.hk.trans_le v.lo
lemma neg (v : Point κ L) : v.t<0 := v.ht.2.trans_lt v.w.hb
lemma nn (v : Point κ L) : 0≤v.x := mul_nonneg v.pos.le (sub_nonneg.mpr v.ht.2)
lemma radius (v : Point κ L) : mag v.i*|v.t| ≤ L+v.x := by
  rw [abs_of_neg v.neg,x]; linarith [v.hi]
end Point

/-- Subexponential growth uniform in the allowed momenta and endpoints. -/
def Pace (f : Point κ L → ℂ) : Prop :=
  ∀ d : ℝ, 0<d → ∃ C : ℝ, 0≤C ∧ ∀ v, ‖f v‖ ≤ C * Real.exp (d*v.x)

variable {f g : Point κ L → ℂ}
namespace Pace
lemma flat {C : ℝ} (n : 0≤C) (b : ∀ v, ‖f v‖≤C) : Pace f := by
  intro d hd
  exact ⟨C,n,fun v => (b v).trans (le_mul_of_one_le_right n
    (Real.one_le_exp_iff.mpr (mul_nonneg hd.le v.nn)))⟩
lemma const (c : ℂ) : Pace (κ:=κ) (L:=L) (fun _ => c) :=
  flat (norm_nonneg _) (fun _ => le_rfl)
lemma add (hf : Pace f) (hg : Pace g) : Pace (fun v => f v+g v) := by
  intro d hd
  obtain ⟨C,a,x⟩ := hf d hd
  obtain ⟨D,b,y⟩ := hg d hd
  exact ⟨C+D,by positivity,fun v => (norm_add_le _ _).trans
    (by rw [add_mul];exact add_le_add (x v) (y v))⟩
lemma mul (hf : Pace f) (hg : Pace g) : Pace (fun v => f v*g v) := by
  intro d hd
  obtain ⟨C,a,x⟩ := hf _ (half_pos hd)
  obtain ⟨D,b,y⟩ := hg _ (half_pos hd)
  refine ⟨C*D,by positivity,fun v => ?_⟩
  rw [norm_mul]
  apply (mul_le_mul (x v) (y v) (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.exp_add,← add_mul,add_halves]
lemma dom (hf : Pace f) (b : ∀ v, ‖g v‖≤‖f v‖) : Pace g := by
  intro d hd
  obtain ⟨C,n,u⟩ := hf d hd
  exact ⟨C,n,fun v => (b v).trans (u v)⟩
lemma pow (hf : Pace f) (n : ℕ) : Pace (fun v => f v^n) := by
  induction n with
  | zero => simpa using (const (κ:=κ) (L:=L) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf
lemma neg (hf : Pace f) : Pace (fun v => -f v) :=
  hf.dom (by simp)
lemma travel : Pace (κ:=κ) (L:=L) (fun v => (↑(mag v.i*|v.t|):ℂ)) := by
  intro d hd
  refine ⟨Real.exp (d*L)/d, by positivity,fun v => ?_⟩
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg v.pos.le (abs_nonneg _)),
    div_mul_eq_mul_div,← Real.exp_add,le_div_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left v.radius hd.le, Real.add_one_le_exp (d*L+d*v.x)]
lemma time : Pace (κ:=κ) (L:=L) (fun v => (v.t:ℂ)) := by
  apply ((const (↑κ:ℂ)⁻¹).mul travel).dom
  intro v
  rw [norm_mul,norm_inv,norm_real,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos v.hk,abs_of_nonneg (mul_nonneg v.pos.le (abs_nonneg _)),
    le_inv_mul_iff₀ v.hk]
  exact mul_le_mul_of_nonneg_right v.lo (abs_nonneg _)
end Pace

end MWZ.Moment

