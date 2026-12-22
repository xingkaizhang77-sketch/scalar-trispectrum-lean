module
public import MWZ.BDOrderBCArc
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

variable {k t : ℝ} {p : Model}

def weight (U F : Hol) (z : ℂ) := U z*F z/(eta z)^4
lemma Lift.density {V W : Wave} (f : Lift a r V F) (g : Lift a s W G) :
    Lift a (r+s) (InIn.density V W) (weight F G) := (f.mul g).div_time 4

lemma simple_phase (a : Bool) (l x : ℝ) (hy : y∈Icc (0:ℝ) 1) :
    ‖exp (ix (-l)*pt a x y)‖ ≤ Real.exp |l| := by
  rw [norm_exp,Real.exp_le_exp]
  have q := mul_le_of_le_one_right (abs_nonneg l) (by rw [abs_of_nonneg hy.1];exact hy.2 : |y|≤1)
  rw [← abs_mul] at q
  cases a <;> simp [coord,tangent,ix,mul_re] <;> linarith [(abs_le.mp q).1,(abs_le.mp q).2]

lemma plane_tight (a : Bool) (hk : 0<k) (x : ℝ) (hy : y∈Icc (0:ℝ) 1) :
    ‖planeWave a k (pt a x y)‖ ≤ Real.exp (-(k/2)*Real.exp x*y) := by
  have h : y/2 ≤ Real.sin y := by linarith [hy.1,(Pure.trig hy.1 hy.2).1]
  have b := mul_le_mul_of_nonneg_left h (show 0≤k*Real.exp x by positivity)
  rw [planeWave,norm_exp,Real.exp_le_exp]
  cases a <;> simp [pt,Ray.onRay,Ray.point,eta,Dyson.branchSign,mul_re,exp_im] <;> linarith

lemma soft_sharp (p : Model) (a : Bool) (hk : 0<k) {U : Hol} {V : Wave}
    (l : Lift a 0 V U) (n : ∀ z, ‖U z‖ = ‖small p a k z‖) :
    Tendsto (fun x : ℝ => prim (vol (weight U (soft p k a))) x)
      atTop (𝓝 (bd a (vol (weight U (soft p k a))))) := by
  have hm : p.m≠0 := (Action.mu_pos p.principal).ne'
  obtain ⟨A,hA,m⟩ := Ray.uniform hm
  let C := ‖mixA k‖ + ‖mixB k a‖ + ‖mixD p k‖
  refine arcFinish ((l.density (soft_lift p a hk)).grade.time.diff)
    (show 0 ≤ A * Real.exp |p.l| * C by unfold C;positivity) (half_pos hk)
    (lt_min one_pos (half_pos Real.pi_pos)) (min_le_left _ _) ?_
  intro x hx y hy
  have b := (Ray.modes hk hm (m hk) a x hy.1 (hy.2.trans (min_le_left _ _))
    (hy.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)))).1
  have u : ‖U (pt a x y)‖ ≤ A*Real.exp (3/2*x) := by
    rw [n]
    cases a <;> simpa [small,pt,Ray.good,Ray.radiusPower] using b
  have j : y∈Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans (min_le_left _ _)⟩
  have e : ‖eta (pt a x y)‖ = Real.exp x := by rw [eta,norm_neg,norm_exp,pt_re]
  simp only [vol,weight,soft,norm_mul,norm_div,norm_pow,e]
  have v := mul_le_mul (simple_phase a p.l x j) (polyNorm (mixA k) (mixB k a) (mixD p k) a hx y)
    (norm_nonneg _) (Real.exp_pos _).le
  have c := mul_le_mul u (mul_le_mul v (plane_tight a hk x j) (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right c
    (pow_nonneg (Real.exp_pos _).le 4)) (Real.exp_pos x).le).trans
  have j : Real.exp (x/2-k/2*Real.exp x*y) = Real.exp x *
      (Real.exp (3/2*x) * (Real.exp x ^ 2 * Real.exp (-(k/2)*Real.exp x*y)) /
        Real.exp x ^ 4) := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_sub,←Real.exp_add]
    congr 1
    push_cast
    ring
  rw [j]
  unfold C
  exact le_of_eq (by ring)

end MWZ.BDOrderBC
