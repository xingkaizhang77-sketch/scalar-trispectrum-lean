module
public import MWZ.RayLight
public import MWZ.OrdersDirect
public import MWZ.GeneralBEndpoints
public import MWZ.OrdersInner
public import Mathlib.Analysis.Complex.HasPrimitives

/-! Exponential type of log-time continuations in the two BD sectors.
The radial logarithm x≥0 means |η|≥1. Every loss in type can be
made arbitrarily small by narrowing the *fixed*, positive sector. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum

abbrev Hol := ℂ → ℂ
def pt (a : Bool) (x y : ℝ) := Ray.onRay a x y
def tangent (a : Bool) : ℂ := if a then -I else I
lemma coord (a : Bool) (x y : ℝ) : pt a x y = (x:ℂ) + y*tangent a := by
  cases a <;> simp [pt,Ray.onRay,Ray.point,tangent]

lemma pt_re (a : Bool) (x y : ℝ) : (pt a x y).re=x := by
  cases a <;> simp [coord,tangent]

lemma pt_zero (a : Bool) (x : ℝ) : pt a x 0 = x := by simp [coord]

def Bound (a : Bool) (F : Hol) (r : ℝ) : Prop :=
  ∃ θ C N : ℝ, 0<θ ∧ θ≤1 ∧ 0≤N ∧ ∀ x : ℝ, 0≤x → ∀ y ∈ Icc (0:ℝ) θ,
    ‖F (pt a x y)‖ ≤ Real.exp (C + N*x + r*Real.exp x*y)

structure Grade (a : Bool) (F : Hol) (r : ℝ) : Prop where
  diff : Differentiable ℂ F
  bound : ∀ d : ℝ, 0<d → Bound a F (r+d)

variable {a : Bool} {F G : Hol} {r s : ℝ}

lemma Bound.mono (h : Bound a F r) (q : r≤s) : Bound a F s := by
  obtain ⟨θ,C,N,hθ,j,n,u⟩ := h
  refine ⟨θ,C,N,hθ,j,n,fun x hx y hy => (u x hx y hy).trans (Real.exp_le_exp.mpr ?_)⟩
  gcongr
  exact hy.1

lemma Grade.mono (h : Grade a F r) (q : r≤s) : Grade a F s :=
  ⟨h.diff, fun d hd => (h.bound d hd).mono (by gcongr)⟩

lemma Grade.congr (h : Grade a F r) (e : ∀ z, F z=G z) : Grade a G r := funext e ▸ h

lemma Grade.mul (f : Grade a F r) (g : Grade a G s) :
    Grade a (fun z => F z * G z) (r+s) := by
  refine ⟨f.diff.mul g.diff,?_⟩
  intro d hd
  obtain ⟨θ,C,N,hθ,j,n,u⟩ := f.bound _ (half_pos hd)
  obtain ⟨φ,D,M,hφ,_,m,v⟩ := g.bound _ (half_pos hd)
  refine ⟨min θ φ,C+D,N+M,lt_min hθ hφ,(min_le_left _ _).trans j,add_nonneg n m,?_⟩
  intro x hx y hy
  rw [norm_mul]
  obtain ⟨h1,h2⟩ := le_min_iff.mp hy.2
  apply (mul_le_mul (u x hx y ⟨hy.1,h1⟩) (v x hx y ⟨hy.1,h2⟩) (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  exact le_of_eq (by ring_nf)

lemma Grade.add (f : Grade a F r) (g : Grade a G r) :
    Grade a (fun z => F z + G z) r := by
  refine ⟨f.diff.add g.diff,?_⟩
  intro d hd
  obtain ⟨θ,C,N,hθ,j,n,u⟩ := f.bound _ hd
  obtain ⟨φ,D,M,hφ,_,m,v⟩ := g.bound _ hd
  refine ⟨min θ φ,max C D+1,N+M,lt_min hθ hφ,(min_le_left _ _).trans j,add_nonneg n m,?_⟩
  intro x hx y hy
  obtain ⟨h1,h2⟩ := le_min_iff.mp hy.2
  apply ((norm_add_le _ _).trans (add_le_add (u x hx y ⟨hy.1,h1⟩) (v x hx y ⟨hy.1,h2⟩))).trans
  let t := max C D + (N+M)*x + (r+d)*Real.exp x*y
  apply le_trans (b := Real.exp t + Real.exp t)
  · apply add_le_add
    · unfold t
      gcongr <;> first | exact le_max_left _ _ | linarith
    · unfold t
      gcongr <;> first | exact le_max_right _ _ | linarith
  rw [show max C D+1+(N+M)*x+(r+d)*Real.exp x*y=t+1 by unfold t;ring,Real.exp_add t 1,← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le

lemma basic (a : Bool) (hf : Differentiable ℂ F)
    (j : ∀ x : ℝ, 0≤x → ∀ y ∈ Icc (0:ℝ) 1, ‖F (pt a x y)‖ ≤ Real.exp (s+|s| *x)) :
    Grade a F 0 := by
  refine ⟨hf, fun _ h => Bound.mono (r:=0) ⟨1,s,|s|,one_pos,le_rfl,abs_nonneg _,?_⟩ (by linarith)⟩
  simpa using j

lemma fixed (a : Bool) (c : ℂ) : Grade a (fun _ => c) 0 := by
  apply basic (s:=‖c‖) a (differentiable_const _)
  intro x hx _ _
  linarith [Real.add_one_le_exp (‖c‖+|‖c‖| *x),mul_nonneg (abs_nonneg ‖c‖) hx]

lemma Grade.scale (f : Grade a F r) (c : ℂ) : Grade a (fun z => c*F z) r := by
  simpa only [zero_add] using (fixed a c).mul f

lemma Grade.neg (f : Grade a F r) : Grade a (fun z => -F z) r := by
  simpa using f.scale (-1)

lemma Grade.sub (f : Grade a F r) (g : Grade a G r) : Grade a (fun z => F z-G z) r := by
  simpa only [sub_eq_add_neg] using f.add g.neg

lemma timePower (a : Bool) (s : ℂ) : Grade a (fun z => exp (s*z)) 0 := by
  apply basic (s:=|s.re|+|s.im|) a (by fun_prop)
  intro x hx y hy
  rw [norm_exp,Real.exp_le_exp,mul_re,pt_re,abs_of_nonneg (by positivity : 0≤|s.re|+|s.im|)]
  have j : |(pt a x y).im|≤1 := by
    cases a <;> simpa [coord,tangent,abs_of_nonneg hy.1] using hy.2
  have m := mul_le_of_le_one_right (abs_nonneg s.im) j
  rw [← abs_mul] at m
  linarith [(abs_le.mp m).1,mul_le_mul_of_nonneg_right (le_abs_self s.re) hx,
    mul_nonneg (abs_nonneg s.im) hx,abs_nonneg s.re]

lemma etaBound (a : Bool) : Grade a eta 0 := by
  unfold eta; simpa only [one_mul] using (timePower a 1).neg

lemma Grade.div_time (f : Grade a F r) (n : ℕ) :
    Grade a (fun z => F z/(eta z)^n) r := by
  have u : Grade a (fun z => F z * ((-1:ℂ)^n*exp (-↑n*z))) r := by
    simpa only [add_zero] using f.mul ((timePower a (-↑n)).scale ((-1:ℂ)^n))
  apply u.congr
  intro z
  rw [eta,neg_mul,exp_neg,exp_nat_mul,div_eq_mul_inv,
    show -exp z = (-1:ℂ)*exp z by ring,mul_pow,mul_inv,← inv_pow (-1:ℂ),inv_neg,inv_one]

lemma Grade.time (f : Grade a F r) : Grade a (fun z => eta z * F z) r := by
  simpa only [zero_add] using (etaBound a).mul f

lemma modes {k m : ℝ} (hk : 0<k) (hm : m≠0) (a : Bool) :
    Grade a (Ray.good a k m) 0 ∧ Grade a (Ray.bad a k m) k := by
  obtain ⟨A,_,e⟩ := Ray.uniform hm
  have i : Differentiable ℂ (Ray.good a k m) ∧ Differentiable ℂ (Ray.bad a k m) := by
    cases a <;> simp [Ray.good,Ray.bad,neg_diff,pos_diff]
  have j {R : Hol} {d : ℝ} (k : ∀ x y, y∈Icc (0:ℝ) (min 1 (Real.pi/2)) →
      ‖R (pt a x y)‖ ≤ A * Ray.radiusPower x * Real.exp (d*(Real.exp x*y))) :
      Bound a R d := by
    refine ⟨min 1 (Real.pi/2),A,3/2,lt_min one_pos (half_pos Real.pi_pos),min_le_left _ _,by norm_num,?_⟩
    intro x _ y hy
    apply (k x y hy).trans
    rw [Real.exp_add,Real.exp_add,mul_assoc d]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp A]) (Real.exp_pos _).le) (Real.exp_pos _).le
  have h (x y) (hy : y∈Icc (0:ℝ) (min 1 (Real.pi/2))) :=
    Ray.modes hk hm (e hk) a x hy.1 (hy.2.trans (min_le_left _ _)) (hy.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)))
  refine ⟨⟨i.1,fun _ d => Bound.mono (r:=0) (j ?_) (by linarith)⟩,
    ⟨i.2,fun _ d => Bound.mono (r:=k) (j ?_) (by linarith)⟩⟩
  · simpa [pt] using fun x y hy => (h x y hy).1
  exact fun x y hy => (h x y hy).2

def planeWave (a : Bool) (k : ℝ) (z : ℂ) := exp (-I*k*Dyson.branchSign a*eta z)

lemma plane_bound {k : ℝ} (hk : 0<k) (a : Bool) :
    Grade a (planeWave a k) (-k) := by
  refine ⟨by unfold planeWave eta;fun_prop,?_⟩
  intro d hd
  let θ := min (d/k) 1
  refine ⟨θ,0,0,by unfold θ; positivity,min_le_right _ _,le_rfl,?_⟩
  intro x _ y hy
  have l := hy.1
  have u := hy.2.trans (min_le_right _ _)
  have v := (le_div_iff₀ hk).mp (hy.2.trans (min_le_left _ _))
  have z := (abs_le.mp (Real.sin_bound (show |y| ≤ 1 by rwa [abs_of_nonneg l]))).1
  rw [abs_of_nonneg l] at z
  have j : y-y^2 ≤ Real.sin y := by
    nlinarith [pow_le_pow_of_le_one l u (show 2≤3 by decide),pow_le_pow_of_le_one l u (show 2≤5 by decide)]
  have h : -(k*Real.sin y) ≤ (-k+d)*y := by
    nlinarith [mul_le_mul_of_nonneg_right j hk.le,mul_le_mul_of_nonneg_right v l]
  rw [planeWave,norm_exp,Real.exp_le_exp]
  cases a <;> simp [pt,Ray.onRay,Ray.point,eta,Dyson.branchSign,mul_re,exp_im] <;>
    linarith [mul_le_mul_of_nonneg_right h (Real.exp_pos x).le]
end MWZ.BDOrderBC
