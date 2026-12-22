module
public import MWZ.BoundaryFlatGreen
public import MWZ.BDOrderBCBond
public import MWZ.ReturnAnchor
public import MWZ.BDOrderABlock
/-! Early surface estimates. Propagate the BD sector bound to the logarithmic derivative by integrating the homogeneous mode equation. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BoundaryFlat
open MWZ.LogPlane MWZ.Window MWZ.BDOrderA
open MWZ.Switching (trace)
set_option maxHeartbeats 900000
open MWZ.BDOrderBC MWZ.Spectrum
variable {w : Cutoffs} {p : Model} {j : Vec} {k m v θ : ℝ}

lemma most (a : Bool) : Grade a volumeZ 0 := by
  unfold volumeZ
  simpa only [one_div] using (fixed a 1).div_time 3

lemma logVel (a : Bool) (hk : 0<k) (hm : m≠0) :
    Grade a (deriv (Ray.good a k m)) 0 := by
  let G := Ray.good a k m
  have g : Grade a G 0 := (modes hk hm a).1
  let H (z : ℂ) := volumeZ z * deriv G z
  have vel (z : ℂ) : HasDerivAt (deriv G) (3*deriv G z - LogPlane.V k m z * G z) z := by
    cases a
    · exact Switching.pos_ode hk hm z
    · exact Switching.neg_ode hk hm z
  have h : Differentiable ℂ H := (most a).diff.mul g.diff.deriv
  have d : deriv H = fun z => -(volumeZ z * LogPlane.V k m z * G z) := by
    funext z
    apply HasDerivAt.deriv
    apply ((vol_der z).mul (vel z)).congr_deriv
    ring
  have V : Grade a (LogPlane.V k m) 0 := by
    have b := (etaBound a).scale k
    apply ((show Grade a (fun z => (k:ℂ)*eta z*((k:ℂ)*eta z)) 0 by simpa using b.mul b).add
      (fixed a (Δ m*(3-Δ m)))).congr
    intro z
    rw [LogPlane.V,sq]
  have r : Grade a (deriv H) 0 := by
    rw [d]
    simpa using (((most a).mul V).mul g).neg
  have n : Grade a H 0 := by
    have m' : Grade a (prim (deriv H)) 0 := by simpa using r.primitive_bound
    exact (m'.add (fixed a (H 0))).congr fun z => (primitive_affine h z).symm
  apply n.time.time.time.congr
  intro z
  have hn : eta z ≠ 0 := neg_ne_zero.mpr (exp_ne_zero z)
  dsimp [H,volumeZ,G]
  field_simp

lemma lightGrade (a y : Bool) (hj : 0<mag j) :
    Grade a (lamp a j y) (-mag j) := by
  have d := (plane_bound hj a).scale (extNorm (mag j))
  have r := (etaBound a).scale (Dyson.branchSign a)
  unfold lamp
  cases y
  · simpa only [zero_add, Bool.false_eq_true, ite_false,planeWave] using ((fixed a 1).add (r.scale (I*mag j))).mul d
  · simpa only [zero_add,ite_true,planeWave] using ((etaBound a).scale ((mag j:ℂ)^2)).mul d

lemma srcGrade (p : Model) (q y b : Bool) (hj : 0<mag j) :
    Grade b (LogPlane.mix p b 0 q j y).f (-mag j) := by
  have d : Grade b (fun z => if y then -BDOrderA.slope b j z else lamp b j false z) (-mag j) := by
    cases y
    · exact lightGrade b false hj
    · exact (lightGrade b true hj).time.neg
  have h := ((most b).scale (I*MWZ.sign b)).mul
    (((timePower b (ix (Split.freq p q))).scale (Split.srcCoef p q y)).mul d)
  simp only [zero_add] at h
  apply h.congr
  intro z
  simp only [LogPlane.mix,volumeTerm,ofReal_zero,zero_mul,exp_zero,mul_one,volumeZ]
  rw [←src]
  ring

lemma oppositeGrade (p : Model) (a b : Bool) (hj : 0<mag j) :
    Grade b (Ray.bad a (mag j) p.m) (mag j) := by
  obtain ⟨u,t⟩ := modes hj (Action.mu_pos p.principal).ne' b
  by_cases h : a=b
  · rwa [h]
  rw [show Ray.bad a = Ray.good b by cases a <;> cases b <;> first | rfl | contradiction]
  exact u.mono hj.le

lemma polyGrade (p : Model) (q a : Bool) (v : ℝ) (hj : 0<mag j) :
    Grade a (polynomial p j q a v) (-mag j + -mag j) := by
  have r := lightGrade a false hj
  have u := ((((most a).mul (timePower a (Δ v))).mul (timePower a (ix (Split.freq p q)))).mul (r.mul r))
  simp only [zero_add] at u
  exact u.congr fun z => by rw [polynomial,sq]; rfl

theorem prod_vanish {a b : Bool} {F G : Hol} {r : ℝ} (f : Grade a F r)
    (g : Grade b G 0) (k : r<0) :
    ∀ᶠ θ in pos0, Tendsto (fun x : ℝ => F (pt a x θ)*G (pt b x θ)) atTop (𝓝 0) := by
  obtain ⟨φ,C,N,pos,_,_,p₁⟩ := f.bound (-r/4) (by linarith)
  obtain ⟨ψ,D,M,pp,_,_,p₂⟩ := g.bound (-r/4) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT pos,Ioo_mem_nhdsGT pp] with θ t u
  obtain ⟨K,hK⟩ := absorb (C+D) (N+M) (mul_pos (half_pos (neg_pos.mpr k)) t.1)
  have h : Tendsto (fun x : ℝ => K-x) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (K-b)] with x hx
    linarith
  apply squeeze_zero_norm' _ (Real.tendsto_exp_atBot.comp h)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [norm_mul]
  refine (mul_le_mul (p₁ x hx _ ⟨t.1.le,t.2.le⟩) (p₂ x hx _ ⟨u.1.le,u.2.le⟩)
    (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by dsimp; linarith [hK x hx])

end MWZ.BoundaryFlat
