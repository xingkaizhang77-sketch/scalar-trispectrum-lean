module
public import MWZ.BDOrderBCGrade
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

lemma along (df : Differentiable ℂ F) (a : Bool) (u v y : ℝ) :
    (∫ t in u..v, F (pt a t y)) = prim F (pt a v y) - prim F (pt a u y) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => prim F (pt a t y)) ?_
    ((df.continuous.comp (show Continuous (fun t => pt a t y) by simp_rw [coord]; fun_prop)).intervalIntegrable u v)
  intro t _
  have j : HasDerivAt (fun t => pt a t y) 1 t := by
    simp_rw [coord]
    exact (dreal t).add_const _
  simpa using! (primitive df (pt a t y)).comp t j

lemma vertical (df : Differentiable ℂ F) (a : Bool) (x u v : ℝ) :
    (∫ t in u..v, tangent a * F (pt a x t)) = prim F (pt a x v) - prim F (pt a x u) := by
  have e : Continuous (fun t => pt a x t) := by simp_rw [coord];fun_prop
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => prim F (pt a x t)) ?_
    ((continuous_const.mul (df.continuous.comp e)).intervalIntegrable u v)
  intro t _
  have j : HasDerivAt (fun t => pt a x t) (tangent a) t := by
    simp_rw [coord]
    simpa using ((dreal t).mul_const (tangent a)).const_add (x:ℂ)
  exact ((primitive df (pt a x t)).comp t j).congr_deriv (mul_comm ..)

lemma join_bound (df : Differentiable ℂ F) {u v c : ℝ} (hu : 0≤u) (h : u≤v) (hv : v≤1)
    (j : ∀ t∈Icc u v, ‖F (pt a x t)‖ ≤ c) :
    ‖prim F (pt a x v)-prim F (pt a x u)‖ ≤ c := by
  rw [←vertical df]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=c) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le h] at ht
    rw [norm_mul,show ‖tangent a‖=1 by cases a <;> simp [tangent],one_mul]
    exact j _ ⟨ht.1.le,ht.2⟩
  exact mul_le_of_le_one_right ((norm_nonneg _).trans (j u ⟨le_rfl,h⟩))
    (by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith)

lemma absorb (C N : ℝ) {l : ℝ} (hl : 0<l) :
    ∃ K : ℝ, ∀ x : ℝ, 0≤x → C + N*x - l*Real.exp x ≤ K-x := by
  refine ⟨C+(N+1)^2/l,?_⟩
  intro x hx
  have e : x^2/4 ≤ Real.exp x := by
    have b : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
    have d := pow_le_pow_left₀ (by positivity : 0≤x/2) b 2
    rw [pow_two (Real.exp _),←Real.exp_add,add_halves] at d
    linarith
  have h := sq_nonneg ((N+1)-l*x/2)
  rw [show C+(N+1)^2/l-x = C-x+(N+1)^2/l by ring,←sub_le_iff_le_add',(le_div_iff₀ hl)]
  nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg l)]

def End (a : Bool) (F : Hol) (θ : ℝ) :=
  prim F (pt a 0 θ) + ∫ x in Ioi (0:ℝ), F (pt a x θ)
def bd (a : Bool) (F : Hol) := limUnder pos0 (End a F)
def tail (a : Bool) (F : Hol) (z : ℂ) := prim F z - bd a F

lemma flight (df : Differentiable ℂ F) {K : ℝ}
    (b : ∀ x, 0≤x → ‖F (pt a x θ)‖ ≤ Real.exp (K-x)) :
    IntegrableOn (fun t => F (pt a t θ)) (Ioi (0:ℝ)) ∧
    Tendsto (fun x => prim F (pt a x θ)) atTop (𝓝 (End a F θ)) ∧
    ∀ x, 0≤x → ‖prim F (pt a x θ)-End a F θ‖ ≤ Real.exp (K-x) := by
  have f : Continuous (fun x => F (pt a x θ)) := df.continuous.comp (by simp_rw [coord];fun_prop)
  have i : IntegrableOn (fun t => F (pt a t θ)) (Ioi (0:ℝ)) := by
    apply ((integrableOn_exp_neg_Ioi 0).const_mul (Real.exp K)).mono' f.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [sub_eq_add_neg,Real.exp_add] using b x (mem_Ioi.mp hx).le
  have z := (intervalIntegral_tendsto_integral_Ioi 0 i tendsto_id).const_add (prim F (pt a 0 θ))
  have h : Tendsto (fun x => prim F (pt a x θ)) atTop (𝓝 (End a F θ)) := by
    apply z.congr
    intro x
    simp only [id,along df,add_sub_cancel]
  refine ⟨i,h,?_⟩
  intro x hx
  rw [norm_sub_rev]
  refine le_of_tendsto ((h.sub_const _).norm) ?_
  filter_upwards [eventually_ge_atTop x] with u hu
  rw [←along df]
  have j : Continuous (fun t => Real.exp (K-t)) := by fun_prop
  have d : (∫ t in x..u, Real.exp (K-t)) = -Real.exp (K-u)-(-Real.exp (K-x)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => -Real.exp (K-t)) _ (j.intervalIntegrable _ _)
    intro t _
    simpa using! (((hasDerivAt_id' t).const_sub K).exp.neg)
  refine (intervalIntegral.norm_integral_le_of_norm_le hu (.of_forall fun t ht =>
    b t (hx.trans ht.1.le)) (j.intervalIntegrable _ _)).trans ?_
  rw [d]
  linarith [Real.exp_pos (K-u)]

def Falls (a : Bool) (F : Hol) (θ C N r : ℝ) :=
  ∀ x : ℝ, 0≤x → ∀ y∈Icc (0:ℝ) θ, ‖F (pt a x y)‖ ≤ Real.exp (C+N*x+r*Real.exp x*y)

variable {C N : ℝ}
lemma Falls.across (h : Falls a F θ C N r) (df : Differentiable ℂ F)
    (k : r<0) (j : θ≤1) (hy : 0≤y) (hy' : y≤θ) (hx : 0≤x) :
    ‖prim F (pt a x θ)-prim F (pt a x y)‖ ≤ Real.exp (C+N*x+r*Real.exp x*y) := by
  apply join_bound df hy hy' j
  intro t ht
  apply (h x hx _ ⟨hy.trans ht.1,ht.2⟩).trans
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonpos_left ht.1 (mul_nonpos_of_nonpos_of_nonneg k.le (Real.exp_pos x).le)])

lemma Falls.bound (h : Falls a F θ C N r) (k : r<0) (hy : 0<y) (hy' : y≤θ) :
    ∃ K : ℝ, ∀ x, 0≤x → ‖F (pt a x y)‖ ≤ Real.exp (K-x) := by
  obtain ⟨K,b⟩ := absorb C N (mul_pos (neg_pos.mpr k) hy)
  refine ⟨K, fun x hx => (h x hx y ⟨hy.le,hy'⟩).trans ?_⟩
  exact Real.exp_le_exp.mpr (by linarith [b x hx])

lemma Falls.same (h : Falls a F θ C N r) (df : Differentiable ℂ F)
    (k : r<0) (j : θ≤1) (hy : 0<y) (hy' : y≤θ) :
    End a F y = End a F θ := by
  obtain ⟨_,u⟩ := h.bound k hy hy'
  obtain ⟨_,t⟩ := h.bound k (hy.trans_le hy') le_rfl
  obtain ⟨D,d⟩ := absorb C N (mul_pos (neg_pos.mpr k) hy)
  have w := ((flight df t).2.1.sub (flight df u).2.1).norm
  suffices ‖End a F θ-End a F y‖=0 from (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
  refine tendsto_nhds_unique w (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ (show Tendsto (fun x => Real.exp D * Real.exp (-x)) atTop (𝓝 0) by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp D)))
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [←Real.exp_add]
  exact (h.across df k j hy.le hy' hx).trans (Real.exp_le_exp.mpr (by linarith [d x hx]))

lemma Falls.endpoint (h : Falls a F θ C N r) (df : Differentiable ℂ F)
    (k : r<0) (j : θ≤1) (p : 0<θ) : bd a F = End a F θ := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT p] with y hy
  exact (h.same df k j hy.1 hy.2.le).symm

lemma logsum {s t v : ℝ} (p : s≤v) (q : t≤v) :
    Real.exp s + Real.exp t ≤ Real.exp (v+1) := by
  apply (add_le_add (Real.exp_le_exp.mpr p) (Real.exp_le_exp.mpr q)).trans
  rw [Real.exp_add,←mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le

lemma Grade.tail_bound (h : Grade a F r) (k : r<0) :
    Grade a (tail a F) r := by
  refine ⟨fun z => (primitive h.diff z).differentiableAt.sub_const _,?_⟩
  intro d hd
  let v := min (d/2) (-r/2)
  have m : 0<v := lt_min (half_pos hd) (half_pos (neg_pos.mpr k))
  have i : r+v/2<0 := by linarith [min_le_right (d/2) (-r/2)]
  obtain ⟨φ,A,M,p,j,n,u⟩ := h.bound _ (half_pos m)
  change Falls a F φ A M (r+v/2) at u
  obtain ⟨K,t⟩ := absorb A M (mul_pos (half_pos m) p)
  obtain ⟨B,b⟩ := u.bound i p le_rfl
  let G := max A K
  refine Bound.mono (r:=r+v) ⟨φ,G+1,M,p,j,n,?_⟩ (by linarith [min_le_left (d/2) (-r/2)])
  intro x hx y hy
  have v2 : (r+v)*φ ≤ (r+v)*y := mul_le_mul_of_nonpos_left hy.2 (by linarith [min_le_right (d/2) (-r/2)])
  have w : ‖prim F (pt a x φ)-End a F φ‖ ≤ Real.exp (K-x+(r+v)*Real.exp x*y) := by
    obtain ⟨_,L,_⟩ := flight h.diff b
    rw [norm_sub_rev]
    refine le_of_tendsto ((L.sub_const _).norm) ?_
    filter_upwards [eventually_ge_atTop x] with z hz
    rw [←along h.diff]
    let T := K+(r+v)*Real.exp x*y
    have c : Continuous (fun a => Real.exp (T-a)) := by fun_prop
    have f : (∫ a in x..z, Real.exp (T-a)) = -Real.exp (T-z)-(-Real.exp (T-x)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun a => -Real.exp (T-a)) _ (c.intervalIntegrable _ _)
      intro a _
      simpa using! (((hasDerivAt_id' a).const_sub T).exp.neg)
    refine (intervalIntegral.norm_integral_le_of_norm_le hz (.of_forall fun a ha => ?_) (c.intervalIntegrable _ _)).trans ?_
    · apply (u a (hx.trans ha.1.le) φ ⟨p.le,le_rfl⟩).trans
      apply Real.exp_le_exp.mpr
      unfold T
      have t₀ : (r+v)*Real.exp a*φ ≤ (r+v)*Real.exp x*y := by
        linarith [mul_le_mul_of_nonneg_right v2 (Real.exp_pos a).le,
          mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr ha.1.le) (mul_nonpos_of_nonpos_of_nonneg (by linarith [min_le_right (d/2) (-r/2)] : r+v ≤ 0) hy.1)]
      linarith [t a (hx.trans ha.1.le)]
    rw [f]
    rw [show K-x+(r+v)*Real.exp x*y=T-x by unfold T; ring]
    linarith [Real.exp_pos (T-z)]
  rw [tail,u.endpoint h.diff i j p]
  have z := u.across h.diff i j hy.1 hy.2 hx
  rw [norm_sub_rev] at z
  apply ((norm_sub_le_norm_sub_add_norm_sub _ (prim F (pt a x φ)) _).trans (add_le_add z w)).trans
  rw [show G+1+M*x+(r+v)*Real.exp x*y=G+M*x+(r+v)*Real.exp x*y+1 by ring]
  apply logsum
  · unfold G; linarith [le_max_left A K,mul_nonneg (mul_nonneg m.le (Real.exp_pos x).le) hy.1]
  unfold G;linarith [le_max_right A K,mul_nonneg n hx]
end MWZ.BDOrderBC
