module
public import MWZ.ExchangeDirectWick
public import MWZ.ExchangeBoxGeometry

/-! The late subtraction of the nonderivative vertex follows the three
actual hard magnitudes. Estimate the moving integrand, including its
normalizations, on the entire time axis at fixed positive damping. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDirect
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
open Clock.Bulk.SoftRetarded
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {K : Mom} {r y z v e x q : ℝ} {X : ℝ → Mom}

private lemma basic (t : ℂ) (h : t.re = 0) :
    ‖exp (-t)*(1+t)-1‖ ≤ 3*‖t‖^2 := by
  by_cases m : ‖t‖ ≤ 1
  · exact InIn.Taylor t m
  have i := norm_sub_le (exp (-t)*(1+t)) 1
  rw [norm_mul,norm_exp,neg_re,h,neg_zero,Real.exp_zero,one_mul,norm_one] at i
  apply i.trans
  have j := norm_add_le (1:ℂ) t
  rw [norm_one] at j
  nlinarith

lemma cubic {t u w : ℂ} {A : ℝ} (a : t.re = 0) (b : u.re = 0) (c : w.re = 0)
    (i : ‖t‖ ≤ A) (j : ‖u‖ ≤ A) (k : ‖w‖ ≤ A) :
    ‖exp (-(t+u+w)) * ((1+t)*(1+u)*(1+w)) - 1‖ ≤ 30*A^2 + A^3 := by
  have y := show (t+u+w).re=0 by simp [a,b,c]
  have l := basic _ y
  have z : ‖t+u+w‖ ≤ A+A+A :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add i j)) k)
  have m := l.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) z 2) (by norm_num))
  have q : 0≤A := (norm_nonneg _).trans i
  have l' : ‖t*u + t*w + u*w + t*u*w‖ ≤ A*A+A*A+A*A+A*A*A := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · apply (norm_add_le _ _).trans
        simp only [norm_mul]
        gcongr
      · rw [norm_mul]
        gcongr
    · simp only [norm_mul]
      gcongr
  rw [show exp (-(t+u+w)) * ((1+t)*(1+u)*(1+w)) - 1 =
      (exp (-(t+u+w))*(1+(t+u+w))-1) +
        exp (-(t+u+w))*(t*u + t*w + u*w + t*u*w) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_exp,neg_re,y,neg_zero,Real.exp_zero,one_mul]
  exact (add_le_add m l').trans_eq (by ring)

def N (r y z : ℝ) := extNorm r * extNorm y * extNorm z

def product (a : Bool) (r y z x : ℝ) :=
  (Dyson.leg r a).f x * (Dyson.leg y a).f x * (Dyson.leg z a).f x

lemma moving_product {D : ℝ} (a : Bool) (d : |r| ≤ D) (d' : |y| ≤ D) (d'' : |z| ≤ D) :
    ‖product a r y z x - N r y z‖ ≤
      ‖N r y z‖ * (30 * (D * ‖x‖)^2 + (D * ‖x‖)^3) := by
  let t : Wave := fun k => I*k*(Dyson.branchSign a*x)
  have g (k : ℝ) : (t k).re = 0 := by cases a <;> simp [t,Dyson.branchSign]
  have h (k : ℝ) (b : |k| ≤ D) : ‖t k‖ ≤ D * ‖x‖ := by
    have w : ‖Dyson.branchSign a‖ = 1 := by cases a <;> simp [Dyson.branchSign]
    simp only [t,norm_mul,norm_I,w,one_mul,norm_real]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
  have j := cubic (g r) (g y) (g z) (h r d) (h y d') (h z d'')
  have eq : product a r y z x - N r y z =
      N r y z * (exp (-(t r+t y+t z)) * ((1+t r)*(1+t y)*(1+t z)) - 1) := by
    rw [neg_add,neg_add,exp_add,exp_add]
    simp only [t,N,product,Dyson.leg,Bulk.external,Bulk.light,plane]
    simp only [← mul_assoc,neg_mul]
    ring
  rw [eq,norm_mul]
  exact mul_le_mul_of_nonneg_left j (norm_nonneg _)

def terms (l e : ℝ) (T : Wave) (u : ℝ) : ℝ :=
  ‖subtracted l e (fun x => x) (fun x => x) T 0 u * Bulk.power (3/2) u‖

def origin (l e u : ℝ) : ℝ :=
  ‖subtracted l e (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 u * Bulk.power (3/2) u‖

def bound (l e C D u : ℝ) :=
  C * (origin l e u + 30 * D^2 * terms l e (fun _ => 1) u + D^3 * terms l e (fun x => x) u)

lemma integrable_bound (l C D : ℝ) (he : 0<e) :
    IntegrableOn (bound l e C D) (Iio 0) := by
  have m : linearGrowth (fun x => x) := by
    refine ⟨continuous_ofReal.continuousOn,IsBigO.of_bound 1 ?_⟩
    filter_upwards [eventually_lt_atBot 0] with t ht
    simp [ht.ne]
  have sqr : quad (fun x : ℝ => (x:ℂ)*x) := by
    apply IsBigO.of_bound 1
    filter_upwards with t
    simp only [norm_mul,norm_real,one_mul,pow_two,le_refl]
  have r : bounded (fun x => x) :=
    ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have b := (envelope l (N := 0) (by simpa only [mul_one,sub_zero] using sqr)
    he m m unit_growth).norm
  have c := (envelope l (N := 0) (by simpa only [sub_zero] using sqr.times r)
    he m m m).norm
  have a := (envelope l (N := 1) (by apply IsBigO.of_bound 0; filter_upwards with x; simp) he unit_growth unit_growth unit_growth).norm
  exact ((a.add (b.const_mul (30 * D^2))).add (c.const_mul (D^3))).const_mul C

lemma major {C D : ℝ} (a : Bool) (d : |r| ≤ D) (d' : |y| ≤ D) (d'' : |z| ≤ D)
    (n : ‖N r y z‖ ≤ C) :
    ‖three p a r y z e x * Bulk.power (3/2) x‖ ≤ bound p.l e C D x := by
  let J := InIn.damping e (-x)
  have m : ‖J * product a r y z x - N r y z‖ ≤
      C * (‖J - 1‖ + ‖J‖ * (30 * (D * ‖x‖)^2 + (D * ‖x‖)^3)) := by
    have hd : 0≤D := (abs_nonneg _).trans d
    rw [show J * product a r y z x - N r y z =
      N r y z * (J-1) + J * (product a r y z x - N r y z) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have u := mul_le_mul_of_nonneg_left (moving_product (x := x) a d d' d'') (norm_nonneg J)
    apply (add_le_add (le_refl _) u).trans
    rw [mul_left_comm ‖J‖,← mul_add]
    exact mul_le_mul_of_nonneg_right n (by positivity)
  have y₀ : ‖MWZ.sign a‖ = 1 := by cases a <;> simp [MWZ.sign]
  have j := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left m (norm_nonneg (Bulk.power (ix p.l) x))) (norm_nonneg ((x:ℂ)^4)))
    (norm_nonneg (Bulk.power (3/2) x))
  simp only [bound,origin,terms,three,subtracted,mul_one,sub_zero,
    norm_mul,norm_neg,y₀,one_mul,norm_div,norm_real]
  exact j.trans_eq (by simp only [J]; ring)

lemma weight_moves (a : Bool) (p : Model) (e x : ℝ) (k : inputs K r y z)
    (hX : Tendsto X pos0 (𝓝 K)) :
    Tendsto (fun t => three p a (mag (X t 0)) (mag (X t 1)) (mag (X t 2)) e x)
      pos0 (𝓝 (three p a r y z e x)) := by
  obtain ⟨rfl,rfl,rfl,hr,hy,hz⟩ := k
  have g := tendsto_pi_nhds.mp hX
  have l (i : ℕ) := ExchangeBox.vector_cont.continuousAt.tendsto.comp (g i)
  have n (i : ℕ) (h : 0<mag (K i)) :
      Tendsto (fun q => extNorm (mag (X q i))) pos0 (𝓝 (extNorm (mag (K i)))) := by
    apply (show ContinuousAt extNorm (mag (K i)) by unfold extNorm;fun_prop (disch := simp [h.ne'])).tendsto.comp
      (l i)
  have u (i : ℕ) (h : 0<mag (K i)) :
      Tendsto (fun q => (Dyson.leg (mag (X q i)) a).f x) pos0 (𝓝 ((Dyson.leg (mag (K i)) a).f x)) := by
    apply (show ContinuousAt (fun t => (Dyson.leg t a).f x) (mag (K i)) by
      simp only [Dyson.leg,Bulk.external,Bulk.light,plane,extNorm]
      fun_prop (disch := simp [h.ne'])).tendsto.comp (l i)
  have j := (((u 0 hr).mul (u 1 hy)).mul (u 2 hz)).const_mul (InIn.damping e (-x))
  exact (((j.sub (((n 0 hr).mul (n 1 hy)).mul (n 2 hz))).const_mul
    (Bulk.power (ix p.l) x)).div_const ((x:ℂ)^4)).const_mul (-MWZ.sign a)

lemma bounds (k : inputs K r y z) (hX : Tendsto X pos0 (𝓝 K)) :
    Tendsto (fun q => N (mag (X q 0)) (mag (X q 1)) (mag (X q 2))) pos0 (𝓝 (N r y z)) ∧
    ∃ C D : ℝ, ∀ᶠ q in pos0, inputs (X q) (mag (X q 0)) (mag (X q 1)) (mag (X q 2)) ∧
      ∀ (p : Model) (a : Bool) (e x : ℝ),
        ‖three p a (mag (X q 0)) (mag (X q 1)) (mag (X q 2)) e x * Bulk.power (3/2) x‖ ≤
          bound p.l e C D x := by
  obtain ⟨rfl,rfl,rfl,hr,hy,hz⟩ := k
  have g := tendsto_pi_nhds.mp hX
  have l (i : ℕ) : Tendsto (fun t => mag (X t i)) pos0 (𝓝 (mag (K i))) :=
    ExchangeBox.vector_cont.continuousAt.tendsto.comp (g i)
  have n (i : ℕ) (h : 0<mag (K i)) :
      Tendsto (fun q => extNorm (mag (X q i))) pos0 (𝓝 (extNorm (mag (K i)))) := by
    apply (show ContinuousAt extNorm (mag (K i)) by unfold extNorm;fun_prop (disch := simp [h.ne'])).tendsto.comp
      (l i)
  have t := ((n 0 hr).mul (n 1 hy)).mul (n 2 hz)
  have m := ((l 0).abs.add (l 1).abs).add (l 2).abs
  refine ⟨t,‖N (mag (K 0)) (mag (K 1)) (mag (K 2))‖+1,
    |mag (K 0)| + |mag (K 1)| + |mag (K 2)| + 1,?_⟩
  filter_upwards [(l 0).eventually (lt_mem_nhds hr),(l 1).eventually (lt_mem_nhds hy),
    (l 2).eventually (lt_mem_nhds hz),m.eventually (gt_mem_nhds (lt_add_one _)),
    t.norm.eventually (gt_mem_nhds (lt_add_one _))] with q i j h d b
  refine ⟨⟨rfl,rfl,rfl,i,j,h⟩,fun p a e x => major a ?_ ?_ ?_ b.le⟩
  all_goals linarith [abs_nonneg (mag (X q 0)),abs_nonneg (mag (X q 1)),abs_nonneg (mag (X q 2))]

variable (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (he : 0<e)
include hp ha

lemma center_uniform (a : Bool) :
    ∃ A : ℝ, 0≤A ∧ ∀ x : ℝ, x<0 → ∀ q : ℝ, 0<q →
      ‖centered p a x q‖ ≤ A * ‖Bulk.power (3/2) x‖ := by
  obtain ⟨C,h⟩ := gap_bound p.l p.m p.c (hp.growth a) (hp.asymptote a)
  refine ⟨‖Triad.factor p p.m‖ + ‖Triad.factor p (-p.m)‖ + max C 0,by positivity,?_⟩
  intro t ht q hq
  have w (v : ℝ) : ‖Bulk.power (Δ v) t‖=‖Bulk.power (3/2) t‖ := by
    rw [Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht),
      norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht)]; simp [Δ,ix]
  rw [resolve hp ha rfl a ht hq,softError_eq _ _ _ _ hq ht]
  apply (norm_add_le _ _).trans
  rw [add_mul,add_mul]
  apply add_le_add
  · apply (norm_add_le _ _).trans
    simp only [norm_mul,show ∀ t, ‖tone t q‖ = 1 from fun t => amp_unit t hq,one_mul,w,le_refl]
  · rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((h _ (mul_neg_of_pos_of_neg hq ht)).trans
      (le_max_left _ _)) (norm_nonneg _)

def moving (p : Model) (X : ℝ → Mom) (a : Bool) (e q x : ℝ) :=
  three p a (mag (X q 0)) (mag (X q 1)) (mag (X q 2)) e x * centered p a x q

include he
theorem moving_err (k : inputs K r y z) (hX : Tendsto X pos0 (𝓝 K)) (a : Bool) :
    Tendsto (fun q => (∫ t in Iio (0:ℝ), moving p X a e q t) -
      (∫ t in Iio (0:ℝ), moving p (fun _ => K) a e q t)) pos0 (𝓝 0) := by
  obtain ⟨A,hA,U⟩ := center_uniform hp ha a
  obtain ⟨C,D,d⟩ := (bounds k hX).2
  obtain ⟨B,F,f⟩ := (bounds k (X := fun _ => K) tendsto_const_nhds).2
  let gap := fun q t => moving p X a e q t - moving p (fun _ => K) a e q t
  have i (Y : ℝ → Mom) (q : ℝ) (hq : 0<q) :
      IntegrableOn (moving p Y a e q) (Iio 0) := (directB hp ha rfl a he).1 q hq
  have y₀ := (integrable_bound p.l C D he).add (integrable_bound p.l B F he)
  have fin : Tendsto (fun q => ∫ t in Iio (0:ℝ), gap q t)
      pos0 (𝓝 (∫ _ in Iio (0:ℝ), (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (y₀.const_mul A) ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact ((i X q hq).sub (i (fun _ => K) q hq)).aestronglyMeasurable
    · filter_upwards [d,f,self_mem_nhdsWithin] with q b c hq
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      simp only [gap,Pi.add_apply,mul_add]
      apply (norm_sub_le _ _).trans
      apply add_le_add
      · rw [moving,norm_mul]
        refine (mul_le_mul_of_nonneg_left (U _ ht q hq) (norm_nonneg _)).trans ?_
        rw [mul_left_comm,← norm_mul]
        exact mul_le_mul_of_nonneg_left (b.2 p a e t) hA
      · rw [moving,norm_mul]
        refine (mul_le_mul_of_nonneg_left (U _ ht q hq) (norm_nonneg _)).trans ?_
        rw [mul_left_comm,← norm_mul]
        exact mul_le_mul_of_nonneg_left (c.2 p a e t) hA
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have j := (weight_moves a p e t k hX).sub_const (three p a r y z e t)
    rw [sub_self] at j
    have b := j.norm.mul_const (A * ‖Bulk.power (3/2) t‖)
    rw [norm_zero,zero_mul] at b
    apply squeeze_zero_norm' _ b
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [show gap q t =
      (three p a (mag (X q 0)) (mag (X q 1)) (mag (X q 2)) e t - three p a r y z e t) *
       centered p a t q by simp only [gap,moving,k.1,k.2.1,k.2.2.1,sub_mul],norm_mul]
    exact mul_le_mul_of_nonneg_left (U t ht q hq) (norm_nonneg _)
  rw [integral_zero] at fin
  apply fin.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact integral_sub (i X q hq) (i (fun _ => K) q hq)

include h in
theorem replace (k : inputs K r y z) (hX : Tendsto X pos0 (𝓝 K)) :
    (∀ᶠ q in pos0, IntegrableOn (regulated p (f 0) (X q) e q) (Iio 0)) ∧
    Tendsto (fun q => measured p (f 0) X e q - measured p (f 0) (fun _ => K) e q)
      pos0 (𝓝 0) := by
  have entry (Y : ℝ → Mom) (j : Tendsto Y pos0 (𝓝 K)) :
      ∀ᶠ q in pos0, IntegrableOn (regulated p (f 0) (Y q) e q) (Iio 0) ∧
      measured p (f 0) Y e q = (∫ t in Iio (0:ℝ), moving p Y false e q t) +
                                (∫ t in Iio (0:ℝ), moving p Y true e q t) := by
    obtain ⟨C,D,d⟩ := (bounds k j).2
    filter_upwards [d,self_mem_nhdsWithin] with q b hq
    have i (a : Bool) : IntegrableOn (moving p Y a e q) (Iio 0) := (directB hp ha rfl a he).1 q hq
    have l : regulated p (f 0) (Y q) e q =ᵐ[volume.restrict (Iio 0)]
        fun t => moving p Y false e q t + moving p Y true e q t := by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      exact regulated_eq h hp ha b.1 ht hq
    refine ⟨((i false).add (i true)).congr l.symm,?_⟩
    rw [measured,integral_congr_ae l,integral_add (i false) (i true)]
  have m := (moving_err hp ha he k hX false).add (moving_err hp ha he k hX true)
  rw [add_zero] at m
  refine ⟨(entry X hX).mono fun _ z => z.1,m.congr' ?_⟩
  filter_upwards [entry X hX,entry _ tendsto_const_nhds] with q c d
  rw [c.2,d.2]
  ring
end MWZ.ExchangeDirect
