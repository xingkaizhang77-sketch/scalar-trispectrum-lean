module
public import MWZ.ExchangeDirectMove
public import MWZ.ExchangeArmWick
public import MWZ.ExchangeSqueezedPathGeometry
/-! Appendix C. The nondifferentiated cubic vertex. The two SK
terms are combined before sending the late cutoff to zero. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeArm
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach MWZ.ExchangeDirect
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {i j : Vec} {R q x e v : ℝ} (h : EOM p g pot f u) (hp : Physical p P)
  (ha : p.α ≠ 0)

def normC (i j : Vec) := extNorm (mag i) * extNorm (mag j)

def raw (p : Model) (B : ℂ) (i j : Vec) (e q x : ℝ) :=
  InIn.damping e (-x) * (-1/(x:ℂ))^4 * ((p.Λ:ℂ)^2/(I*p.α)) *
    (wickT p B i j none false ![x] q + wickT p B i j none true ![x] q)

include ha in
theorem line (hi : 0<mag i) (hj : 0<mag j) (a : Bool) (hx : x<0) :
    ((p.Λ:ℂ)^2/(I*p.α)) * Split.direct p i j true none ![a] ![x] =
     -MWZ.sign a * Bulk.power (ix p.l) x *
       ((Dyson.leg (mag i) a).f x * (Dyson.leg (mag j) a).f x) := by
  have m := ofReal_ne_zero.mpr ha
  have l := ofReal_ne_zero.mpr p.scale_pos.ne'
  simp [Split.direct,ins,Window.factor,Window.charge,timeFlag,Attach.light _ hi,
    Attach.light _ hj,Link.phase_eq _ _ hx]
  field_simp

def moment (p : Model) (r y : ℝ) (a : Bool) (e q x : ℝ) :=
  two p a r y e x * centered p a x q

include h hp ha in
lemma raw_eq (hi : 0<mag i) (hj : 0<mag j) (hx : x<0) (hq : 0<q) :
    raw p (f 0) i j e q x + normC i j * ExchangeReference.ref p q x =
    moment p (mag i) (mag j) false e q x + moment p (mag i) (mag j) true e q x := by
  have z : (![x] : Times 1) 0 < 0 := hx
  rw [raw,t_eq h hp _ _ _ _ _ z hq,t_eq h hp _ _ _ _ _ z hq,
    mul_assoc _ ((p.Λ:ℂ)^2/(I*p.α)),mul_add ((p.Λ:ℂ)^2/(I*p.α)),
    ← mul_assoc ((p.Λ:ℂ)^2/(I*p.α)),← mul_assoc ((p.Λ:ℂ)^2/(I*p.α)),
    line ha hi hj _ hx,line ha hi hj _ hx]
  simp only [normC,moment,two,subtracted,ExchangeReference.ref,
    ExchangeReference.both,MWZ.sign,ite_true,Bool.false_eq_true,ite_false,Matrix.cons_val_zero]
  ring

variable {r y : ℝ}
def product₂ (a : Bool) (r y x : ℝ) := (Dyson.leg r a).f x * (Dyson.leg y a).f x
def norm₂ (r y : ℝ) := extNorm r * extNorm y

lemma leg_pair {D : ℝ} (a : Bool) (d : |r| ≤ D) (d' : |y| ≤ D) :
    ‖product₂ a r y x - norm₂ r y‖ ≤
      ‖norm₂ r y‖ * (30 * (D * ‖x‖)^2 + (D * ‖x‖)^3) := by
  let t : Wave := fun k => I*k*(Dyson.branchSign a*x)
  have g (k : ℝ) : (t k).re = 0 := by cases a <;> simp [t,Dyson.branchSign]
  have h (k : ℝ) (b : |k| ≤ D) : ‖t k‖ ≤ D * ‖x‖ := by
    have w : ‖Dyson.branchSign a‖ = 1 := by cases a <;> simp [Dyson.branchSign]
    simp only [t,norm_mul,norm_I,w,one_mul,norm_real]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
  have j := cubic (g r) (g y) (show (0:ℂ).re = 0 from rfl) (h r d) (h y d') (by rw [norm_zero]; exact mul_nonneg ((abs_nonneg _).trans d) (norm_nonneg _))
  simp only [add_zero,mul_one] at j
  have eq : product₂ a r y x - norm₂ r y =
      norm₂ r y * (exp (-(t r+t y)) * ((1+t r)*(1+t y)) - 1) := by
    rw [neg_add,exp_add]
    simp only [t,norm₂,product₂,Dyson.leg,Bulk.external,Bulk.light,plane]
    simp only [← mul_assoc,neg_mul]
    ring
  rw [eq,norm_mul]
  exact mul_le_mul_of_nonneg_left j (norm_nonneg _)

lemma twoBound {C D : ℝ} (a : Bool) (d : |r| ≤ D) (d' : |y| ≤ D)
    (n : ‖norm₂ r y‖ ≤ C) :
    ‖two p a r y e x * Bulk.power (3/2) x‖ ≤ bound p.l e C D x := by
  let J := InIn.damping e (-x)
  have m : ‖J * product₂ a r y x - norm₂ r y‖ ≤
      C * (‖J - 1‖ + ‖J‖ * (30 * (D * ‖x‖)^2 + (D * ‖x‖)^3)) := by
    have hd : 0≤D := (abs_nonneg _).trans d
    rw [show J * product₂ a r y x - norm₂ r y =
      norm₂ r y * (J-1) + J * (product₂ a r y x - norm₂ r y) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have u := mul_le_mul_of_nonneg_left (leg_pair (x := x) a d d') (norm_nonneg J)
    apply (add_le_add (le_refl _) u).trans
    rw [mul_left_comm ‖J‖,← mul_add]
    exact mul_le_mul_of_nonneg_right n (by positivity)
  have y₀ : ‖MWZ.sign a‖ = 1 := by cases a <;> simp [MWZ.sign]
  have j := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left m (norm_nonneg (Bulk.power (ix p.l) x))) (norm_nonneg ((x:ℂ)^4)))
    (norm_nonneg (Bulk.power (3/2) x))
  simp only [bound,origin,terms,two,subtracted,mul_one,sub_zero,
    norm_mul,norm_neg,y₀,one_mul,norm_div,norm_real]
  exact j.trans_eq (by simp only [J]; ring)


variable {X Y : Wave} {r₁ y₁ : ℝ → ℝ} (hR : 0<R)
variable (h₁ : Tendsto r₁ pos0 (𝓝 R)) (h₂ : Tendsto y₁ pos0 (𝓝 R))
include hR h₁ h₂

lemma weight_moves (a : Bool) (p : Model) (e x : ℝ) :
    Tendsto (fun t => two p a (r₁ t) (y₁ t) e x)
      pos0 (𝓝 (two p a R R e x)) := by
  have c : ContinuousAt extNorm R := by
    unfold extNorm
    fun_prop (disch := simp [hR.ne'])
  have d : ContinuousAt (fun t => (Dyson.leg t a).f x) R := by
    simp only [Dyson.leg,Bulk.external,Bulk.light,plane,extNorm]
    fun_prop (disch := simp [hR.ne'])
  have j := (((d.tendsto.comp h₁).mul (d.tendsto.comp h₂)).mul_const 1).const_mul (InIn.damping e (-x))
  exact (((j.sub ((c.tendsto.comp h₁).mul (c.tendsto.comp h₂))).const_mul
    (Bulk.power (ix p.l) x)).div_const ((x:ℂ)^4)).const_mul (-MWZ.sign a)

lemma bounds :
    Tendsto (fun q => norm₂ (r₁ q) (y₁ q)) pos0 (𝓝 (norm₂ R R)) ∧
    ∃ C D : ℝ, ∀ᶠ q in pos0, 0<r₁ q ∧ 0<y₁ q ∧
      ∀ (p : Model) (a : Bool) (e x : ℝ),
        ‖two p a (r₁ q) (y₁ q) e x * Bulk.power (3/2) x‖ ≤
          bound p.l e C D x := by
  have c : ContinuousAt extNorm R := by
    unfold extNorm
    fun_prop (disch := simp [hR.ne'])
  have t : Tendsto (fun q => norm₂ (r₁ q) (y₁ q)) pos0 (𝓝 (norm₂ R R)) :=
    (c.tendsto.comp h₁).mul (c.tendsto.comp h₂)
  refine ⟨t,‖norm₂ R R‖+1,|R|+1,?_⟩
  filter_upwards [h₁.eventually (lt_mem_nhds hR),h₂.eventually (lt_mem_nhds hR),
    h₁.abs.eventually (gt_mem_nhds (lt_add_one _)),h₂.abs.eventually (gt_mem_nhds (lt_add_one _)),
    t.norm.eventually (gt_mem_nhds (lt_add_one _))] with q i j b g n
  exact ⟨i,j,fun _ a _ _ => twoBound a b.le g.le n.le⟩

include hp ha in
theorem moving_err (he : 0<e) (a : Bool) :
    Tendsto (fun q => (∫ t in Iio (0:ℝ), moment p (r₁ q) (y₁ q) a e q t) -
      (∫ t in Iio (0:ℝ), moment p R R a e q t)) pos0 (𝓝 0) := by
  obtain ⟨A,hA,U⟩ := center_uniform hp ha a
  obtain ⟨C,D,d⟩ := (bounds hR h₁ h₂).2
  obtain ⟨B,F,f⟩ := (bounds hR tendsto_const_nhds tendsto_const_nhds).2
  let gap := fun q t => moment p (r₁ q) (y₁ q) a e q t - moment p R R a e q t
  have i (r y : ℝ) (q : ℝ) (hq : 0<q) :
      IntegrableOn (moment p r y a e q) (Iio 0) := (directC hp ha rfl a he).1 q hq
  have y₀ := (integrable_bound p.l C D he).add (integrable_bound p.l B F he)
  have fin : Tendsto (fun q => ∫ t in Iio (0:ℝ), gap q t)
      pos0 (𝓝 (∫ _ in Iio (0:ℝ), (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (y₀.const_mul A) ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact ((i (r₁ q) (y₁ q) q hq).sub (i R R q hq)).aestronglyMeasurable
    · filter_upwards [d,f,self_mem_nhdsWithin] with q b c hq
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      simp only [gap,Pi.add_apply,mul_add]
      apply (norm_sub_le _ _).trans
      apply add_le_add
      · rw [moment,norm_mul]
        refine (mul_le_mul_of_nonneg_left (U _ ht q hq) (norm_nonneg _)).trans ?_
        rw [mul_left_comm,← norm_mul]
        exact mul_le_mul_of_nonneg_left (b.2.2 p a e t) hA
      · rw [moment,norm_mul]
        refine (mul_le_mul_of_nonneg_left (U _ ht q hq) (norm_nonneg _)).trans ?_
        rw [mul_left_comm,← norm_mul]
        exact mul_le_mul_of_nonneg_left (c.2.2 p a e t) hA
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have j := (weight_moves hR h₁ h₂ a p e t).sub_const (two p a R R e t)
    rw [sub_self] at j
    have b := j.norm.mul_const (A * ‖Bulk.power (3/2) t‖)
    rw [norm_zero,zero_mul] at b
    apply squeeze_zero_norm' _ b
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [show gap q t =
      (two p a (r₁ q) (y₁ q) e t - two p a R R e t) *
       centered p a t q by simp only [gap,moment,sub_mul],norm_mul]
    exact mul_le_mul_of_nonneg_left (U t ht q hq) (norm_nonneg _)
  rw [integral_zero] at fin
  apply fin.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact integral_sub (i (r₁ q) (y₁ q) q hq) (i R R q hq)

end MWZ.ExchangeArm
