module
public import MWZ.ExchangeCarrierPhysical
/-! The hard response is compared against an unweighted principal-series
power. No division by the soft-line coefficient is used, so the result
allows that coefficient to be zero. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralCarrier
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeLate MWZ.ExchangeCarrier
open Clock.Bulk.SoftRetarded (power_scaled)

variable {M H : Weight} {v : ℝ} {K N : Wave} {k A z : ℂ}

def Both (v : ℝ) (M : Weight) : Prop :=
  ∃ S, Far M (fun _ => Bulk.power (Δ v)) S ∧ Far (origin (M 0)) (fun _ => Bulk.power (Δ v)) S

lemma Both.plus (m : Both v M) (h : Both v H) :
    Both v (fun q e t => M q e t + H q e t) := by
  obtain ⟨_,i,j⟩ := m
  obtain ⟨_,s,t⟩ := h
  exact ⟨_,i.plus s,j.plus t⟩

lemma Both.congr (m : Both v M) (h : ∀ q e t, t≤ -1 → M q e t = H q e t) :
    Both v H := by
  have g {A B : Weight} {U : ℝ → Wave} {x : ℂ} (u : Far A U x)
      (b : ∀ q e t, t≤ -1 → A q e t = B q e t) : Far B U x := by
    have r (q e) : (fun t => A q e t * U q t) =ᵐ[volume.restrict (Iic (-1))]
        (fun t => B q e t * U q t) :=
      (ae_restrict_mem measurableSet_Iic).mono fun t ht => congrArg (· * U q t) (b q e t ht)
    exact ⟨fun q e l v => (u.1 q e l v).congr (r q e),u.2.congr
      (.of_forall fun q => .of_forall fun e => integral_congr_ae (r q e))⟩

  obtain ⟨_,u,w⟩ := m
  exact ⟨_,g u h,g w (fun _ => h 0)⟩

lemma weighted (n : ℕ) (hz : z.re=0) (hK : ∀ q, (K q).re=0)
    (h : Tendsto K pos0 (𝓝 k)) (hk : k≠0) (hN : Tendsto N pos0 (𝓝 A)) (v : ℝ) :
    Far (mono n z K N) (fun _ => Bulk.power (Δ v)) (A * plain n (z+Δ v) k) := by
  have f : (z + Δ v).re < 3 := by norm_num [Δ,ix,hz]
  have d := (frozen hN).mul ((plain_reads n _ f hK h hk).sub
    (damp_zero.mul (plain_reads (n+1) _ f hK h hk)))
  simp only [zero_mul,sub_zero] at d
  have u (q e : ℝ) :
      (fun t => mono n (z+Δ v) K N q e t * 1) =ᵐ[volume.restrict (Iic (-1))]
      (fun t => mono n z K N q e t * Bulk.power (Δ v) t) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht using
      (mono_power n q e _ (ExchangeAbel.neg ht)).symm
  refine ⟨fun q _ _ he => (mono_int n q hK he (z:=z+Δ v) (N:=N) low_const).congr
    (u q _),d.congr ?_⟩
  filter_upwards with q
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [tail,← integral_congr_ae (u q e)]
  exact (mono_tail n q hK he low_const).symm

lemma pair (v : ℝ) (n : ℕ) (hz : z.re=0) (hK : ∀ q, (K q).re=0)
    (h : Tendsto K pos0 (𝓝 (K 0))) (hk : K 0≠0) (hN : Tendsto N pos0 (𝓝 (N 0))) :
    Both v (mono n z K N) :=
  ⟨_,weighted n hz hK h hk hN v,
    weighted n hz (K:=fun _ => K 0) (N:=fun _ => N 0) (fun _ => hK 0)
      tendsto_const_nhds hk tendsto_const_nhds v⟩

lemma test (v : ℝ) : Admissible (Bulk.power (Δ v)) := by
  refine ⟨regPow _,1,zero_le_one,?_⟩
  intro t ht
  rw [one_mul,Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht),
    norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht)]
  simp [Δ,ix]

lemma residual {R : ℝ → Wave} {C : ℝ} (v : ℝ) (h : Residue R C) : Both v (fromCurrent R) := by
  obtain ⟨_,a,b⟩ := (test v).control
  have r {U : ℝ → Wave} (d : Residue U C) :=
    residue_far (U:=fun _ => Bulk.power (Δ v)) (V:=Bulk.power (Δ v)) d
      (fun _ _ => (test v).reg) a (fun _ _ => b) (fun _ _ => tendsto_const_nhds)
  exact ⟨_,r h,r (U:=fun _ => R 0)
    ⟨fun _ => h.regular 0,fun _ => h.small 0,fun _ _ => tendsto_const_nhds⟩⟩

variable {p : Model} {P : Bool → Wave} {r y : ℝ → ℝ}

lemma weighted_residue (h : Scales y N) (dr : Tendsto r pos0 (𝓝 (r 0))) (v : ℝ) (a : Bool) {U : Wave} (u : Reg U)
    (b : U =O[atBot] fun t : ℝ => t⁻¹) :
    Both v (fromCurrent (fun q t => N q * exp (speed a*r q*t) * U (y q*t))) := by
  obtain ⟨d,B,l,j⟩ := h.band
  obtain ⟨C,hC,f⟩ := to_uniform u b l
  apply residual v (C:=B*(C/d))
  refine ⟨fun q => term_reg u (h.pos q) _ _ _,?_,fun _ ht => scaled_point h dr u a (ExchangeAbel.neg ht)⟩
  intro q t ht
  have z := f (y q*t) (by nlinarith [(j q).1,h.pos q])
  rw [norm_mul,norm_mul,mul_assoc (speed a),← ofReal_mul,speed_im,mul_one,mul_assoc]
  refine mul_le_mul (j q).2.2 ((le_div_iff₀ l).mpr ?_) (mul_nonneg (norm_nonneg _) (neg_pos.mpr (ExchangeAbel.neg ht)).le)
    ((norm_nonneg _).trans (j q).2.2)
  apply le_trans _ z
  rw [mul_assoc,show -(y q*t) = -t*y q by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (j q).1 (neg_pos.mpr (ExchangeAbel.neg ht)).le) (norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem moving (hp : Physical p P) (ha : p.α ≠ 0) (a : Bool) (h : Scales y N)
    (dr : Tendsto r pos0 (𝓝 (r 0))) (hr : 0<r 0) (v : ℝ) :
    Both v (fun q => leg P a (r q) (y q) (N q)) := by
  obtain ⟨A,B,C,D,u,b⟩ := mode_remainder hp ha a
  let K : Wave := fun q => speed a * ↑(r q + y q)
  have t : ∀ q, (K q).re = 0 := by intro q; cases a <;> simp [K,speed,Dyson.branchSign]
  have k : Tendsto K pos0 (𝓝 (K 0)) :=
    (continuous_ofReal.continuousAt.tendsto.comp (dr.add h.limits.1)).const_mul _
  have g : K 0 ≠ 0 := mul_ne_zero
    (by cases a <;> simp [speed,Dyson.branchSign]) (ofReal_ne_zero.mpr (add_pos hr (h.pos 0)).ne')
  have z : (ix p.l).re=0 := by simp [ix]
  have j : Tendsto (fun q => (y q:ℂ)) pos0 (𝓝 (y 0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp h.limits.1
  have m : Tendsto (fun q => (y q:ℂ)^ix p.l) pos0 (𝓝 ((y 0:ℂ)^ix p.l)) :=
    ((hasDerivAt_id' (y 0:ℂ)).cpow_const (c := ix p.l) (ofReal_mem_slitPlane.mpr (h.pos 0))).continuousAt.tendsto.comp j
  let E : Wave := fun q => N q * A * y q
  let F : Wave := fun q => N q * B
  let G : Wave := fun q => N q * (y q:ℂ)^ix p.l * C * y q
  let J : Wave := fun q => N q * (y q:ℂ)^ix p.l * D
  have e₁ := pair v (1+2) (z:=0) rfl t k g (N:=E) ((h.limits.2.mul_const A).mul j)
  have e₂ := pair v (0+2) (z:=0) rfl t k g (N:=F) (h.limits.2.mul_const B)
  have e₃ := pair v (1+2) z t k g (N:=G) (((h.limits.2.mul m).mul_const C).mul j)
  have e₄ := pair v (0+2) z t k g (N:=J) ((h.limits.2.mul m).mul_const D)
  apply (((e₁.plus e₂).plus (e₃.plus e₄)).plus (weighted_residue h dr v a u b)).congr
  intro q e x hx
  have h₁ := ExchangeAbel.neg hx
  rw [show_mono _ _ _ _ _ _ h₁,show_mono _ _ _ _ _ _ h₁,
    show_mono _ _ _ _ _ _ h₁,show_mono _ _ _ _ _ _ h₁]
  have f : exp (K q*x) = exp (speed a*r q*x)*exp (speed a*↑(y q*x)) := by
    unfold K
    rw [← exp_add,ofReal_add,ofReal_mul]
    congr 1
    ring
  rw [fromCurrent,rem,f,power_scaled (h.pos q) h₁]
  simp only [leg,← show speed a = -I * Dyson.branchSign a from rfl,E,F,G,J,pow_one,pow_zero,
    ofReal_mul,show Bulk.power 0 x=1 by simp [Bulk.power]]
  ring

end MWZ.GeneralCarrier
