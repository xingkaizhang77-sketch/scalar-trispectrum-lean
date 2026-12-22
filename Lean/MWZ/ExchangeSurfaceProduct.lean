module
public import MWZ.ExchangeCarrierSurface
public import Clock.Reading
/-! At a nondegenerate triangle the upper bound for the product of the
outgoing primitive with the initial tail grows like the square root of
time. Keep the phase of this term. Its initial value is zero in the
same Abel mean as for a contact surface. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open ExchangeMode ExchangeSurfaceMix Clock.Bulk.SK
-- Local form of the contact-surface estimate of Clock.ContactSurface.
private def endTerm (y j : ℂ) : Wave := fun t => (t:ℂ)^y * exp (-(j*t))

private lemma endTerm_decay (y j : ℂ) (hj : j.re = 0) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun t => damping ε t * endTerm y j t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero y.re _ he).add
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (y.re+1) _ he).mul_const ε)
  rw [zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [damping,endTerm,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_exp,
    neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,hj,zero_mul,neg_zero,
    Real.exp_zero,mul_one,Real.rpow_add hx,Real.rpow_one]
  rw [← ofReal_mul,← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  ring

private lemma past_read (y j : ℂ) (hy : 0 < (y+2).re) (hj : j.re = 0) (hi : j.im ≠ 0) :
    Reads (fun c => endTerm y j (-c.a)) 0 := by
  have c : ContinuousOn (endTerm y j) (Ioi 0) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (continuous_ofReal.continuousAt.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (.inl ht))).mul (by fun_prop)
  have e {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
      sampleAt (fun u => endTerm y j (-u.a)) a x = endTerm y j x := by
    rw [sampleAt,dite_eq_left ⟨ha,hx⟩];simp
  constructor
  · intro ε a _ ha hs
    have v : ContinuousOn (sampleAt (fun u => endTerm y j (-u.a)) a) (uIcc a a⁻¹) :=
      (c.mono (fun _ hx => pos ha hs hx)).congr (fun x hx => e ha (pos ha hs hx))
    exact ((show Continuous (weightAt ε) by unfold weightAt;fun_prop).continuousOn.mul v).intervalIntegrable
  have v : Tendsto (fun ε : ℝ => (ε:ℂ)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).pow 2)
  have t := (abelTerm_eval hy hj hi).scalar v
  rw [zero_mul] at t
  obtain ⟨F,hF,h⟩ := t
  refine ⟨F,?_,h⟩
  intro ε he
  have w := ((endTerm_decay y j hj he).comp tendsto_inv_nhdsGT_zero).add (hF ε he)
  rw [zero_add] at w
  apply w.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with a ha hs
  rw [observation,average_ext ε a ha hs (G := endTerm y j) (fun _ hx => e ha hx)]
  simp only [Function.comp_apply,InIn.average,abelTerm,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [InIn.M]
  rw [show y+2-1=y+1 by ring,cpow_add _ _ (ofReal_ne_zero.mpr (pos ha hs hx).ne'),cpow_one]
  simp only [endTerm,weightAt,tilt,show -(((ε:ℂ)+j)*x) = -(ε:ℂ)*x + -(j*x) by ring,exp_add]
  ring


variable {F A B : Wave} {l : ℝ} {k Ω z C : ℂ}
lemma top_half (hz : z.re=1/2) (hk : k.re=0) (hn : k≠0) (c : ℂ) :
    ContinuousOn (top z k c) (Ioi 0) ∧
    (∀ t, 0<t → ‖top z k c t‖ ≤ Initial.growth ‖c‖ t) ∧
    Reads (fun w => top z k c (-w.a)) 0 := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_const.mul (continuous_ofReal.continuousAt.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (.inl ht)))).mul (by fun_prop)
  · intro t ht
    rw [top_size _ hk _ ht,hz,←Real.sqrt_eq_rpow,Initial.growth]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total t 1 with j|j
    · nlinarith [Real.sq_sqrt ht.le,show 0≤t^3 by positivity]
    nlinarith [Real.sq_sqrt ht.le,pow_le_pow_right₀ j (by decide : (1:ℕ)≤3)]
  have q := past_read z k (by simp [hz];norm_num) hk (fun h => hn (Complex.ext hk h))
  simpa only [top,endTerm,Pi.smul_def,smul_eq_mul,mul_zero,mul_assoc] using q.scale c

lemma half_rate : Tendsto (fun T : ℝ => T*Real.sqrt T * (T^2)⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun T : ℝ => T^2*Real.sqrt T * (T^3)⁻¹) atTop (𝓝 0) := by
  have h := Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  constructor <;> apply h.congr' <;> filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht <;>
    have ht' := Real.sqrt_pos.mpr ht <;> simp only [Pi.inv_apply] <;> field_simp <;> nlinarith [Real.sq_sqrt ht.le]

lemma initial_rate (g : Early l Ω A) : A =O[atTop] fun T : ℝ => (T^2)⁻¹ := by
  obtain ⟨D,d⟩ := g.bound
  apply IsBigO.of_bound D
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0<(T^2)⁻¹),← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity : 0<T^2)).mpr (d T ht)

lemma expand_top (hk : k.re=0) (hz : z.re≤3/2 ∨ z.re=5/2)
    (e : (fun T => total F T - top z k C T) =O[atTop] fun T : ℝ => T*Real.sqrt T) :
    ∃ Z D : ℂ, Z.re=5/2 ∧
      (fun T => total F T - top Z k D T) =O[atTop] fun T : ℝ => T*Real.sqrt T := by
  rcases hz with h|h
  · have d : top z k C =O[atTop] fun T : ℝ => T*Real.sqrt T := by
      apply IsBigO.of_bound ‖C‖
      filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
      have hT : 0<T := zero_lt_one.trans_le ht
      rw [top_size _ hk _ hT,Real.norm_eq_abs,abs_of_pos (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (Real.rpow_le_rpow_of_exponent_le ht h).trans_eq
      rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hT,Real.rpow_one,←Real.sqrt_eq_rpow]
    refine ⟨5/2,0,by norm_num,?_⟩
    simpa only [top,zero_mul,sub_zero,sub_add_cancel] using e.add d
  exact ⟨z,C,h,e⟩


lemma product_removal (h : ContinuousOn F (Iic 0))
    (b : ∃ M : ℝ, 0≤M ∧ ∀ T, 0≤T → ‖total F T‖ ≤ M*T^2*(1+T))
    (g : Early l Ω A) (u : Late B) (hk : k.re=0) (ho : Ω.re=0) (hn : k-Ω≠0)
    (hz : z.re≤3/2 ∨ z.re=5/2)
    (e : (fun T => total F T - top z k C T) =O[atTop] fun T : ℝ => T*Real.sqrt T) :
    Reads (fun w => (∫ x in w.a..w.b, F x) * (A (-w.a) + B w.b)) 0 := by
  obtain ⟨Z,K,hZ,v⟩ := expand_top hk hz e
  obtain ⟨D,d⟩ := g.leading
  let L := -2 + ix l
  have j : top Z k K =O[atTop] fun T : ℝ => T^2*Real.sqrt T := by
    apply IsBigO.of_bound ‖K‖
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [top_size _ hk _ ht,hZ,Real.norm_eq_abs,abs_of_pos (by positivity),
      show (5:ℝ)/2=(2:ℕ)+1/2 by norm_num,Real.rpow_add ht,Real.rpow_natCast,←Real.sqrt_eq_rpow]
  have f := ((v.mul (initial_rate g)).trans_tendsto half_rate.1).add
    ((j.mul d).trans_tendsto half_rate.2)
  rw [zero_add] at f
  obtain ⟨M,m,y⟩ := b
  obtain ⟨N,n⟩ := g.bound
  obtain ⟨R,r⟩ := u.bound
  have a : Surface A B (max 0 (max N R)) :=
    ⟨le_max_left _ _,g.cont,fun t ht => (n t ht).trans
      ((le_max_left _ _).trans (le_max_right _ _)),u.tends,
      fun t _ ht => (r t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hl : (Z+L).re = 1/2 := by simp [L,ix,hZ];norm_num
  obtain ⟨c,grow,read⟩ := top_half hl (show (k-Ω).re=0 by simp [hk,ho]) hn (K*D)
  apply remove (show Primitive F M from ⟨h,m,y⟩) a c _ (norm_nonneg _) grow _ read
  apply f.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [top,L,cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'),
    show -((k-Ω)*t) = -(k*t)+Ω*t by ring,Complex.exp_add]
  ring

theorem term {r m s : ℝ} {u du : Wave} {w : ℂ}
    (hz : 1/2≤z.re) (hx : z.re≤3/2 ∨ z.re=5/2) (hw : w.re=0)
    (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m≠0) (hr : 0<r)
    (hs : s^2=1) (hn : w+freq r s ≠ 0) (hn' : w-freq r s ≠ 0)
    (g : Early l (2 * freq r s) A) (y : Late B) :
    Reads (fun c => (∫ x in c.a..c.b, out z w u x) * (A (-c.a) + B c.b)) 0 := by
  have hy : z.re≤5/2 := by rcases hx with b|b <;> linarith
  obtain ⟨C,e⟩ := expansion hz hy hw hu bd hm hr hs hn
  have h := out_cont hz hw hu bd hm
  have k : (w+freq r s).re=0 := by simp [freq,hw]
  have b := total_size h k hy e (wave_small hz hw hu bd hm)
  refine product_removal h b g y k (by simp [freq]) ?_ hx e
  rwa [show w + freq r s - 2 * freq r s = w - freq r s by ring]

end MWZ.ExchangeSurface
