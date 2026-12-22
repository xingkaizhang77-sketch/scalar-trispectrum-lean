module
public import MWZ.ExchangePinchFlux
/-! Global moments of the charged response. Only the early estimates
with two powers of the regulator are needed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.Window MWZ.External MWZ.ExchangeCarrier MWZ.Spectrum
open MWZ.ExchangeCharged (hard)
open MWZ.ExchangeSqueezed (D D' defect adjusted companion weighted regulator)
variable {p : Model} {P F : Bool → Wave} {R v x : ℝ} {a : Bool} {V : Wave}
  (s : Setup p P R F) (hv : v^2=p.m^2)

open MWZ.ExchangeSqueezed (Admits)
open MWZ.ExchangeLate
variable {T U : ℝ → Wave}

structure Test (T : ℝ → Wave) : Prop where
  past : ∀ e : ℝ, 0<e → Tendsto (T e) atBot (𝓝 0)
  int : ∀ e : ℝ, 0<e → IntegrableOn (T e) (Iio 0)
  vanish : Admits (fun e t => (e:ℂ)^2*T e t) 0

lemma Test.change (h : Test T) (k : ∀ e t, t<0 → T e t=U e t) : Test U := by
  refine ⟨fun e he => (h.past e he).congr' ((eventually_lt_atBot (0:ℝ)).mono (k e)),
    fun e he => (h.int e he).congr ((ae_restrict_mem measurableSet_Iio).mono (k e)),
    h.vanish.change ?_⟩
  intro e t ht
  rw [k e t ht]

lemma Test.add (h : Test T) (k : Test U) : Test (fun e t => T e t + U e t) := by
  have u := h.vanish.add k.vanish
  rw [zero_add] at u
  exact ⟨fun e he => by simpa only [zero_add] using (h.past e he).add (k.past e he),
    fun e he => (h.int e he).add (k.int e he),u.change (fun _ _ _ => by ring)⟩

lemma Test.sub (h : Test T) (k : Test U) : Test (fun e t => T e t - U e t) := by
  have u := h.vanish.sub k.vanish
  rw [sub_zero] at u
  exact ⟨fun e he => by simpa only [sub_zero] using (h.past e he).sub (k.past e he),
    fun e he => (h.int e he).sub (k.int e he),u.change (fun _ _ _ => by ring)⟩

lemma Test.scale (h : Test T) (d : ℂ) : Test (fun e t => d*T e t) := by
  have u := h.vanish.scale (tendsto_const_nhds (x:=d))
  rw [mul_zero] at u
  exact ⟨fun e he => by simpa only [mul_zero] using (h.past e he).const_mul d,
    fun e he => (h.int e he).const_mul d,u.change (fun _ _ _ => by ring)⟩

lemma Early.extend (h : Early T) (reg : ∀ e, Reg (T e))
    (cv : ∀ t, t<0 → ContinuousAt (fun e => T e t) 0)
    {B : ℝ} (b : ∀ e, 0≤e → ∀ t ∈ late, ‖T e t‖ ≤ B*ExchangeLate.profile t) : Test T := by
  have a (e : ℝ)  : AEStronglyMeasurable (T e) (volume.restrict late) := ((reg e).mono Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo
  have z (e : ℝ) (he : 0<e) : IntegrableOn (T e) late :=
    (area.const_mul B).mono' (a e)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => b e he.le t ht)
  have k : Tendsto (fun e => ∫ t in late, T e t) pos0 (𝓝 (∫ t in late, T 0 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall a) ?_
      (area.const_mul B) ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        (cv t ht.2).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => b e (mem_Ioi.mp he).le t ht
  have eq : Iic (-1:ℝ) ∪ late = Iio 0 := by
    ext t
    simp only [late,mem_union,mem_Iic,mem_Ioo,mem_Iio]
    grind

  have y (e : ℝ) (he : 0<e) : IntegrableOn (T e) (Iio 0) := by
    rw [← eq]
    exact (h.int e he).union (z e he)
  have l := h.lim.add (regulator_zero.mul k)
  rw [zero_mul,zero_add] at l
  refine ⟨h.past,y,fun e he => (y e he).const_mul _,l.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [integral_const_mul,← eq,setIntegral_union
    (by exact disjoint_left.mpr (fun _ i j => not_lt_of_ge i j.1))
    measurableSet_Ioo (h.int e he) (z e he),mul_add]

def switched (p : Model) (F : Bool → Wave) (R : ℝ) (a : Bool) (x : ℝ) :=
  exp (speed a*R*x)*hard p R a F x

include s in
theorem signal_test (a : Bool) (v : ℝ) {j : ℕ} (hj : j≤2) :
    Test (row v j (switched p F R a)) := by
  obtain ⟨B,k,m⟩ := s.bound a
  apply (s.test a v j hj).extend (B:=B)
  · intro e
    exact ((((continuous_ofReal.pow _).continuousOn.mul (regPow (Δ v))).mul
      (continuous_const.mul continuous_ofReal).cexp.continuousOn).mul
      ((continuous_const.mul continuous_ofReal).cexp.continuousOn.mul (s.reg a))).div
        (continuous_ofReal.pow _).continuousOn
        (fun _ ht => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp ht).ne))
  · intro t _
    unfold row
    fun_prop
  intro e he t ht
  have h := neg_pos.mpr ht.2
  have z := m t ht
  have i : ‖(t:ℂ)^j‖ ≤ 1 := by
    rw [norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg ht.2]
    exact pow_le_one₀ h.le (by linarith [ht.1])
  have d : ‖exp (↑e*t)‖ ≤ 1 := by
    rw [norm_exp]
    simp [mul_nonpos_of_nonneg_of_nonpos he ht.2.le]

  rw [row,mul_assoc (speed a),← ofReal_mul R t,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,
    speed_im,one_mul,norm_pow (t:ℂ) 2,norm_real,Real.norm_eq_abs,abs_of_neg ht.2,Bulk.power,
    norm_cpow_eq_rpow_re_of_pos h,show (Δ v).re=3/2 by norm_num [Δ,ix]]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right i (Real.rpow_nonneg h.le _))
      d (norm_nonneg _) (by positivity)) z (norm_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq
  rw [ExchangeLate.profile,show -(1/2:ℝ) = 3/2 - (2:ℕ) by norm_num,Real.rpow_sub h,Real.rpow_natCast]
  ring

end MWZ.ExchangePinch
