module
public import MWZ.ExchangeSurfaceMixBound

/-! Separate the initial and final cutoffs. Only the initial cutoff
carries an outgoing oscillation, with a cubic remainder in inverse time. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSurfaceMix
open ExchangeMode Clock.Bulk.SK
variable {r m s : ℝ} {u du : Wave} (l : ℝ)

structure Early (l : ℝ) (Ω : ℂ) (F : Wave) : Prop where
  cont : ContinuousOn F (Ioi 0)
  bound : ∃ C : ℝ, ∀ T : ℝ, 0<T → ‖F T‖ * T^2 ≤ C
  leading : ∃ A:ℂ, (fun T:ℝ => F T - A * (T:ℂ)^(-2+ix l) * exp (Ω * T)) =O[atTop]
    (fun T:ℝ => (T^3)⁻¹)

structure Late (D : Wave) : Prop where
  cont : ContinuousOn D (Iio 0)
  bound : ∃ C : ℝ, ∀ b : ℝ, b<0 → ‖D b‖ ≤ C
  tends : Tendsto D future (𝓝 0)

lemma Early.zero {l : ℝ} {Ω : ℂ} {F : Wave} (h : Early l Ω F) :
    Tendsto F atTop (𝓝 0) := by
  obtain ⟨C,c⟩ := h.bound
  have e : F =O[atTop] fun T : ℝ => (T^2)⁻¹ := by
    apply IsBigO.of_bound C
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T t
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0<(T^2)⁻¹),← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity : 0<T^2)).mpr (c T t)
  exact e.trans_tendsto (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).inv_tendsto_atTop

lemma wave_approx (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hs : s^2=1) :
    ∃ A : ℂ, Decay 1 (fun x : ℝ => u x/x - A * exp (freq r s*x)) := by
  let k := freq r s
  obtain ⟨A,d,dv⟩ := bd
  refine ⟨A,?_⟩
  have b := boundedPhase (u:=-k) (by simp [k,freq])
  have j := ((drift_decay hu (show BDData r s u du from by exact ⟨A,d,dv⟩)
    hr hs).timesBound b)
  have g (x : ℝ) (hx : x < 0) :
      HasDerivAt (fun t : ℝ => u t/t * exp (-k*t) - A)
        (exp (-k*x)*drift r s u du x) x := by
    have hn := ofReal_ne_zero.mpr hx.ne
    apply ((((hu.d x hx).div (dreal x) hn).mul
      ((dreal x).const_mul (-k)).cexp).sub_const A).congr_deriv
    simp only [drift,k,Pi.div_apply]
    field_simp
    ring
  have w := tail_est g (by simpa only [sub_self] using d.sub_const A) (by decide : 0<1) j
  apply (w.timesBound (boundedPhase (u:=k) (by simp [k,freq]))).change
  intro x _
  simp only [mul_sub,← mul_assoc,neg_mul,show freq r s = k by rfl]
  rw [mul_comm (exp (k*x)) (u x/x),mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one,mul_comm A]

def early (l r s : ℝ) (hs : s^2=1) (u : Wave) (c : ℂ) (T : ℝ) :=
  c * remPast l r s hs u (-T)

lemma early_control (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    (hr : 0 < r) (hs : s^2=1) (c : ℂ) :
    Early l (-2*freq r s) (early l r s hs u c) := by
  constructor
  · exact continuousOn_const.mul ((remPast_reg l hu hs).comp continuous_neg.continuousOn
      fun _ ht => neg_lt_zero.mpr ht)
  · obtain ⟨B,hB⟩ := global_bound l hu bd hm hr hs
    refine ⟨‖c‖*B,?_⟩
    intro T hT
    rw [early,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB T hT) (norm_nonneg _)
  · obtain ⟨A,hA⟩ := wave_approx hu bd hr hs
    let k := freq r s
    let C := -I*extNorm r/2
    have b := ((Decay.zero (boundedPhase (u:=k) (by simp [k,freq]))).timesBound (unit l)).bound
    have j := (((remPast_both l hu bd hr hs).2.add
      (((hA.timesBound b).division 2).scale C)).scale c)
    refine ⟨c*C*A,?_⟩
    have f := IsBigO.comp_tendsto j (tendsto_neg_atTop_atBot (G:=ℝ))
    simp only [Function.comp_def,neg_neg] at f
    apply f.congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hn := ofReal_ne_zero.mpr hT.ne'
    have e : exp (-2*freq r s*T) = exp (k*↑(-T:ℝ)) * exp (k*↑(-T:ℝ)) := by
      rw [← exp_add,ofReal_neg]; unfold k; ring_nf
    rw [e,early,cpow_add _ _ hn,cpow_neg,cpow_ofNat]
    simp only [k,Bulk.power,neg_neg,ofReal_neg,neg_sq,C]
    ring

def late (l r : ℝ) (u : Wave) (c : ℂ) (b : ℝ) :=
  c * (Initial.C l r u (-1) b - Initial.C l r u (-1) 0)

lemma late_control (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hm : m ≠ 0) (c : ℂ) : Late (late l r u c) := by
  constructor
  · exact continuousOn_const.mul ((ExchangeCharged.regular_primitive
      (Initial.integrand_cont l hu)).sub continuousOn_const)
  · refine ⟨‖c‖ * (Initial.mass l r u + Initial.mass l r u),?_⟩
    intro b hb
    rw [late,norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (Initial.bound l hu bd hm neg_one_lt_zero hb.le)
        (Initial.bound l hu bd hm neg_one_lt_zero le_rfl))) (norm_nonneg _)
  · unfold late
    simpa only [sub_self,mul_zero] using
      (((Initial.future_limit l hu bd hm (by norm_num : (-1:ℝ)<0)).sub_const
        (Initial.C l r u (-1) 0)).const_mul c)

end MWZ.ExchangeSurfaceMix
