module
public import MWZ.ExchangeSurfaceIntegral
public import MWZ.ExchangeSurfaceMixControl
/-! Separate the outgoing endpoint term of the primitive, with a
remainder of order |t|^(3/2) before multiplication by the missing hard
tail.  No hierarchy among the three lengths is needed. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open ExchangeMode ExchangeSurfaceMix Clock.Bulk.SK
variable {r m s : ℝ} {u du : Wave} {z w : ℂ}

lemma expansion (hz : (1:ℝ)/2≤z.re) (hx : z.re≤5/2) (hw : w.re=0)
    (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m≠0) (hr : 0<r)
    (hs : s^2=1) (hn : w+freq r s ≠ 0) :
    ∃ C : ℂ, (fun T => total (out z w u) T - top z (w+freq r s) C T)
      =O[atTop] fun T : ℝ => T*Real.sqrt T := by
  let k := w + freq r s
  have d := drift_decay hu bd hr hs
  have b := scaled_decay (gains bd d z k) hw hx
  let L := fun x => (∫ t in x..0, out z w u t) + lead z w k u x
  have l : (fun T => L (-T)) =O[atTop] (fun T => T*Real.sqrt T) := by
    apply partial_size _ b
    intro x n
    have g := out_cont hz hw hu bd hm
    have ga : ContinuousOn (out z w u) (Iio 0) := g.mono Iio_subset_Iic_self
    have i : IntervalIntegrable (out z w u) volume x 0 :=
      (g.mono (by rw [uIcc_of_le n.le];exact Icc_subset_Iic_self)).intervalIntegrable
    apply ((intervalIntegral.integral_hasDerivAt_left i
      (ga.stronglyMeasurableAtFilter isOpen_Iio x n)
      (ga.continuousAt (Iio_mem_nhds n))).add (lead_deriv hu s z hn n)).congr_deriv
    unfold k
    ring
  obtain ⟨C,j⟩ := mode_lead hu bd d z k
  have q : (fun T : ℝ => wave z w (-T) * (mode u (-T) * part z k (-T) -
      C*exp (freq r s*↑(-T:ℝ)))) =O[atTop] fun T => T*Real.sqrt T := by
    obtain ⟨B,n,h⟩ := j.exists_pos
    apply IsBigO.of_bound B
    filter_upwards [tendsto_neg_atTop_atBot.eventually h.bound,eventually_ge_atTop (1:ℝ)] with T v ht
    have p : 0<T := by linarith
    rw [norm_mul,wave_norm _ (neg_lt_zero.mpr p) hw,neg_neg,Real.norm_of_nonneg (by positivity)]
    simp only [pow_one,norm_inv,Real.norm_eq_abs,abs_neg,abs_of_pos p] at v
    apply (mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht hx) v (norm_nonneg _)
      (by positivity)).trans_eq
    rw [show (5:ℝ)/2=2+1/2 by norm_num,Real.rpow_add p,Real.rpow_two,←Real.sqrt_eq_rpow]
    field_simp
  refine ⟨-C,(l.sub q).congr_left ?_⟩
  intro t
  unfold L total
  generalize (∫ x in -t..0, out z w u x) = N
  simp only [lead,out,wave,Bulk.power,top,neg_neg,ofReal_neg,k,add_mul,neg_add,exp_add]
  ring

lemma top_size (z : ℂ) (hw : w.re=0) (C : ℂ) {T : ℝ} (ht : 0<T) :
    ‖top z w C T‖ = ‖C‖ * T^z.re := by
  rw [top,norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos ht]
  simp [norm_exp,hw]

lemma total_cont {F : Wave} (h : ContinuousOn F (Iic 0)) : ContinuousOn (total F) (Ici 0) := by
  let f : Wave := fun t => F (min t 0)
  have hc : Continuous f := h.comp_continuous (by fun_prop : Continuous (fun t : ℝ => min t 0))
    (fun t => min_le_right _ _)
  have g := (intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _ (μ:=volume))
    0).comp continuous_neg
  apply g.neg.continuousOn.congr
  intro T ht
  simp only [total,Pi.neg_apply,Function.comp_apply,←intervalIntegral.integral_symm]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (neg_nonpos.mpr (mem_Ici.mp ht))] at hx
  exact congrArg F (min_eq_left hx.2).symm

lemma total_size {F : Wave} {C : ℂ} (h : ContinuousOn F (Iic 0)) (hw : w.re=0)
    (hx : z.re≤5/2) (hF : (fun T => total F T - top z w C T)
      =O[atTop] fun T : ℝ => T*Real.sqrt T)
    (b : ∃ D : ℝ, 0≤D ∧ ∀ t, -1≤t → t≤0 → ‖F t‖ ≤ D * (-t)) :
    ∃ M : ℝ, 0≤M ∧ ∀ T, 0≤T → ‖total F T‖ ≤ M*T^2*(1+T) := by
  obtain ⟨D,d,g⟩ := b
  obtain ⟨K,k,vb⟩ := hF.exists_pos
  obtain ⟨R,jb⟩ := eventually_atTop.1 vb.bound
  obtain ⟨B,c⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((total_cont h).mono (show Icc 1 R ⊆ Ici 0 from fun _ h => zero_le_one.trans h.1))
  let M := D+K+‖C‖+|B|
  have m : 0≤M := by unfold M;positivity
  refine ⟨M,m,?_⟩
  intro T ht
  rcases le_total T 1 with a|a
  · have u := intervalIntegral.norm_integral_le_of_norm_le_const (a:=-T) (b:=0)
      (f:=F) (C:=D*T) (fun x hx => by
        rw [uIoc_of_le (neg_nonpos.mpr ht)] at hx
        exact (g x (by linarith [hx.1]) hx.2).trans (mul_le_mul_of_nonneg_left (by linarith [hx.1]) d))
    rw [zero_sub,neg_neg,abs_of_nonneg ht] at u
    have j : D≤M := by unfold M; linarith [norm_nonneg C,abs_nonneg B]
    apply u.trans
    rw [mul_assoc,← pow_two]
    exact (mul_le_mul_of_nonneg_right j (sq_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have p := zero_lt_one.trans_le a
  rcases le_total T R with l|l
  · have j : B≤M := by unfold M; linarith [norm_nonneg C,le_abs_self B]
    exact (c T ⟨a,l⟩).trans (j.trans ((le_mul_of_one_le_right m (one_le_pow₀ a (n:=2))).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))))
  have r := jb T l
  rw [Real.norm_of_nonneg (by positivity)] at r
  have y : Real.sqrt T ≤ T := (Real.sqrt_le_iff).mpr ⟨ht,by nlinarith⟩
  have q : ‖top z w C T‖ ≤ ‖C‖*T^3 := by
    rw [top_size _ hw C p]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le a
      (show z.re ≤ ((3:ℕ):ℝ) by push_cast;linarith)).trans_eq (Real.rpow_natCast T _)) (norm_nonneg _)
  apply (norm_le_norm_sub_add _ (top z w C T)).trans
  apply (add_le_add (r.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y ht) k.le)) q).trans
  have v : K≤M := by unfold M;linarith [norm_nonneg C,abs_nonneg B]
  have u : ‖C‖≤M := by unfold M;linarith [abs_nonneg B]
  nlinarith [mul_le_mul_of_nonneg_right v (sq_nonneg T),mul_le_mul_of_nonneg_right u
    (show 0≤T^3 by positivity)]
end MWZ.ExchangeSurface
