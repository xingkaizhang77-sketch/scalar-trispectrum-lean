module
public import MWZ.ExchangeMixGreenPast

/-! Combine the early-time Abel moments with an integrable negative
half-power envelope on the last e-fold of the hard time variable. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeCarrier MWZ.ExchangeLate

structure Admits (H : ℝ → Wave) (b : ℂ) : Prop where
  int : ∀ e : ℝ, 0<e → IntegrableOn (H e) (Iio 0)
  lim : Tendsto (fun e => ∫ t in Iio (0:ℝ), H e t) pos0 (𝓝 b)

structure FullTest (H : ℝ → Wave) : Prop where
  past : ∀ e : ℝ, 0<e → Tendsto (H e) atBot (𝓝 0)
  read : ∃ b, Admits H b

variable {T U : ℝ → Wave} {v R e : ℝ} {p : Model} {P : Bool → Wave}
  {b c : ℂ} {a : Bool} {j : ℕ}

lemma Admits.change (h : Admits T b) (k : ∀ e t, t<0 → T e t=U e t) : Admits U b := by
  have g (e : ℝ) : T e =ᵐ[volume.restrict (Iio 0)] U e :=
    (ae_restrict_mem measurableSet_Iio).mono fun t ht => k e t ht
  exact ⟨fun e he => (h.int e he).congr (g e),h.lim.congr (fun e => integral_congr_ae (g e))⟩

lemma Admits.add (h : Admits T b) (k : Admits U c) :
    Admits (fun e t => T e t + U e t) (b+c) := by
  refine ⟨fun e he => (h.int e he).add (k.int e he),(h.lim.add k.lim).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [integral_add (h.int e he) (k.int e he)]

lemma Admits.sub (h : Admits T b) (k : Admits U c) :
    Admits (fun e t => T e t - U e t) (b-c) := by
  refine ⟨fun e he => (h.int e he).sub (k.int e he),(h.lim.sub k.lim).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [integral_sub (h.int e he) (k.int e he)]

lemma Admits.scale (h : Admits T b) {m : Wave} (d : Tendsto m pos0 (𝓝 c)) :
    Admits (fun e t => m e*T e t) (c*b) :=
  ⟨fun e he => (h.int e he).const_mul _,(d.mul h.lim).congr (fun _ => by rw [integral_const_mul])⟩

lemma FullTest.change (h : FullTest T) (k : ∀ e t, t<0 → T e t=U e t) : FullTest U := by
  obtain ⟨_,r⟩ := h.read
  exact ⟨fun e he => (h.past e he).congr' ((eventually_lt_atBot (0:ℝ)).mono (k e)),_,r.change k⟩

lemma FullTest.add (h : FullTest T) (k : FullTest U) :
    FullTest (fun e t => T e t + U e t) := by
  obtain ⟨_,f⟩ := h.read
  obtain ⟨_,g⟩ := k.read
  exact ⟨fun e he => by simpa only [zero_add] using (h.past e he).add (k.past e he),_,f.add g⟩

lemma FullTest.sub (h : FullTest T) (k : FullTest U) :
    FullTest (fun e t => T e t - U e t) := by
  obtain ⟨_,f⟩ := h.read
  obtain ⟨_,g⟩ := k.read
  exact ⟨fun e he => by simpa only [sub_zero] using (h.past e he).sub (k.past e he),_,f.sub g⟩

lemma FullTest.scale (h : FullTest T) (d : ℂ) : FullTest (fun e t => d*T e t) := by
  obtain ⟨_,f⟩ := h.read
  exact ⟨fun e he => by simpa only [mul_zero] using (h.past e he).const_mul d,_,
    f.scale (m:=fun _ => d) tendsto_const_nhds⟩

lemma PastTest.extend (h : PastTest T) (reg : ∀ e, Reg (T e))
    (cv : ∀ t, t<0 → ContinuousAt (fun e => T e t) 0)
    {B : ℝ} (b : ∀ e, 0≤e → ∀ t ∈ late, ‖T e t‖ ≤ B*ExchangeLate.profile t) : FullTest T := by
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
  obtain ⟨_,f⟩ := h.lim
  refine ⟨h.past,_,fun e he => ?_,(f.add k).congr' ?_⟩
  · rw [← eq]
    exact (h.int e he).union (z e he)
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [← eq,setIntegral_union (by exact disjoint_left.mpr (fun _ i j => not_lt_of_ge i j.1))
    measurableSet_Ioo (h.int e he) (z e he)]

lemma base_reg (hp : Physical p P) (hR : 0<R) (a : Bool) (j : ℕ) :
    Reg (feed (fun _ => R) (fun _ => R) (fun _ => 1) a j (fun x => conj (P (!a) x)) 0) :=
  (term_reg (hp.growth (!a)).1.star hR a R 1).mul (continuous_ofReal.pow _).continuousOn

lemma base_bound (hp : Physical p P) (hR : 0<R) (a : Bool) (v : ℝ) (j : ℕ) :
    ∃ B, 0≤B ∧ ∀ e, 0≤e → ∀ t ∈ late, ‖signalMom P R v a j e t‖ ≤ B*ExchangeLate.profile t := by
  obtain ⟨B,k,m⟩ := local_bound hp (!a) hR
  refine ⟨B,k,?_⟩
  intro e he t ht
  have h := neg_pos.mpr ht.2
  have z := m (R*t) (mul_neg_of_pos_of_neg hR ht.2) (by nlinarith [ht.1])
  have i : ‖(t:ℂ)^j‖ ≤ 1 := by
    rw [norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg ht.2]
    exact pow_le_one₀ h.le (by linarith [ht.1])
  have d : ‖exp (↑e*t)‖ ≤ 1 := by
    rw [norm_exp]
    simp [mul_nonpos_of_nonneg_of_nonpos he ht.2.le]
  rw [signalMom,amp,feed,one_mul,mul_assoc (speed a),← ofReal_mul R t,
    norm_div,norm_mul,norm_mul,norm_mul,norm_mul,speed_im,norm_conj,one_mul,
    norm_pow (t:ℂ) 2,norm_real,Real.norm_eq_abs,abs_of_neg ht.2,
    Bulk.power,norm_cpow_eq_rpow_re_of_pos h,show (Δ v).re=3/2 by norm_num [Δ,ix]]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right d (Real.rpow_nonneg h.le _))
      (mul_le_mul z i (norm_nonneg _) k) (by positivity) (by positivity)) (sq_nonneg _)).trans_eq
  rw [ExchangeLate.profile,show -(1/2:ℝ) = 3/2 - (2:ℕ) by norm_num,Real.rpow_sub h,Real.rpow_natCast]
  ring

theorem signal_test (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R) (a : Bool)
    (v : ℝ) {j : ℕ} (hj : j ≤ 2) : FullTest (signalMom P R v a j) := by
  obtain ⟨_,_,b⟩ := base_bound hp hR a v j
  apply (signal_past hp ha hR a v hj).extend _ _ b
  · intro e
    exact ((((continuous_const.mul continuous_ofReal).cexp.continuousOn).mul (regPow (Δ v))).mul
      (base_reg hp hR a j)).div (continuous_ofReal.pow _).continuousOn
        (fun _ ht => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp ht).ne))
  intro t _
  unfold signalMom amp
  fun_prop

end MWZ.ExchangeSqueezed
