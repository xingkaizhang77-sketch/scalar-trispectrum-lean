module
public import MWZ.ExchangeAbelTerminal

/-! Reconstruct a waveform from its two signed readouts.  We use the
negative-frequency sample at the dilated momentum, which inverts the
two linear combinations without assuming a bound on the waveform. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Spectrum MWZ.External MWZ.Triad

variable {F G : ℝ → ℝ → ℂ} {v q : ℝ} {A B : ℂ}
lemma reconstruct (hv : v ≠ 0) (hq : 0<q) (H : Wave) :
    H q = tone v q * Triad.sample v H q +
      tone (-v) q * Triad.sample (-v) H (dilation v * q) := by
  have h : 0<dilation v := Real.exp_pos _
  have k : 0<dilation (-v) := Real.exp_pos _
  have d : dilation (-v) * dilation v = 1 := by
    rw [dilation,dilation,← Real.exp_add]
    simp [div_neg]
  have inv (r : ℝ) : tone r (dilation (-v)) = (tone r (dilation v))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← step k h,d]
    simp [tone]
  have ne (r t : ℝ) (ht : 0<t) : tone r t ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr ht.ne'))
  have a := ne v _ h
  have b := ne (-v) _ h
  have c := ne v _ hq
  have m := ne (-v) _ hq
  have u := sub_ne_zero.mpr (apart hv)
  have j := sub_ne_zero.mpr (apart (neg_ne_zero.mpr hv))
  rw [neg_neg,inv,inv] at j
  rw [Triad.sample,Triad.sample,neg_neg,← mul_assoc (dilation (-v)),d,one_mul,
    inv,inv,step h hq]
  field_simp
  ring

lemma Terminal.waveform (hv : v ≠ 0) (a : Terminal F v A) (b : Terminal F (-v) B) :
    Tendsto (fun q => limUnder pos0 (F q) - (tone v q * A + tone (-v) q * B)) pos0 (𝓝 0) := by
  have cv {Z : Wave} {C : ℂ} (h : Tendsto Z pos0 (𝓝 C)) (w : ℝ) :
      Tendsto (fun q => tone w q * (Z q - C)) pos0 (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_iff_norm_sub_tendsto_zero.mp h).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [norm_mul,tone,amp_unit w hq,one_mul]
  have t := (cv a.2 v).add (cv (b.2.comp
    (shrink (show 0 < dilation v from Real.exp_pos _))) (-v))
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  nth_rw 1 [reconstruct hv hq (fun x => limUnder pos0 (F x))]
  simp only [Function.comp_apply]
  ring

lemma Terminal.add (a : Terminal F v A) (b : Terminal G v B) :
    Terminal (fun q e => F q e + G q e) v (A+B) := by
  have t := (a.1.and b.1).mono fun _ g => g.1.add g.2
  refine ⟨t.mono (fun _ h => by rw [h.limUnder_eq]; exact h),?_⟩
  apply (a.2.add b.2).congr'
  filter_upwards [t,(shrink (show 0<dilation v from Real.exp_pos _)).eventually t] with q u w
  rw [Triad.sample,Triad.sample,Triad.sample,u.limUnder_eq,w.limUnder_eq]
  ring

lemma Terminal.scale (a : Terminal F v A) (c : ℂ) :
    Terminal (fun q e => c * F q e) v (c*A) := by
  have t := a.1.mono fun _ g => g.const_mul c
  refine ⟨t.mono (fun _ h => by rw [h.limUnder_eq]; exact h),?_⟩
  apply (a.2.const_mul c).congr'
  filter_upwards [t,(shrink (show 0<dilation v from Real.exp_pos _)).eventually t] with q u w
  rw [Triad.sample,Triad.sample,u.limUnder_eq,w.limUnder_eq]
  ring

lemma Terminal.sum {ι : Type*} (s : Finset ι) {U : ι → ℝ → ℝ → ℂ} {D : ι → ℂ}
    (a : ∀ i ∈ s, Terminal (U i) v (D i)) :
    Terminal (fun q e => ∑ i ∈ s, U i q e) v (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have u : limUnder pos0 (fun _ => (0:ℂ)) = 0 :=
      (tendsto_const_nhds (f := pos0) (x := (0:ℂ))).limUnder_eq
    simp [Terminal,u]
    exact tendsto_const_nhds.congr (fun _ => by simp [Triad.sample])
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (a i (Finset.mem_insert_self _ _)).add (ih fun j e => a j (Finset.mem_insert_of_mem e))

lemma tone_conj (v : ℝ) (hq : 0<q) : conj (tone v q) = tone (-v) q := by
  rw [tone,tone,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'),← ofReal_log hq.le,← Complex.exp_conj]
  simp [ix]

lemma Terminal.conj (hv : v ≠ 0) (a : Terminal F v A) (b : Terminal F (-v) B) :
    Terminal (fun q e => conj (F q e)) v (conj B) := by
  have t : ∀ᶠ q in pos0, Tendsto (fun e => conj (F q e)) pos0
      (𝓝 (conj (limUnder pos0 (F q)))) :=
    a.1.mono fun _ h => continuous_star.continuousAt.tendsto.comp h
  refine ⟨t.mono (fun _ h => by rw [h.limUnder_eq]; exact h),Triad.identify (B := conj A) hv ?_⟩
  have k := Terminal.waveform hv a b
  have l : Tendsto (fun q => conj (limUnder pos0 (F q) - (tone v q*A + tone (-v) q*B))) pos0
      (𝓝 (conj 0)) := continuous_star.continuousAt.tendsto.comp k
  rw [map_zero] at l
  apply l.congr'
  filter_upwards [t,self_mem_nhdsWithin] with q h hq
  rw [map_sub,map_add,map_mul,map_mul,tone_conj _ hq,tone_conj _ hq,neg_neg,h.limUnder_eq,add_comm]

end MWZ.ExchangeAbel
