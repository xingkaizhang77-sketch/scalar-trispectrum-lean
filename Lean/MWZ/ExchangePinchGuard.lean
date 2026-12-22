module
public import MWZ.ExchangeMixGreenClose
public import MWZ.ExchangeChargedWeight
public import MWZ.ExchangeChargedResult
/-! Estimates needed for derivatives of the Abel switch on a charged
hard vertex.  Two powers of the real switch parameter suffice even
for the highest time moment. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangePinch
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.ExchangeCarrier MWZ.ExchangeAbel
open MWZ.ExchangeSqueezed (PastTest Admits)

structure Early (H : ℝ → Wave) : Prop where
  past : ∀ e : ℝ, 0<e → Tendsto (H e) atBot (𝓝 0)
  int : ∀ e : ℝ, 0<e → IntegrableOn (H e) (Iic (-1))
  lim : Tendsto (fun e : ℝ => (e:ℂ)^2 * ∫ t in Iic (-1:ℝ), H e t) pos0 (𝓝 0)

def row (v : ℝ) (j : ℕ) (F : Wave) (e t : ℝ) :=
  (t:ℂ)^j*Bulk.power (Δ v) t*exp (e*t)*F t/(t:ℂ)^2

def Guard (F : Wave) := ∀ (v : ℝ) (j : ℕ), j ≤ 2 → Early (row v j F)

variable {T U : ℝ → Wave} {F G : Wave} {z w : ℂ} {v : ℝ}

lemma regulator_zero : Tendsto (fun e : ℝ => (e:ℂ)^2) pos0 (𝓝 0) := by
  simpa using ((continuous_ofReal.tendsto 0).pow 2).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

lemma ordinary (h : PastTest T) : Early T := by
  obtain ⟨_,t⟩ := h.lim
  exact ⟨h.past,h.int,by simpa only [zero_mul] using regulator_zero.mul t⟩

lemma Early.change (h : Early T) (k : ∀ e t, t≤ -1 → T e t=U e t) : Early U := by
  have g (e : ℝ) : T e =ᵐ[volume.restrict (Iic (-1))] U e :=
    (ae_restrict_mem measurableSet_Iic).mono fun t ht => k e t ht
  exact ⟨fun e he => (h.past e he).congr' ((eventually_le_atBot (-1:ℝ)).mono (k e)),
    fun e he => (h.int e he).congr (g e),h.lim.congr (fun e => by rw [integral_congr_ae (g e)])⟩

lemma Guard.change (h : Guard F) (k : ∀ t, t≤ -1 → F t = G t) : Guard G := by
  intro v j hj
  apply (h v j hj).change
  intro e t ht
  rw [row,row,k t ht]

lemma Guard.add (h : Guard F) (k : Guard G) : Guard (fun t => F t + G t) := by
  intro v j hj
  have a := h v j hj
  have b := k v j hj
  have l := a.lim.add b.lim
  rw [zero_add] at l
  have u : Early (fun e t => row v j F e t + row v j G e t) := by
    refine ⟨fun e he => ?_,fun e he => (a.int e he).add (b.int e he),l.congr' ?_⟩
    · simpa only [zero_add] using (a.past e he).add (b.past e he)
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [integral_add (a.int e he) (b.int e he),mul_add]
  apply u.change
  intro _ _ _
  unfold row
  ring

lemma Guard.scale (h : Guard F) (c : ℂ) : Guard (fun t => c * F t) := by
  intro v j hj
  have a := h v j hj
  have l := a.lim.const_mul c
  rw [mul_zero] at l
  have u : Early (fun e t => c * row v j F e t) := by
    refine ⟨fun e he => ?_,fun e he => (a.int e he).const_mul c,l.congr ?_⟩
    · simpa only [mul_zero] using (a.past e he).const_mul c
    intro e
    rw [integral_const_mul]
    ring
  apply u.change
  intro _ _ _
  unfold row
  ring

lemma Guard.sub (h : Guard F) (k : Guard G) : Guard (fun t => F t - G t) :=
  (h.add (k.scale (-1))).change (fun _ _ => by ring)

lemma mono_guard (n : ℕ) (hz : z.re≤0) (hw : w.re = 0) (hn : w≠0) :
    Guard (pw n z w) := by
  intro v j _
  have m : (Δ v+z).re < 3 := by
    rw [add_re,show (Δ v).re=3/2 by norm_num [Δ,ix]]
    linarith
  apply (ordinary (ExchangeSqueezed.past_mono (j+n+2) m hw hn)).change
  intro e t ht
  have x := ExchangeAbel.neg ht
  have r : Bulk.power (Δ v+z) t = Bulk.power (Δ v) t * Bulk.power z t :=
    cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr x).ne')
  simp only [ExchangeAbel.entry,pw,row,r,add_mul,exp_add,pow_add]
  field_simp [ofReal_ne_zero.mpr x.ne]

lemma exp_envelope {j : ℕ} (hj : j≤2) {e t : ℝ} (he : 0<e) (ht : t≤ -1) :
    ‖(e:ℂ)^2 * (t:ℂ)^j * exp (e*t)‖ ≤ 2 := by
  have h := ExchangeAbel.neg ht
  have a : 1≤ -t := by linarith
  have b := Real.pow_div_factorial_le_exp (e*(-t)) (by positivity) 2
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_real,norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos he,abs_of_neg h,norm_exp,mul_re,ofReal_re,ofReal_re,
    ofReal_im,zero_mul,sub_zero,show e*t= -(e*(-t)) by ring,Real.exp_neg]
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a hj) (sq_nonneg e)).trans
  rw [← mul_pow]
  norm_num at b
  rw [mul_neg,neg_sq];linarith

theorem rest_guard {C : ℝ} (h : Reg F)
    (b : ∀ t, t≤ -1 → ‖F t‖*(-t) ≤ C) : Guard F := by
  intro v j hj
  let H : Wave := fun t => (t:ℂ)^2 * F t
  have g : Growth H 1 C := by
    refine ⟨(continuous_ofReal.pow 2).continuousOn.mul h,?_,?_⟩
    · exact le_trans (by simp) (b (-1) le_rfl)
    intro t ht
    have l := ExchangeAbel.neg ht
    simp only [H,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg l,Real.rpow_one]
    exact le_trans (le_of_eq (show _ = ‖F t‖*(-t)*(-t) by ring))
      (mul_le_mul_of_nonneg_right (b t ht) (neg_nonneg.mpr l.le))
  have k : (Δ v).re+1-4 < -1 := by norm_num [Δ,ix]
  have i (e : ℝ) (he : 0<e) := g.integrable j (Δ v) (w:=e) he
  suffices u : Early (fun e : ℝ => entry j (Δ v) e H) by
    apply u.change
    intro _ t ht
    simp only [entry,pw,H,row]
    field_simp [ofReal_ne_zero.mpr (ExchangeAbel.neg ht).ne]
  refine ⟨fun e he => g.decay j 4 (Δ v) (w:=e) he,i,?_⟩
  let f : ℝ → Wave := fun e t => (e:ℂ)^2*entry j (Δ v) e H t
  have q : Tendsto (fun e => ∫ t in Iic (-1:ℝ), f e t) pos0 (𝓝 (∫ _ in Iic (-1:ℝ), (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.mono self_mem_nhdsWithin (fun e he => ((i e he).const_mul _).aestronglyMeasurable))
      ?_ (((past_rpow k).const_mul C).const_mul 2) ?_
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      have r := low_bound (z:=Δ v) (w:=0) g ht le_rfl
      have l := mul_le_mul (exp_envelope hj he ht) r (norm_nonneg _) (by norm_num)
      apply le_trans (le_of_eq ?_) l
      rw [← norm_mul]
      unfold f entry pw
      simp only [zero_mul,exp_zero,pow_zero]
      congr 1
      ring
    refine .of_forall fun t => ?_
    have d : Continuous (fun e => f e t) := by unfold f entry pw;fun_prop
    simpa [f] using d.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  simpa only [f,integral_zero,integral_const_mul] using q

end MWZ.ExchangePinch
