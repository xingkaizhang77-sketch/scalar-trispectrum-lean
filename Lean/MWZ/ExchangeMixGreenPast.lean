module
public import MWZ.ExchangeMixGreenDefs
public import MWZ.ExchangeCarrierFeed

/-! Abel moments of the fixed hard pair.  It is important to keep the
frequency of the full hard response in this step. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window (Model)
open MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeCarrier MWZ.ExchangeAbel

structure PastTest (H : ℝ → Wave) : Prop where
  past : ∀ e : ℝ, 0<e → Tendsto (H e) atBot (𝓝 0)
  int : ∀ e : ℝ, 0<e → IntegrableOn (H e) (Iic (-1))
  lim : ∃ l : ℂ, Tendsto (fun e => ∫ t in Iic (-1:ℝ), H e t) pos0 (𝓝 l)

def amp (v : ℝ) (U : ℝ → Wave) (e t : ℝ) :=
  exp (e*t) * Bulk.power (Δ v) t * U 0 t / (t:ℂ)^2

def signalMom (P : Bool → Wave) (R v : ℝ) (a : Bool) (j : ℕ) :=
  amp v (feed (fun _ => R) (fun _ => R) (fun _ => 1) a j (fun t => conj (P (!a) t)))

variable {T U : ℝ → Wave} {w z : ℂ} {v R : ℝ} {p : Model} {P : Bool → Wave}

lemma PastTest.change (h : PastTest T) (k : ∀ e t, t<0 → T e t=U e t) : PastTest U := by
  have g (e : ℝ) : T e =ᵐ[volume.restrict (Iic (-1))] U e :=
    (ae_restrict_mem measurableSet_Iic).mono fun t ht => k e t (ExchangeAbel.neg ht)
  obtain ⟨l,f⟩ := h.lim
  exact ⟨fun e he => (h.past e he).congr' ((eventually_lt_atBot (0:ℝ)).mono (k e)),
    fun e he => (h.int e he).congr (g e),l,f.congr (fun e => integral_congr_ae (g e))⟩

lemma PastTest.add (h : PastTest T) (k : PastTest U) :
    PastTest (fun e t => T e t + U e t) := by
  obtain ⟨_,f⟩ := h.lim
  obtain ⟨_,g⟩ := k.lim
  refine ⟨fun e he => ?_,fun e he => (h.int e he).add (k.int e he),_,(f.add g).congr' ?_⟩
  · simpa only [zero_add] using (h.past e he).add (k.past e he)
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [integral_add (h.int e he) (k.int e he)]

lemma PastTest.scale (h : PastTest T) (c : ℂ) : PastTest (fun e t => c*T e t) := by
  obtain ⟨_,f⟩ := h.lim
  refine ⟨fun e he => ?_,fun e he => (h.int e he).const_mul c,_,(f.const_mul c).congr ?_⟩
  · simpa only [mul_zero] using (h.past e he).const_mul c
  intro e
  rw [integral_const_mul]

lemma past_mono (n : ℕ) (hz : z.re<3) (hw : w.re=0) (hn : w ≠ 0) :
    PastTest (fun e => entry n z (e+w) (fun _ => 1)) := by
  obtain ⟨L,f,_⟩ := plain_reads n z hz (K:=fun _ => w) (fun _ => hw) tendsto_const_nhds hn
  obtain ⟨q,g⟩ := f.exists
  have d (e : ℝ) (he : 0<e) : 0<((e:ℂ)+w).re := by simpa [hw]
  exact ⟨fun e he => low_const.decay n 4 z (d e he),
    fun e he => low_const.integrable n z (d e he),L q,g⟩

lemma past_rest (v : ℝ) {C : ℝ} (u : Residue U C) : PastTest (amp v U) := by
  let T : Wave := fun t => (t:ℂ)^2 * U 0 t
  have h : Growth T 1 C := by
    refine ⟨(continuous_ofReal.pow 2).continuousOn.mul (u.regular 0),?_,?_⟩
    · exact le_trans (by simp) (u.small 0 (-1) le_rfl)
    intro t ht
    have l := ExchangeAbel.neg ht
    simp only [T,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_neg l,Real.rpow_one]
    exact le_trans (le_of_eq (show _ = ‖U 0 t‖*(-t)*(-t) by ring))
      (mul_le_mul_of_nonneg_right (u.small 0 t ht) (neg_nonneg.mpr l.le))
  have r : (Δ v).re+1 < 3 := by norm_num [Δ,ix]
  have d : Tendsto (fun e : ℝ => (e:ℂ)) pos0 (𝓝 0) := by
    simpa using continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
  have b : PastTest (fun e : ℝ => entry 0 (Δ v) e T) :=
    ⟨fun e he => h.decay 0 4 (Δ v) (w:=e) he,
      fun e he => h.integrable 0 (Δ v) (w:=e) he,_,low_tendsto h r d
        (Eventually.mono self_mem_nhdsWithin fun _ he => (mem_Ioi.mp he).le)⟩
  apply b.change
  intro e t ht
  simp only [entry,pw,T,amp,pow_zero]
  field_simp [ofReal_ne_zero.mpr ht.ne]

lemma past_stable (v : ℝ) {K : Wave} (h : (K 0).re=0) (hk : K 0 ≠ 0) :
    ExchangeCarrier.Stable (fun U => PastTest (amp v U)) K where
  add a b := (a.add b).change (fun _ _ _ => by unfold amp;ring)
  change u k := u.change (fun e t ht => by unfold amp;rw [k 0 t ht])
  rest u := past_rest v u
  basis {z N} hz _ n := by
    have m : (Δ v+z).re < 3 := by norm_num [Δ,ix,hz]
    apply ((past_mono (n+2) m h hk).scale (N 0)).change
    intro e t ht
    have r : Bulk.power (Δ v+z) t = Bulk.power (Δ v) t * Bulk.power z t :=
      cpow_add _ _ (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne')
    simp only [entry,pw,amp,r,add_mul,exp_add,pow_add]
    field_simp [ofReal_ne_zero.mpr ht.ne]

theorem signal_past (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R) (a : Bool)
    (v : ℝ) {j : ℕ} (hj : j ≤ 2) : PastTest (signalMom P R v a j) := by
  let K := twist a (fun _ => R) (fun _ => R)
  have h : (K 0).re=0 := by cases a <;> simp [K,twist,speed,Dyson.branchSign]
  have d : K 0 ≠ 0 := mul_ne_zero (by cases a <;> simp [speed,Dyson.branchSign])
    (ofReal_ne_zero.mpr (add_pos hR hR).ne')
  have g : Scales (fun _ => R) (fun _ => 1) :=
    ⟨⟨tendsto_const_nhds,tendsto_const_nhds⟩,R,max R 1,hR,
      fun _ => ⟨le_rfl,le_max_left _ _,by simp⟩⟩
  exact (past_stable v h d).profile g tendsto_const_nhds hp ha hj

end MWZ.ExchangeSqueezed
