module
public import Clock.OuterCut

/-! A fixed inner source window and the unbounded outer time. At the
future end the two branch fluxes cancel. The surviving initial surface
has zero Abel average, even at equal light and heavy momenta. -/
open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.OuterCut
open InIn

private lemma damp_zero {e : ℝ} (he : 0 < e) :
    Tendsto (damping e) atTop (𝓝 0) := by
  have f : Tendsto (fun t : ℝ => Real.exp (-e*t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 e he
  have g : Tendsto (fun t : ℝ => t * Real.exp (-e*t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 e he
  have h := f.ofReal.add (g.ofReal.const_mul (e:ℂ))
  simp only [ofReal_zero,mul_zero,add_zero] at h
  apply h.congr
  intro t
  rw [damping,ofReal_mul,ofReal_exp,ofReal_mul,ofReal_neg]
  ring

private lemma weight_int {R e : ℝ} (hR : 0 < R) (he : 0 < e) :
    IntegrableOn (weightAt e) (Ioi R) := by
  have h : IntegrableOn (fun x : ℝ => x * Real.exp (-e*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show (-1:ℝ) < 1 by norm_num) one_pos he
  have i := ((h.mono_set (Ioi_subset_Ioi hR.le)).ofReal.const_mul ((e:ℂ)^2))
  exact i.congr (Eventually.of_forall fun t => by
    change (e:ℂ)^2 * (↑(t * Real.exp (-e*t)) : ℂ) = weightAt e t
    simp only [weightAt,ofReal_mul,ofReal_exp,ofReal_neg,mul_assoc])

private lemma weight_mass {R e : ℝ} (hR : 0 < R) (he : 0 < e) :
    (∫ T in Ioi R, weightAt e T) = damping e R := by
  have s := integral_Ioi_of_hasDerivAt_of_tendsto' (f' := fun t => -weightAt e t)
    (a := R) (fun t _ => damping_deriv e t) (weight_int hR he).neg (damp_zero he)
  simpa only [integral_neg,zero_sub,neg_inj] using s

variable {r m : ℝ} (c : Cutoffs) (H : Vacuum r m) (F G : Wave)

/-- Resolve the future endpoint for each fixed past cutoff before taking
the Abel mean over past cutoffs. -/
def Reads (R : ℝ) (K : ℝ → ℝ → ℂ) (q : ℂ) : Prop :=
  ∃ L : Wave, (∀ T : ℝ, R ≤ T → Tendsto (K T) future (𝓝 (L T))) ∧
    (∀ e : ℝ, 0 < e → IntegrableOn (fun T => weightAt e T * L T) (Ioi R)) ∧
    Tendsto (fun e => ∫ T in Ioi R, weightAt e T * L T) (𝓝[>] 0) (𝓝 q)

lemma eval (H : Vacuum r m) {A B C D q : ℂ} {R : ℝ} {K : ℝ → ℝ → ℂ}
    (hR : 0 < R) (hm : m ≠ 0)
    (k : ∀ T : ℝ, R ≤ T → ∀ᶠ y in future,
      K T y = q + (initial H.kernel A B T - boundary H.kernel C D y)/(2*Δ m)) :
    Reads R K q := by
  let L := fun T => q + initial H.kernel A B T/(2*Δ m)
  have p (e T : ℝ) : weightAt e T * L T =
      weightAt e T * q + (weightAt e T * initial H.kernel A B T)/(2*Δ m) := by
    unfold L
    ring
  refine ⟨L,?_,?_,?_⟩
  · intro T ht
    have h := (((boundary_zero H.kernel C D hm).const_sub (initial H.kernel A B T)).div_const
      (2*Δ m)).const_add q
    rw [sub_zero] at h
    exact h.congr' ((k T ht).mono (fun _ eq => eq.symm))
  · intro e he
    simp only [p]
    exact ((weight_int hR he).mul_const q).add ((initial_int H A B hR he).div_const _)
  · have hd : Tendsto (fun e => damping e R) (𝓝[>] 0) (𝓝 1) := by
      have c : Continuous (fun e => damping e R) := by unfold damping;fun_prop
      simpa [damping] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have z := (hd.mul_const q).add ((initial_zero H A B hR).div_const (2*Δ m))
    rw [one_mul,zero_div,add_zero] at z
    apply z.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    simp only [p]
    rw [integral_add ((weight_int hR he).mul_const q) ((initial_int H A B hR he).div_const _),
      integral_mul_const,integral_div,weight_mass hR he]

/-- A two-branch heavy exchange with a fixed source window reduces to
one source integral on each branch. Both surfaces are accounted for. -/
theorem cut (hab : c.a ≤ c.b) (hf : Bulk.Reg F) (hg : Bulk.Reg G) (hm : m ≠ 0) :
    Reads (-c.a) (raw c H.kernel F G) (source c r m F G) := by
  apply eval H (A := inner c H.kernel.u F - inner c H.kernel.u G)
    (B := inner c H.kernel.v F - inner c H.kernel.v G)
    (C := inner c H.kernel.v F) (D := -inner c H.kernel.u G) (neg_pos.mpr c.ha) hm
  intro T ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds c.hb)]
    with y hy hy'
  exact finite c H.kernel F G hab hf hg ht (le_of_lt hy') hy

private def extend (F : Wave) : Wave := fun x => F (clip c.a c.b x)

private lemma clipped (hab : c.a ≤ c.b) (x : ℝ) : clip c.a c.b x ∈ Icc c.a c.b :=
  ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩

private lemma extend_eq (x : ℝ) (hx : x ∈ Icc c.a c.b) :
    extend c F x = F x := by simp [extend,clip,min_eq_left hx.2,max_eq_right hx.1]

private lemma extend_int (u : Wave) {x y : ℝ} (hx : x ∈ Icc c.a c.b) (hy : y ∈ Icc c.a c.b) :
    (∫ z in x..y, density u (extend c F) z) = (∫ z in x..y, density u F z) := by
  apply intervalIntegral.integral_congr
  intro z hz
  have h : z ∈ Icc c.a c.b :=
    ⟨(le_min hx.1 hy.1).trans hz.1,hz.2.trans (max_le hx.2 hy.2)⟩
  simp only [density,extend_eq c F z h]

private lemma raw_extend (D : Kernel r (Δ m)) (hab : c.a ≤ c.b) :
    raw c D (extend c F) (extend c G) = raw c D F G := by
  have a : c.a ∈ Icc c.a c.b := ⟨le_rfl,hab⟩
  have b : c.b ∈ Icc c.a c.b := ⟨hab,le_rfl⟩
  have p : ordered c.a c.b (forward (c.window 0 m) D (extend c G)) (extend c F) =
      ordered c.a c.b (forward (c.window 0 m) D G) F := by
    funext x
    have t := clipped c hab x
    simp only [ordered,forward,left,right,Cutoffs.window,extend_int c G _ a b,
      extend_int c F _ a t,extend_int c F _ t b]
  have n : ordered c.a c.b (backward (c.window 0 m) D (extend c F)) (extend c G) =
      ordered c.a c.b (backward (c.window 0 m) D F) G := by
    funext x
    have t := clipped c hab x
    simp only [ordered,backward,left,right,Cutoffs.window,extend_int c F _ a b,
      extend_int c G _ a t,extend_int c G _ t b]
  funext T y
  simp only [raw,p,n]

private lemma source_extend (r m : ℝ) (hab : c.a ≤ c.b) :
    source c r m (extend c F) (extend c G) = source c r m F G := by
  have mc (K W : Wave) :
      (c.window 0 m).mass (K * extend c W) = (c.window 0 m).mass (K * W) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change x ∈ uIcc c.a c.b at hx
    rw [uIcc_of_le hab] at hx
    simp only [Pi.mul_apply,extend_eq c W x hx]
  simp only [source,mc]

/-- Continuity on the actual source window suffices. No extension of
the physical interaction beyond that window enters either integral. -/
theorem cut_on (hab : c.a ≤ c.b) (hf : ContinuousOn F (Icc c.a c.b))
    (hg : ContinuousOn G (Icc c.a c.b)) (hm : m ≠ 0) :
    Reads (-c.a) (raw c H.kernel F G) (source c r m F G) := by
  have h {K : Wave} (hk : ContinuousOn K (Icc c.a c.b)) : Bulk.Reg (extend c K) :=
    (hk.comp_continuous (show Continuous (clip c.a c.b) by unfold clip;fun_prop)
      (clipped c hab)).continuousOn
  simpa only [raw_extend c F G H.kernel hab,source_extend c F G r m hab] using
    cut c H _ _ hab (h hf) (h hg) hm

end Clock.Bulk.SK.OuterCut
