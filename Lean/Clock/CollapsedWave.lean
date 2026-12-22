module
public import Clock.Paper

/-! The local difference-frequency signal, including its same-branch part.
The ordered projection acts on the complex orientation before the two
orientations are added. The momentum ratio can vary with the mass scale. -/
open Complex Filter
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

/-- Label the two hard pairs so that the second has the larger energy.
Use the complex power of their energy ratio from the projected mode.
Here h is the independent dilation parameter of the ordered projection. -/
def collapsedWave (α c l m R : ℝ) (j : ℕ) (h : ℝ) : Reg := fun ε r =>
  let p := hard α c l m (-m)
  let T := (↑(max R R⁻¹) : ℂ) ^ ix p.w *
    Ordered.oriented p j (normSq (BD.late m)) (normSq (BD.late (-m))) h ε r
  ↑(8*m/Real.pi)*(T + conj T)

/-- Same-branch weight in the units of (3.32). -/
def sineCoeff (d l m : ℝ) : ℝ :=
  8/Real.pi * normSq (V d (ix l) (Δ (-m)) * J (l-m))

/-- The difference-frequency part of the local signal at finite mass. -/
def localWave (c l m R : ℝ) : ℝ :=
  cosineCoeff (1-c) l m * Real.cos ((l-m)*Real.log R) -
    sineCoeff (1-c) l m * Real.sin ((l-m)*|Real.log R|)

private lemma pair_phase (w R : ℝ) (hR : 0 < R) :
    (↑(max R R⁻¹) : ℂ) ^ ix w = cis (w*|Real.log R|) := by
  have hp : 0 < max R R⁻¹ := hR.trans_le (le_max_left _ _)
  have e : Real.log (max R R⁻¹) = |Real.log R| := by
    rcases le_total R 1 with h | h
    · rw [max_eq_right (h.trans ((one_le_inv₀ hR).mpr h)),Real.log_inv,
        abs_of_nonpos (Real.log_nonpos hR.le h)]
    · rw [max_eq_left ((inv_le_one_of_one_le₀ h).trans h),abs_of_nonneg (Real.log_nonneg h)]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'), ← ofReal_log hp.le,e,
    show ↑|Real.log R| * ix w = ix (w*|Real.log R|) by simp only [ix,ofReal_mul];ring]
  exact (show ∀ a, Complex.exp (ix a) = cis a by
    intro a; apply Complex.ext <;> simp [ix,cis]) _

private lemma pair_cos (w x : ℝ) : Real.cos (w*|x|) = Real.cos (w*x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,mul_neg,Real.cos_neg]

/-- Complex oriented coefficient, before any real-part operation. -/
private def orientedCoeff (c l m : ℝ) : ℂ :=
  (BD.thermal m : ℂ) * InIn.coeff l m *
    ↑(normSq (V (↑(1-c : ℝ)) (ix l) (Δ (-m))*J (l-m)))

private lemma oriented_eval (α c l m : ℝ) (j : ℕ) (ha : α ≠ 0) (hm : 0 < m) :
    let p := hard α c l m (-m)
    let a := normSq (BD.late m)
    let b := normSq (BD.late (-m))
    ∃ F : Wave, (∀ h : ℝ, 0 < h → Evaluates (Ordered.oriented p j a b h) (F h)) ∧
      Tendsto F (𝓝[>] 0) (𝓝 (orientedCoeff c l m)) := by
  intro p a b
  have hw : p.w = l-m := by simp [p,hard_match,line,sub_eq_add_neg]
  have hc : p.coeff = V (↑(1-c : ℝ)) (ix l) (Δ (-m))*J (l-m) := by
    rw [show p = _ from hard_match α c l m (-m),line_coeff _ _ _ _ _ ha (neg_sq _),
      ← sub_eq_add_neg]
  have he : Evaluates (channel p p a b) (orientedCoeff c l m) := by
    have h := (channel_eval p p 1 (decay m^2)).scale (BD.thermal m)
    rw [hw,(weight_eq l m).1,hc,mul_conj,← mul_assoc] at h
    apply h.congr
    intro ε r _ _
    simp only [channel,a,b,BD.late_low,BD.late_norm _ hm]
    push_cast
    ring
  obtain ⟨G,hg,ht⟩ := Ordered.readout_zero p j a b (-p.w)
  let A := Ordered.amplitude (j+5) (-p.w) G
  refine ⟨fun h => orientedCoeff c l m + A h,?_,by simpa [A] using ht.const_add (orientedCoeff c l m)⟩
  intro h hh
  have t : Evaluates (fun e r => Ordered.tested p j a b h e r /
      (Ordered.detect (j+5) (Δ (-p.w)) * (h:ℂ)^(Δ (-p.w)))) (A h) := by
    simp only [A,Ordered.amplitude,div_eq_inv_mul]
    exact (hg h hh).scale _
  apply (he.add t).congr
  intro e r hr hs
  simp only [Ordered.oriented,add_div,inin_eq _ _ _ _ _ _ _ hr hs]
  simp_rw [mul_comm _ (channel p p a b e r)]
  exact congrArg (· + _) (Ordered.calibration (j+5) (-p.w) (channel p p a b e r) hh).symm

private lemma combine (c l m R : ℝ) (hm : 0 < m) :
    let T := cis ((l-m)*|Real.log R|) * orientedCoeff c l m
    ↑(8*m/Real.pi)*(T + conj T) = (↑(localWave c l m R) : ℂ) := by
  have hd : 0 < 1 - decay m ^ 2 := by
    rw [decay,← Real.exp_nat_mul,sub_pos,Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos (mul_pos Real.pi_pos hm))
  simp only [orientedCoeff,InIn.coeff,localWave,sineCoeff,cosineCoeff,BD.thermal]
  apply Complex.ext
  · simp only [mul_re,add_re,mul_im,conj_re,conj_im,add_im,I_im,I_re,ofReal_re,ofReal_im,cis,
      zero_mul,mul_zero,one_mul,sub_zero,zero_add,add_zero,pair_cos]
    field_simp
    ring
  · simp only [mul_im,add_im,conj_im,ofReal_im,add_neg_cancel,mul_zero,zero_mul,add_zero]

/-- Keep the complex orientation through the time cutoffs, Abel limit
and ordered correction. Only the last step adds the opposite orientation. -/
theorem collapsed_wave_eval (α c l m R : ℝ) (j : ℕ) (ha : α ≠ 0) (hm : 0 < m) (hR : 0 < R) :
    ∃ F : Wave, (∀ h, 0 < h → Evaluates (collapsedWave α c l m R j h) (F h)) ∧
      Tendsto F (𝓝[>] 0) (𝓝 (↑(localWave c l m R) : ℂ)) := by
  obtain ⟨F,hf,ht⟩ := oriented_eval α c l m j ha hm
  let z := (↑(max R R⁻¹) : ℂ) ^ ix (hard α c l m (-m)).w
  let k := (↑(8*m/Real.pi) : ℂ)
  refine ⟨fun h => k*(z*F h + conj (z*F h)),?_,?_⟩
  · intro h hh
    have g := (hf h hh).scale z
    exact (g.add g.bar).scale k
  · have g := ht.const_mul z
    have b : Tendsto (fun h => conj (z*F h)) (𝓝[>] 0) (𝓝 (conj (z*orientedCoeff c l m))) :=
      continuous_star.continuousAt.tendsto.comp g
    have e : z = cis ((l-m)*|Real.log R|) := by
      rw [show z = _ from pair_phase _ _ hR]
      simp [hard_match,line,sub_eq_add_neg]
    rw [← combine c l m R hm]
    exact e ▸ (g.add b).const_mul k


/-- The same-branch coefficient carries one factor exp(-π(λ−μ)).
This conclusion uses both the hard integral and the large-mass vertex. -/
theorem sineCoeff_limit (d l m : ℝ) (hm : 0 < m) (hl : m < l) :
    Tendsto (fun n : ℝ => sineCoeff d (n*l) (n*m)) atTop (𝓝 0) := by
  have top : Tendsto (fun n : ℝ => n*(l-m)) atTop atTop :=
    tendsto_id.atTop_mul_const (sub_pos.mpr hl)
  have v := continuous_normSq.continuousAt.tendsto.comp (vertexLimit d l m hm hl)
  have g := (v.mul ((decay_zero.comp top).mul (scaled_limit.comp top))).const_mul (8/Real.pi)
  rw [zero_mul,mul_zero,mul_zero] at g
  apply g.congr
  intro n
  simp only [Function.comp_apply,sineCoeff,normSq_mul,mul_sub,unscale]

private lemma times_bounded {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ n, |g n| ≤ 1) :
    Tendsto (fun n => f n*g n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero (fun _ => abs_nonneg _) _ ((tendsto_zero_iff_abs_tendsto_zero _).mp hf)
  intro n
  simp only [Function.comp_apply,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg n)

/-- In the order of the projected calculation, remove time cutoffs and
Abel damping, take h → 0⁺, then scale both frequencies by n. The error
is absolute, including at amplitude and cosine zeros. -/
theorem collapsed_wave (α c l m : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l)
    (j : ℕ) (R : ℝ → ℝ) (hR : ∀ n, 0 < n → 0 < R n) :
    (∀ n : ℝ, 0 < n → ∃ F : Wave,
      (∀ h, 0 < h → Evaluates (collapsedWave α c (n*l) (n*m) (R n) j h) (F h)) ∧
      Tendsto F (𝓝[>] 0) (𝓝 (↑(localWave c (n*l) (n*m) (R n)) : ℂ))) ∧
    Tendsto (fun n : ℝ => localWave c (n*l) (n*m) (R n) -
      amplitude (1-c) l m ^ 2 * Real.cos ((n*l-n*m)*Real.log (R n))) atTop (𝓝 0) := by
  refine ⟨fun n hn => collapsed_wave_eval α c _ _ _ j ha (mul_pos hn hm) (hR n hn),?_⟩
  have hc := ((largeMass (1-c) l m hm hl).1).sub_const (amplitude (1-c) l m ^ 2)
  rw [sub_self] at hc
  have a := times_bounded (g := fun n => Real.cos ((n*l-n*m)*Real.log (R n))) hc
    (fun _ => Real.abs_cos_le_one _)
  have b := times_bounded (g := fun n => Real.sin ((n*l-n*m)*|Real.log (R n)|))
    (sineCoeff_limit (1-c) l m hm hl) (fun _ => Real.abs_sin_le_one _)
  have t := a.sub b
  rw [sub_zero] at t
  apply t.congr
  intro n
  unfold localWave
  ring


/-- Scan h = 1/R at fixed mass. In the rectangular term keep the charged
vertex and heavy mode powers separate. Divide the sum of the two tested
integrals by the dilation eigenvalue and the real envelope only. -/
def scanOrientation (α c l m : ℝ) (j : ℕ) (h : ℝ) : Reg := fun ε r =>
  let p := hard α c l m (-m)
  let a := normSq (BD.late m)
  let b := normSq (BD.late (-m))
  (Ordered.test (j+5) (fun x => (↑(x^((3:ℝ)/2)) : ℂ) * (x:ℂ)^(-ix l) * (x:ℂ)^ix m *
    inin p p (1/x) a b ε r) h + Ordered.tested p j a b h ε r) /
    (Ordered.detect (j+5) (Δ (-p.w)) * ↑(h^((3:ℝ)/2)))

def collapsedScan (α c l m : ℝ) (j : ℕ) (h : ℝ) : Reg := fun ε r =>
  let T := scanOrientation α c l m j h ε r
  ↑(8*m/Real.pi)*(T + conj T)

private lemma test_eq {f g : Wave} (he : ∀ x, 0 < x → f x = g x)
    (d : ℕ) {h : ℝ} (hh : 0 < h) : Ordered.test d f h = Ordered.test d g h := by
  induction d generalizing h with
  | zero => exact he _ hh
  | succ d ih => rw [Ordered.test,Ordered.test,ih (mul_pos (by norm_num) hh),ih hh]

private lemma scan_factor (α c l m : ℝ) (j : ℕ) {h : ℝ} (hh : 0 < h) (ε r : ℝ) :
    let p := hard α c l m (-m)
    let a := normSq (BD.late m)
    let b := normSq (BD.late (-m))
    scanOrientation α c l m j h ε r =
      (h:ℂ)^ix (-(l-m)) * Ordered.oriented p j a b h ε r := by
  intro p a b
  have hw : p.w = l-m := by simp [p,hard_match,line,sub_eq_add_neg]
  have pw (x : ℝ) (hx : 0 < x) :
      (↑(x^((3:ℝ)/2)) : ℂ) * (x:ℂ)^(-ix l) * (x:ℂ)^ix m = (x:ℂ)^Δ (-p.w) := by
    have hn := ofReal_ne_zero.mpr hx.ne'
    rw [ofReal_cpow hx.le,← cpow_add _ _ hn,← cpow_add _ _ hn,hw]
    congr 1
    simp only [Δ,ix,ofReal_div,ofReal_ofNat,ofReal_neg,ofReal_sub]
    ring
  have he := test_eq (f := fun x => (↑(x^((3:ℝ)/2)) : ℂ) * (x:ℂ)^(-ix l) * (x:ℂ)^ix m *
      inin p p (1/x) a b ε r)
    (g := fun x => (x:ℂ)^Δ (-p.w) * inin p p (1/x) a b ε r)
    (fun x hx => by rw [pw x hx]) (j+5) hh
  have ph : (h:ℂ)^Δ (-p.w) = ↑(h^((3:ℝ)/2)) * (h:ℂ)^ix (-(l-m)) := by
    rw [hw,Δ,cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'),ofReal_cpow hh.le]
    push_cast
    rfl
  have nz : (h:ℂ)^ix (-(l-m)) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hh.ne'))
  simp only [scanOrientation,Ordered.oriented]
  rw [he,ph,← mul_assoc,div_mul_eq_div_div _ _ ((h:ℂ)^ix (-(l-m))),mul_div_cancel₀ _ nz]

/-- The ordered, momentum-dependent integral itself tracks the entire
finite-mass difference-frequency wave as h = 1/R tends to zero. -/
theorem collapsed_scan (α c l m : ℝ) (j : ℕ) (ha : α ≠ 0) (hm : 0 < m) :
    ∃ F : Wave, (∀ h, 0 < h → Evaluates (collapsedScan α c l m j h) (F h)) ∧
      Tendsto (fun h => F h - (↑(localWave c l m h⁻¹) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F,hf,ht⟩ := oriented_eval α c l m j ha hm
  let z := fun h : ℝ => (h:ℂ)^ix (-(l-m))
  let k := (↑(8*m/Real.pi) : ℂ)
  refine ⟨fun h => k*(z h*F h + conj (z h*F h)),?_,?_⟩
  · intro h hh
    have g : Evaluates (scanOrientation α c l m j h) (z h*F h) :=
      ((hf h hh).scale (z h)).congr fun ε r _ _ => (scan_factor α c l m j hh ε r).symm
    exact (g.add g.bar).scale k
  let D := fun h => z h*(F h - orientedCoeff c l m)
  have hd : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have t := ht.sub_const (orientedCoeff c l m)
    rw [sub_self] at t
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_zero_iff_norm_tendsto_zero.mp t).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp [D,z,norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp hh),ix]
  have hb : Tendsto (fun h => conj (D h)) (𝓝[>] 0) (𝓝 (conj (0:ℂ))) :=
    continuous_star.continuousAt.tendsto.comp hd
  have t := (hd.add hb).const_mul k
  rw [map_zero,add_zero,mul_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with h hh he
  have hp := Set.mem_Ioi.mp hh
  have e : cis ((l-m)*|Real.log h⁻¹|) = z h := by
    rw [← pair_phase _ _ (inv_pos.mpr hp),inv_inv,
      max_eq_left (he.le.trans ((one_le_inv₀ hp).mpr he.le)),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_pos.mpr hp).ne'),
      ← ofReal_log (inv_pos.mpr hp).le,Real.log_inv]
    unfold z
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'), ← ofReal_log hp.le]
    simp only [ix, ofReal_neg, neg_mul, mul_neg]
  simp only [← combine c l m h⁻¹ hm,e,D,k,mul_sub,map_sub]
  ring

end Clock.Paper
