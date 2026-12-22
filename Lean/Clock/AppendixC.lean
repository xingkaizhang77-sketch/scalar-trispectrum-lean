module
public import Clock.SharedWave

/-! The two projected squeezed branches in Appendix C. The two diagrams
are read separately on common finite windows. The hard mixing uses the
shifted field, including its local insertion and both assignments. The
orientation sum is performed only after adding the two complex waves. -/
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Paper.AppendixC
open InIn Bulk.SK PairFlux

inductive Diagram | a | b | total

/-- Select a graph before removing the cutoffs. -/
def hardPart (D : Diagram) (α c l m y : ℝ) : Bulk.Cutoffs → ℂ :=
  if h : α ≠ 0 ∧ y ≠ 0 ∧ y^2 = m^2 then
    let L := BD.Schlafli.vacuum (show (0:ℝ) < 1/2 by norm_num) h.2.1
    let d := (↑(1-c:ℝ):ℂ)
    let H := conj (χ α l m)/α
    let e := (dictionary α l m y h.1 h.2.2).2.2.1
    match D with
    | .a => fun w => stripped l L.kernel PairFlux.direct w -
        Bulk.quartic d*H*stripped l L.kernel contraction w
    | .b => fun w =>
        let j := stripped l L.kernel (shiftedIntegral d H e) w;
        -Bulk.cubic d l * (j+j)
    | .total => hardVertex l L d H e
  else 0

def branch (D : Diagram) (α c l m y P : ℝ) : Reg := fun e a =>
  BD.bothLower α (1-c) l m y e (a/P) (a⁻¹/P) *
    softAt (1/P) l y (-1) * I * observation (hardPart D α c l m y) e a

def kernels (D : Diagram) (α Λ c l m k₁ k₂ k₃ : ℝ) : Reg :=
  let p := (k₁+k₂)/k₃
  orientations (squeezedNorm α Λ k₁ k₂ k₃) fun e a =>
    branch D α c l m (-m) p e a + branch D α c l m m p e a

/-- The two pairs of vertex weights in (C.2) and (C.4), and
the combined factor in (C.6). -/
def weight (D : Diagram) (α c l m y : ℝ) : ℂ :=
  let (a,b,j,k) := printed α c l m y
  match D with
  | .a => a+b
  | .b => j+k
  | .total => V (↑(1-c:ℝ)) (ix l) (Δ y)

def coef (D : Diagram) (α c l m y : ℝ) : ℂ :=
  c * BD.g l m y * weight D α c l m y * (Clock.sk (l+y) * J (l+y))

def oscillatory (p w : ℝ) (A : ℂ) :=
  ‖A‖ * p^(-(3/2:ℝ)) * Real.cos (w * Real.log p - A.arg)

def signal (D : Diagram) (α Λ c l m k₁ k₂ k₃ : ℝ) :=
  let p := (k₁+k₂)/k₃
  α^2*(k₁+k₂)^3/(2*Λ^3*(k₁*k₂*k₃)^3) *
    (oscillatory p (l-m) (coef D α c l m (-m)) +
     oscillatory p (l+m) (coef D α c l m m))

variable {α Λ c l m y P k₁ k₂ k₃ : ℝ}

theorem add_coef (ha : α ≠ 0) (hy : y^2 = m^2) :
    coef .a α c l m y + coef .b α c l m y = coef .total α c l m y := by
  obtain ⟨hz,ht,hh,_⟩ := dictionary α l m y ha hy
  simp only [coef,weight,printed_match α c l m y ha hy,
    ← vertex_eq (↑(1-c:ℝ)) hz ht hh,vertex]
  ring

theorem hard_read (D : Diagram) (ha : α ≠ 0) (hn : y ≠ 0) (hy : y^2 = m^2) :
    Reads (hardPart D α c l m y) (weight D α c l m y * PairFlux.contact (l+y) (1/2)) := by
  let L := BD.Schlafli.vacuum (show (0:ℝ) < 1/2 by norm_num) hn
  let d := (↑(1-c:ℝ):ℂ)
  let H := conj (χ α l m)/α
  have e := (dictionary α l m y ha hy).2.2.1
  rw [hardPart,dite_eq_left ⟨ha,hn,hy⟩]
  simp only [weight,printed_match α c l m y ha hy]
  cases D with
  | a =>
    convert (read_direct l L).add (read_C l L d H) using 1
    · ext w : 1
      simp only [Pi.add_apply,d,H,L]
      ring
    · unfold d H
      ring
  | b =>
    convert (read_M l L hn d).add (read_N l L hn d H e) using 1
    · ext w : 1
      simp only [Pi.add_apply,d,H,L,stripped,PairFlux.pair,Pi.smul_apply,smul_eq_mul,extraMix]
      ring
    · unfold d H
      ring
  | total => exact read_vertex l L hn d H e

theorem soft_eval (ha : α ≠ 0) (hl : 0 < l) (hm : 0 < m) (hp : 0 < P) :
    Evaluates (fun e a => BD.bothLower α (1-c) l m y e (a/P) (a⁻¹/P)) (c * BD.g l m y) := by
  have ht : Tendsto (fun a => a/P) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).div_const P
    filter_upwards [self_mem_nhdsWithin] with x h using div_pos (Set.mem_Ioi.mp h) hp
  have hb : Tendsto (fun a : ℝ => a⁻¹/P) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).atTop_mul_const (inv_pos.mpr hp)
  refine ⟨BD.both α (1-c) l m y,fun e he =>
    BD.bothLower_limit _ _ _ _ _ e hm.ne' he ht hb,?_⟩
  have h := (BD.soft_eval l m y hl).add (BD.derivative_mixing α (1-c) l m y ha hl)
  rw [show BD.g l m y + -(↑(1-c:ℝ):ℂ) * BD.g l m y = c * BD.g l m y by push_cast; ring] at h
  exact h

theorem branch_eval (D : Diagram) (ha : α ≠ 0) (hl : 0 < l) (hm : 0 < m)
    (hn : y ≠ 0) (hy : y^2 = m^2) (hp : 0 < P) :
    Evaluates (branch D α c l m y P) (phasePower P l (-y) * coef D α c l m y) := by
  have k := ((soft_eval (c := c) (y := y) ha hl hm hp).mul
    (hard_read (c := c) (l := l) D ha hn hy).2).scale (phasePower P l (-y)*I)
  have h : I * PairFlux.contact (l+y) (1/2) = Clock.sk (l+y) * J (l+y) := by
    norm_num [PairFlux.contact,show (1/2+1/2:ℝ)=1 by norm_num,Clock.sk,angle]
    ring
  unfold coef
  rw [← h]
  convert k using 1
  · funext e a
    rw [branch,← soft_phase hp,neg_neg]
    ring
  · ring

theorem projected (D : Diagram) (ha : α ≠ 0) (hl : 0 < l) (hm : 0 < m) (hp : 0 < P) :
    Evaluates (fun e a => branch D α c l m (-m) P e a + branch D α c l m m P e a)
      (phasePower P l m * coef D α c l m (-m) +
       phasePower P l (-m) * coef D α c l m m) := by
  simpa only [neg_neg] using
    (branch_eval D ha hl hm (neg_ne_zero.mpr hm.ne') (neg_sq _) hp).add
      (branch_eval D ha hl hm hm.ne' rfl hp)

lemma wave_re (p l y : ℝ) (A : ℂ) :
    (phasePower p l y * A).re = oscillatory p (l-y) A := by
  let θ := (l-y)*Real.log p
  have b : exp (-ix θ) = conj (cis θ) := by
    apply Complex.ext <;> simp [exp_re,exp_im,ix,cis]
  change (↑(p^(-(3/2:ℝ))) * exp (-ix θ) * A).re = ‖A‖ * _ * Real.cos (θ-A.arg)
  rw [mul_assoc,mul_comm _ A,b,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,oscillation]
  ring

/-- (C.3), (C.5), and (C.7) including zero coefficients, at and on
both sides of the crossing. The projection uses equal hard momenta in
the vertex and retains the individual external leg normalizations. -/
theorem finite (D : Diagram) (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : 0 < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) :
    Evaluates (kernels D α Λ c l m k₁ k₂ k₃) (signal D α Λ c l m k₁ k₂ k₃) := by
  have hp : 0 < (k₁+k₂)/k₃ := by positivity
  have h := projected (c := c) D ha hl hm hp
  convert (h.add h.bar).scale ((squeezedNorm α Λ k₁ k₂ k₃:ℂ)/2) using 1
  · rfl
  rw [Complex.add_conj,add_re,wave_re,wave_re,sub_neg_eq_add,squeezed_norm _ _ _ _ _ hΛ h₁ h₂ h₃]
  simp only [signal,ofReal_mul,ofReal_add,ofReal_ofNat]
  ring

/-- The amplitude suppression exponent after removing π. -/
def gap (l m y : ℝ) := (m + |l+y| - l)/2

lemma gaps (hl : 0 < l) (hm : 0 < m) :
    gap l m m = m ∧ gap l m (-m) = max (m-l) 0 := by
  simp only [gap,abs_of_pos (add_pos hl hm),← sub_eq_add_neg]
  refine ⟨by ring,?_⟩
  rcases le_total m l with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring

private lemma soft_rate (hl : 0 < l) (hm : 0 < m) (h : l ≠ m) (hy : y=m ∨ y= -m) :
    Tendsto (fun n : ℝ => n^4 * normSq (BD.g (n*l) (n*m) (n*y)) /
      decay (n*gap l m y)^2) atTop (𝓝 (BD.G l m)) := by
  have hp : 0 < l+m := add_pos hl hm
  have hd : l-m ≠ 0 := sub_ne_zero.mpr h
  have hw : 0 < |l+y| := abs_pos.mpr (by
    rcases hy with rfl|rfl
    · exact hp.ne'
    · exact (sub_eq_add_neg l m) ▸ hd)
  have v := (((BD.damp hl).const_sub 1).const_mul (Real.pi*l/(2*m))).div
    (((((BD.damp hm).const_sub 1).mul ((BD.damp hw).const_add 1)).mul
    (BD.scaledD (l+m))).mul (BD.scaledD (l-m))) (by simp [hp.ne',hd])
  simp only [sub_zero,add_zero,one_mul,mul_one] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hy' : n*y = n*m ∨ n*y = -(n*m) := by rcases hy with rfl|rfl <;> simp
  have e : BD.ch (n*l+n*y) = BD.ch (n*|l+y|) := by
    rw [← mul_add]
    rcases le_total 0 (l+y) with a|a
    · rw [abs_of_nonneg a]
    · rw [abs_of_nonpos a]
      simp only [BD.ch,mul_neg,Real.cosh_neg]
  have r : Real.exp (Real.pi*(n*l)) =
      Real.exp (Real.pi*(n*m))*Real.exp (Real.pi*(n*|l+y|))*decay (n*gap l m y)^2 := by
    rw [decay,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    unfold gap
    push_cast
    congr 1
    ring
  rw [BD.mod_g _ _ _ (mul_pos hn hl) (mul_pos hn hm) hy',e,
    BD.sh_scaled,BD.sh_scaled,BD.ch_scaled,r]
  simp only [Pi.div_apply,mul_add n l m,mul_sub n l m]
  field_simp [show decay (n*gap l m y) ≠ 0 from (Real.exp_pos _).ne']
  ring

private lemma vertex_rate (hy : y ≠ 0) (hw : y ≠ l) (d : ℝ) :
    Tendsto (fun n : ℝ => V d (ix (n*l)) (Δ (n*y))) atTop (𝓝 (V d (ix l) (ix y))) := by
  have h₁ : ix y ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy) I_ne_zero
  have h₂ : ix y - ix l ≠ 0 := by
    rw [ix,ix,← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (ofReal_injective.ne hw)) I_ne_zero
  have hc : ContinuousAt (fun u => V d (ix l) u) (ix y) := by
    unfold V
    fun_prop (disch := exact mul_ne_zero h₁ h₂)
  apply (hc.tendsto.comp (BD.linear_limit y (3/2))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply,add_comm (ix (n*y)),← show Δ (n*y)=3/2+ix (n*y) from rfl,
    show ix (n*l) = n*ix l by simp [ix,mul_assoc]]
  have hn' := ofReal_ne_zero.mpr hn.ne'
  unfold V
  rw [div_sub' hn',← mul_div_mul_comm,div_div_eq_mul_div,mul_pow]
  ring

/-- A fixed polynomial cannot compensate positive exponential decay.
This statement uses an absolute rate, so a zero leading constant is
also admissible. -/
lemma rapid {f : Wave} {v u : ℝ} (hu : 0 < u) (k : ℕ)
    (hf : Tendsto (fun n : ℝ => n^4 * normSq (f n) / decay (n*u)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℝ => (n:ℂ)^k * f n) atTop (𝓝 0) := by
  have e : Tendsto (fun n : ℝ => n^k * decay (n*u)) atTop (𝓝 0) := by
    apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k _
      (mul_pos Real.pi_pos hu)).congr
    intro n
    rw [Real.rpow_natCast,decay,show -(Real.pi*u)*n= -(Real.pi*(n*u)) by ring]
  have z := (hf.mul (e.pow 2)).mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 4)
  norm_num at z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have a := z.sqrt
  rw [Real.sqrt_zero] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.sqrt_sq (norm_nonneg ((n:ℂ)^k * f n)),← normSq_eq_norm_sq,normSq_mul,
    ← ofReal_pow,normSq_ofReal]
  congr 1
  rw [← sq (n^k)]
  field_simp [show decay (n*u) ≠ 0 from (Real.exp_pos _).ne']

theorem g_plus (hl : m < l) (hm : 0 < m) (k : ℕ) :
    Tendsto (fun n : ℝ => (n:ℂ)^k * BD.g (n*l) (n*m) (n*m)) atTop (𝓝 0) := by
  have b := soft_rate (hm.trans hl) hm hl.ne' (Or.inl (rfl : m=m))
  rw [(gaps (hm.trans hl) hm).1] at b
  exact rapid hm k b

/-- The exponential factors of the table in Appendix C on either
open side of the threshold. The leading weight may itself vanish. -/
theorem rate (hl : 0 < l) (hm : 0 < m) (h : l ≠ m) (hy : y=m ∨ y= -m) :
    Tendsto (fun n : ℝ => n^4 * normSq (coef .total α c (n*l) (n*m) (n*y)) /
      decay (n*gap l m y)^2) atTop
      (𝓝 (c^2 * BD.G l m * normSq (V (↑(1-c:ℝ)) (ix l) (ix y)) * (Real.pi/8))) := by
  have ⟨hn,hw,hp⟩ : y ≠ 0 ∧ y ≠ l ∧ l+y ≠ 0 := by
    rcases hy with rfl|rfl <;> constructor
    · exact hm.ne'
    · exact ⟨h.symm,by positivity⟩
    · exact neg_ne_zero.mpr hm.ne'
    · exact ⟨by linarith,by rw [← sub_eq_add_neg];exact sub_ne_zero.mpr h⟩
  have v := continuous_normSq.continuousAt.tendsto.comp (vertex_rate hn hw (1-c))
  have r : Tendsto (fun n : ℝ => ratio (n*l+n*y)) atTop (𝓝 1) := by
    apply (ratio_limit.comp (tendsto_id.atTop_mul_const (abs_pos.mpr hp))).congr
    intro n
    simp only [Function.comp_apply,id,ratio,mul_pow,sq_abs,← mul_add]
  have a := (((soft_rate hl hm h hy).const_mul (c^2)).mul v).mul (r.const_mul (Real.pi/8))
  rw [mul_one] at a
  apply a.congr
  intro n
  simp only [coef,weight,normSq_mul _ (Clock.sk _ * J _),BD.mod_sk,Function.comp_apply]
  simp only [normSq_mul,normSq_ofReal]
  ring

theorem coef_plus (hl : 0 < l) (hm : 0 < m) (h : l ≠ m) (k : ℕ) :
    Tendsto (fun n : ℝ => (n:ℂ)^k * coef .total α c (n*l) (n*m) (n*m)) atTop (𝓝 0) := by
  have b := rate (c := c) (α := α) hl hm h (Or.inl (rfl : m=m))
  rw [(gaps hl hm).1] at b
  exact rapid hm k b

lemma minus_coef (α c l m : ℝ) :
    coef .total α c l m (-m) = BD.three (1-c) l m := by
  simp only [coef,weight,BD.three,← sub_eq_add_neg,ofReal_sub,ofReal_one,sub_sub_cancel]

/-- Rephase the second oscillation to compare the full complex
coefficient with a single rotating reference. -/
def coherent (α c l m P : ℝ) :=
  coef .total α c l m (-m) + BD.turn (-(2*m*Real.log P)) * coef .total α c l m m

theorem coherent_eval (ha : α ≠ 0) (hl : 0 < l) (hm : 0 < m) (hp : 0 < P) :
    Evaluates (fun e a => branch .total α c l m (-m) P e a + branch .total α c l m m P e a)
      (phasePower P l m * coherent α c l m P) := by
  have e : phasePower P l m * BD.turn (-(2*m*Real.log P)) = phasePower P l (-m) := by
    rw [phasePower,phasePower,BD.turn,mul_assoc,← exp_add]
    congr 2
    unfold ix
    push_cast
    ring
  rw [coherent,mul_add,← mul_assoc _ (BD.turn _),e]
  exact projected .total ha hl hm hp

/-- The sum-frequency contribution disappears even for an arbitrary
momentum scan, before the envelope and external factors are restored. -/
theorem coherent_limit (α c : ℝ) (hl : m < l) (hm : 0 < m) (p : ℝ → ℝ) :
    Tendsto (fun n : ℝ => (n:ℂ)^2 * coherent α c (n*l) (n*m) (p n) /
      BD.turn (δ (n*l) (n*m))) atTop
      (𝓝 (((Real.pi * Real.sqrt (l/m) / (l^2-m^2) / 4 * (c * amplitude (1-c) l m)) : ℝ) : ℂ)) := by
  have z : Tendsto (fun n : ℝ => BD.turn (-(2*(n*m)*Real.log (p n))) *
      ((n:ℂ)^2 * coef .total α c (n*l) (n*m) (n*m)) /
      BD.turn (δ (n*l) (n*m))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_div,BD.turn_norm,div_one,norm_mul (BD.turn _),one_mul]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (coef_plus (hm.trans hl) hm hl.ne' 2)
  have v := (BD.three_complex c hm hl).add z
  rw [add_zero] at v
  apply v.congr
  intro n
  rw [coherent,minus_coef]
  ring

/-- (C.8) as an absolute error on the full two-frequency readout.
The diagram limit is taken at each finite mass first. -/
theorem leading (ha : α ≠ 0) (hΛ : 0 < Λ) (hl : m < l) (hm : 0 < m)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) :
    Tracks 2 (fun n => kernels .total α Λ c (n*l) (n*m) k₁ k₂ k₃)
      (fun n => TeX.squeezedWave α Λ c (n*l) (n*m) k₁ k₂ k₃) := by
  let p := (k₁+k₂)/k₃
  have hp : 0 < p := by unfold p;positivity
  unfold kernels
  refine track_external (Z := fun n => coherent α c (n*l) (n*m) p) (P := p)
    (fun n hn => ?_) (coherent_limit α c hl hm (fun _ => p)) ?_
  · simpa only [phasePower,mul_assoc,mul_comm,mul_left_comm,p] using
      (coherent_eval (c := c) ha (mul_pos hn (hm.trans hl)) (mul_pos hn hm) hp)
  intro n hn
  rw [squeezed_norm _ _ _ _ _ hΛ h₁ h₂ h₃]
  exact match_squeezed _ _ _ _ _ _ _ _ _ hn hm hl

end Clock.Paper.AppendixC
