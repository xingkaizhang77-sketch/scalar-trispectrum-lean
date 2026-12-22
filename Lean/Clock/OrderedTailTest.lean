module
public import Clock.OrderedTailLimit
/-! An integral test for a log-periodic term in (A.12). Apply finite
dilations at fixed physical times BEFORE integrating. This cancels the
Taylor polynomial without assigning a finite part to any of its terms.
The test has a nonzero eigenvalue on every physical clock power. -/
open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn.Ordered

/-- D is dilation by 2. Apply (D−1)...(D−2^(d−1)). -/
def test : ℕ → Wave → ℝ → ℂ
  | 0, f, h => f h
  | d+1, f, h => test d f (2*h) - 2^d*test d f h

private lemma test_sum {ι : Type} (s : Finset ι) (f : ι → Wave) (d : ℕ) (h : ℝ) :
    test d (fun x => ∑ i ∈ s, f i x) h = ∑ i ∈ s, test d (f i) h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih => simp only [test,ih,Finset.mul_sum,Finset.sum_sub_distrib]

private lemma test_sub (f g : Wave) (d : ℕ) (h : ℝ) :
    test d (fun x => f x-g x) h = test d f h-test d g h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih => simp only [test,ih]; ring

private lemma test_scale (f : Wave) (a : ℂ) (d : ℕ) (h : ℝ) :
    test d (fun x => a*f x) h = a*test d f h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih => simp only [test,ih]; ring

def detect (d : ℕ) (z : ℂ) := ∏ i ∈ Finset.range d, ((2:ℂ)^z-2^i)

theorem on_power (d : ℕ) (z : ℂ) {h : ℝ} (hh : 0 < h) :
    test d (fun x => (x:ℂ)^z) h = detect d z * (h:ℂ)^z := by
  induction d generalizing h with
  | zero => simp [test,detect]
  | succ d ih =>
    rw [test,ih (by positivity),ih hh,ofReal_mul,mul_cpow_ofReal_nonneg (by norm_num) hh.le]
    unfold detect
    rw [Finset.prod_range_succ]
    push_cast
    ring

/-- In particular, the test cannot remove h^(3/2 ± iω). -/
theorem detects_clock (d : ℕ) (w : ℝ) : detect d (Δ w) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro e
  have t := congrArg norm e
  have p : ‖(2:ℂ)^Δ w‖ = (2:ℝ)^((3:ℝ)/2) := by
    simpa [Δ,ix] using norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2) (Δ w)
  rw [p,norm_pow,Complex.norm_ofNat,← Real.rpow_natCast] at t
  have b := (Real.rpow_right_inj (by norm_num : (0:ℝ)<2) (by norm_num)).mp t
  rcases le_or_gt i 1 with hi|hi
  · linarith [show (i:ℝ) ≤ 1 by exact_mod_cast hi]
  · linarith [show (2:ℝ) ≤ i by exact_mod_cast hi]

private lemma test_jet (w : ℝ) (i j k : ℕ) (z : ℂ) (d : ℕ) (v y : ℝ)
    (hi : i+k<d) {h : ℝ} (hh : 0 < h) :
    test d (fun x => jet w i j k z x v y) h = 0 := by
  simp_rw [jet_eq]
  rw [test_sum (Finset.range (k+1)) (fun b x => (x:ℂ)^(i+b) *
      (weight w v y * ((v:ℂ)*y)^i * (y:ℂ)^j * (-z*v*y)^b / b.factorial * exp (-z*y)))]
  apply Finset.sum_eq_zero
  intro b hb
  have hn : i+b ∈ Finset.range d := by rw [Finset.mem_range] at hb ⊢;omega
  have hd : detect d (↑(i+b:ℕ)) = 0 := by
    apply Finset.prod_eq_zero hn
    rw [cpow_natCast,sub_self]
  let a := weight w v y * ((v:ℂ)*y)^i * (y:ℂ)^j * (-z*v*y)^b / b.factorial * exp (-z*y)
  change test d (fun x => (x:ℂ)^(i+b)*a) h = 0
  simp_rw [mul_comm _ a,← cpow_natCast]
  rw [test_scale _ a,on_power _ _ hh,hd,zero_mul,mul_zero]

private lemma kill (p : End) (n : ℕ) (z : ℂ) (v y : ℝ) {h : ℝ} (hh : 0 < h) :
    test (n+5) (fun x => jetSum p n z x v y) h = 0 := by
  unfold jetSum
  rw [test_sum (Finset.range 5) (fun i x => ∑ j ∈ Finset.range 5,
    mulCoeff p z i j * jet p.w i j (n+4-i) z x v y)]
  apply Finset.sum_eq_zero
  intro i hi
  rw [test_sum (Finset.range 5) (fun j x => mulCoeff p z i j * jet p.w i j (n+4-i) z x v y)]
  apply Finset.sum_eq_zero
  intro j _
  rw [test_scale _ (mulCoeff p z i j),test_jet _ _ _ _ _ _ _ _
    (by rw [Finset.mem_range] at hi;omega) hh,mul_zero]


def raw (p : End) (a b e : ℝ) (t : ℝ × ℝ) (h : ℝ) :=
  (↑(h^((3:ℝ)/2)):ℂ) * cis (p.w*Real.log (1/h)) * ↑(h*t.2) *
    commutator p p (1/h) a b e (h*t.1*t.2) t.2

private def diff (p : End) (n : ℕ) (a b e : ℝ) (t : ℝ × ℝ) (h : ℝ) :=
  ((b:ℂ)-a)*(rest p n (tilt (-I) e) h t-rest p n (tilt I e) h t)

private lemma test_congr {f g : Wave} (eq : ∀ x, 0 < x → f x = g x) (d : ℕ)
    {h : ℝ} (hh : 0 < h) : test d f h = test d g h := by
  induction d generalizing h with
  | zero => exact eq h hh
  | succ d ih => rw [test,test,ih (mul_pos (by norm_num) hh),ih hh]

private lemma raw_diff (p : End) (n : ℕ) (a b e : ℝ) {h : ℝ} (hh : 0 < h) :
    (fun t => test (n+5) (raw p a b e t) h) =ᵐ[planeMeasure]
      (fun t => test (n+5) (diff p n a b e t) h) := by
  unfold planeMeasure interval
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with t ht
  rw [test_congr (f := raw p a b e t) (g := fun x =>
    ((b:ℂ)-a)*(sector p (tilt (-I) e) x t.1 t.2 - sector p (tilt I e) x t.1 t.2))
    (fun _ hx => commutator_eq p a b e hx ht.1.1 ht.1.2 ht.2) _ hh]
  unfold diff rest
  simp only [test_scale, test_sub,kill _ _ _ _ _ hh,sub_zero]

private lemma apply_test {f : ℝ × ℝ → Wave} {r : Wave}
    (hf : ∀ h, 0 < h → Integrable (fun t => f t h) planeMeasure ∧
      (∫ t, f t h ∂planeMeasure) = r h) (d : ℕ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun t => test d (f t) h) planeMeasure ∧
      (∫ t, test d (f t) h ∂planeMeasure) = test d r h := by
  induction d generalizing h with
  | zero => exact hf h hh
  | succ d ih =>
    obtain ⟨a,b⟩ := ih (mul_pos (by norm_num : (0:ℝ)<2) hh)
    obtain ⟨c,e⟩ := ih hh
    simp only [test]
    exact ⟨a.sub (c.const_mul _),by rw [integral_sub a (c.const_mul _),
      integral_const_mul,b,e]⟩

def integral (p : End) (n : ℕ) (a b e h : ℝ) :=
  ∫ t, test (n+5) (raw p a b e t) h ∂planeMeasure

/-- With no Taylor coefficients in the input, both time endpoints can
be removed at fixed Abel parameter. -/
theorem raw_eval (p : End) (n : ℕ) (a b : ℝ) {e h : ℝ} (he : 0 < e) (hh : 0 < h) :
    Integrable (fun t => test (n+5) (raw p a b e t) h) planeMeasure ∧
    integral p n a b e h = test (n+5) (result p n a b e) h := by
  have g (u : ℝ) (hu : 0 < u) :
      Integrable (fun t => diff p n a b e t u) planeMeasure ∧
        (∫ t, diff p n a b e t u ∂planeMeasure) = result p n a b e u := by
    obtain ⟨h₁,v₁⟩ := rest_integral p n (show 0 < (tilt (-I) e).re by simpa [tilt]) hu.le
    obtain ⟨h₂,v₂⟩ := rest_integral p n (show 0 < (tilt I e).re by simpa [tilt]) hu.le
    refine ⟨(h₁.sub h₂).const_mul _,?_⟩
    unfold diff result
    rw [integral_const_mul,integral_sub h₁ h₂,v₁,v₂]
  obtain ⟨hi,eq⟩ := apply_test (f := diff p n a b e) g (n+5) hh
  have d := raw_diff p n a b e hh
  exact ⟨hi.congr d.symm,(integral_congr_ae d).trans eq⟩

private lemma test_limit {f : ℝ → Wave} (hs : ∀ h, 0 < h →
    Tendsto (fun e => f e h) (𝓝[>] 0) (𝓝 (f 0 h))) (d : ℕ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun e => test d (f e) h) (𝓝[>] 0) (𝓝 (test d (f 0) h)) := by
  induction d generalizing h with
  | zero => exact hs h hh
  | succ d ih =>
    exact (ih (mul_pos (by norm_num) hh)).sub ((ih hh).const_mul _)

private lemma test_bound {f : Wave} {k : ℕ} (hf : f =O[𝓝[>] (0:ℝ)] fun h => h^k)
    (d : ℕ) : test d f =O[𝓝[>] (0:ℝ)] fun h => h^k := by
  induction d with
  | zero => exact hf
  | succ d ih =>
    have ht : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))).const_mul 2
      · filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos (by norm_num) hh
    have aux : (fun h : ℝ => (2*h)^k) =O[𝓝[>] (0:ℝ)] fun h => h^k := by
      simp_rw [mul_pow]
      exact (isBigO_refl _ _).const_mul_left _
    exact ((ih.comp_tendsto ht).trans aux).sub (ih.const_mul_left _)

/-- The raw A.12 kernel after finite dilation at fixed times.
The same test acts nontrivially on a clock by `on_power` and
`detects_clock`. All orders are available, with the Abel limit first. -/
theorem commutator_no_clock (p : End) (n : ℕ) (a b : ℝ) :
    (∀ h : ℝ, 0 < h → Tendsto (fun e => integral p n a b e h)
      (𝓝[>] 0) (𝓝 (test (n+5) (result p n a b 0) h))) ∧
    test (n+5) (result p n a b 0) =O[𝓝[>] (0:ℝ)] fun h => h^(n+5) := by
  obtain ⟨ht,ho⟩ := no_clock p n a b
  refine ⟨?_,test_bound ho _⟩
  intro h hh
  have hr (x : ℝ) (hx : 0 < x) : Tendsto (fun e => result p n a b e x)
      (𝓝[>] 0) (𝓝 (result p n a b 0 x)) := by
    apply (ht x hx).congr'
    filter_upwards [self_mem_nhdsWithin] with e he using physical_eval p n a b he hx
  apply (test_limit (f := result p n a b) hr _ hh).congr'
  filter_upwards [self_mem_nhdsWithin] with e he using (raw_eval p n a b he hh).2.symm


/-- Common time cutoff, with both times in (r,1/r) in units of k₃₄.
Since 0<v≤1 it suffices to bound the smaller and larger time. -/
def window (r : ℝ) : Set (ℝ × ℝ) := {t | r<t.1*t.2 ∧ t.2<r⁻¹}

def tested (p : End) (n : ℕ) (a b h : ℝ) : Reg := fun e r =>
  ∫ t in window r, test (n+5) (raw p a b e t) h ∂planeMeasure

lemma remove_window (p : End) (n : ℕ) (a b : ℝ) {e h : ℝ} (he : 0 < e) (hh : 0 < h) :
    Tendsto (tested p n a b h e) (𝓝[>] 0) (𝓝 (integral p n a b e h)) := by
  let f := fun t => test (n+5) (raw p a b e t) h
  have hi : Integrable f planeMeasure := (raw_eval p n a b he hh).1
  have hm (r : ℝ) : MeasurableSet (window r) :=
    (measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)).inter
      (measurableSet_lt measurable_snd measurable_const)
  unfold tested integral
  simp_rw [← integral_indicator (hm _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    (.of_forall fun r => (hi.indicator (hm r)).aestronglyMeasurable)
    (.of_forall fun r => ae_of_all _ fun t => norm_indicator_le_norm_self f t) hi.norm
  unfold planeMeasure interval
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with t ht
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mul_pos ht.1.1 (mem_Ioi.mp ht.2))),
    tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop t.2)] with r hr h'
  exact (indicator_of_mem (show t ∈ window r from ⟨hr,h'⟩) f).symm

def amplitude (d : ℕ) (w : ℝ) (f : Wave) (h : ℝ) :=
  f h / (detect d (Δ w) * (h:ℂ)^(Δ w))

theorem calibration (d : ℕ) (w : ℝ) (A : ℂ) {h : ℝ} (hh : 0 < h) :
    amplitude d w (test d (fun x => A*(x:ℂ)^(Δ w))) h = A := by
  rw [amplitude,test_scale,on_power d _ hh,mul_div_cancel_right₀ _ (mul_ne_zero
    (detects_clock _ _) (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hh.ne'))))]

/-- Readout calibrated by `calibration`: a clock A·h^(3/2+iw)
returns exactly A. The ordered correction returns zero, after the
two time cutoffs are removed and then the Abel parameter tends to zero. -/
theorem readout_zero (p : End) (n : ℕ) (a b w : ℝ) :
    ∃ F : Wave, (∀ h : ℝ, 0 < h → Evaluates (tested p n a b h) (F h)) ∧
      Tendsto (amplitude (n+5) w F) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨he,hb⟩ := commutator_no_clock p n a b
  refine ⟨_,fun h hh => ⟨_,fun _ hp => remove_window p n a b hp hh,he h hh⟩,?_⟩
  obtain ⟨C,hC⟩ := hb.bound
  have hpos : 0 < (↑(n+5:ℕ):ℝ)-3/2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have g := (((Real.continuousAt_rpow_const 0 _ (.inr hpos.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (C/‖detect (n+5) (Δ w)‖))
  rw [Real.zero_rpow hpos.ne',mul_zero] at g
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ g
  filter_upwards [self_mem_nhdsWithin,hC] with h hh hbound
  have hp := mem_Ioi.mp hh
  rw [amplitude,norm_div,norm_mul,norm_cpow_eq_rpow_re_of_pos hp,
    show (Δ w).re = 3/2 by norm_num [Δ,ix],Real.rpow_sub hp,Real.rpow_natCast]
  apply (div_le_div_of_nonneg_right hbound (by positivity)).trans
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp.le _)]
  exact le_of_eq (by ring)

end Clock.InIn.Ordered
