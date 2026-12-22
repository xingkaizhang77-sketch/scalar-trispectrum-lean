module
public import Clock.SharedTime
public import Clock.SoftWindow

/-! Common cutoff parameters for the projected soft convolution and
the hard graphs. In hard units the box is [−1/a,−a]. A hard Abel
average samples subwindows inside this box. The soft branch uses
x = −η/P and positive tilt. The hard source shift and neutral cut
are still required; this does not interchange those inner limits. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

def softBox (α c l m P : ℝ) : Reg := fun e a =>
  BD.bothLower α (1-c) l m (-m) e (a/P) (a⁻¹/P)

variable {α c l m r t u P : ℝ}

theorem softBox_eval (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) (hp : 0 < P) :
    Evaluates (softBox α c l m P) (c*BD.g l m (-m)) := by
  have ht : Tendsto (fun a => a/P) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).div_const P
    filter_upwards [self_mem_nhdsWithin] with x h using div_pos (Set.mem_Ioi.mp h) hp
  have hb : Tendsto (fun a : ℝ => a⁻¹/P) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).atTop_mul_const (inv_pos.mpr hp)
  refine ⟨BD.both α (1-c) l m (-m),fun e he =>
    BD.bothLower_limit _ _ _ _ _ e hm.ne' he ht hb,?_⟩
  apply ((BD.soft_eval l m (-m) (hm.trans hl)).const_mul (c:ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with e he using (both_eq α c l m e ha he).symm

def sharedPair (α c l m P : ℝ) := pairProduct α c l m P (softBox α c l m P)

def sharedFour (α c l m r t u P : ℝ) :=
  fourProduct α c l m r t u P (softBox α c l m P)

/-- The same finite-mass answer from shifted real-time graphs and
the derivative time integrals. The equality concerns the iterated
boundary values, not finite cutoff values. -/
theorem pair_agreement (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) (hp : 0 < P) :
    let A := phasePower P l m * BD.three (1-c) l m
    Evaluates (sharedPair α c l m P) A ∧
    Evaluates (pairTimeProduct α c l m P (softBox α c l m P)) A := by
  have e := softBox_eval (c := c) ha hm hl hp
  exact ⟨pairProduct_eval ha hm hp e,pairTimeProduct_eval ha hm hp e⟩

theorem four_agreement (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) (hp : 0 < P)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) {n : ℝ} (hn : 0 < n) :
    let A := phasePower P (n*l) (n*m) * graphSum α c l m r t u n
    Evaluates (sharedFour α c (n*l) (n*m) r t u P) A ∧
    Evaluates (fourTimeProduct α c (n*l) (n*m) r t u P (softBox α c (n*l) (n*m) P)) A := by
  have e := softBox_eval (c := c) ha (mul_pos hn hm) (mul_lt_mul_of_pos_left hl hn) hp
  exact ⟨fourProduct_eval ha hm hl hp hr ht hu hs ar at' au hn e,
    fourTimeProduct_eval ha hm hl hp hr ht hu hs ar at' au hn e⟩

/-- This transfer lemma only uses regulated values. Its applications
below and in MWZ discharge each value from the actual input graphs. -/
theorem from_windows {Λ : ℝ} (ha : α ≠ 0) (hΛ : 0 < Λ) (hm : 0 < m) (hl : m < l)
    (B : ℝ → ℝ → ℝ → Reg) (T : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Reg)
    (b : ∀ {P n : ℝ}, 0 < P → 0 < n → Evaluates (B (n*l) (n*m) P)
      (phasePower P (n*l) (n*m) * BD.three (1-c) (n*l) (n*m)))
    (d : ∀ {r t u P n : ℝ}, 0 < P → 0 < r → 0 < t → 0 < u → r+t+u=1 →
      2*r < 1 → 2*t < 1 → 2*u < 1 → 0 < n → Evaluates (T (n*l) (n*m) r t u P)
        (phasePower P (n*l) (n*m) * graphSum α c l m r t u n)) :
    Waveforms α Λ c l m (collapsedWave α c) B T := by
  refine ⟨(waveforms α Λ c l m ha hΛ hm hl).1,?_,?_⟩
  · intro k₁ k₂ k₃ h₁ h₂ h₃
    have hp : 0 < (k₁+k₂)/k₃ := by positivity
    refine track_external (Z := fun n => BD.three (1-c) (n*l) (n*m)) (P := (k₁+k₂)/k₃)
      (fun n hn => ?_) (BD.three_complex c hm hl) ?_
    · simpa only [phasePower,mul_assoc,mul_comm,mul_left_comm] using b hp hn
    intro n hn
    rw [squeezed_norm _ _ _ _ _ hΛ h₁ h₂ h₃]
    exact match_squeezed _ _ _ _ _ _ _ _ _ hn hm hl
  · intro k₁ k₂ k₃ k₄ h₁ h₂ h₃ h₄ K r t u ar at' au
    have hp : 0 < K/k₄ := by unfold K; positivity
    obtain ⟨hr,ht,hu,hs⟩ := hard_ratios h₁ h₂ h₃
    obtain ⟨_,h,G,_⟩ := physical_coefficients α c l m ha hm hl r t u hr ht hu hs ar at' au
    have e := sum_complex ha hm hl hs ar at' au G h
    refine track_external (Z := graphSum α c l m r t u) (P := K/k₄)
      (fun n hn => ?_) (by simpa only [pow_one] using e) ?_
    · simpa only [phasePower,mul_assoc,mul_comm,mul_left_comm] using d hp hr ht hu hs ar at' au hn
    intro n hn
    rw [pow_one,single_norm _ _ _ _ _ _ hΛ h₁ h₂ h₃ h₄]
    exact match_single _ _ _ _ _ _ _ _ _ _ _ _ _ hn hm hl

theorem shared_waveforms (α Λ c l m : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hm : 0 < m) (hl : m < l) :
    Waveforms α Λ c l m (collapsedWave α c) (sharedPair α c) (sharedFour α c) :=
  from_windows ha hΛ hm hl _ _
    (fun hp hn => (pair_agreement ha (mul_pos hn hm) (mul_lt_mul_of_pos_left hl hn) hp).1)
    (fun hp hr ht hu hs ar at' au hn => (four_agreement ha hm hl hp hr ht hu hs ar at' au hn).1)

end Clock.Paper
