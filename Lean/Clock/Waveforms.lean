module
public import Clock.ReadWave
public import Clock.ExternalFactors

/-! Full momentum-space comparison for the three projected difference-frequency
signals. The statements use the same kernels for every n and every momentum.
The comparison functions, and only those functions, come from main.tex. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

/-- The arguments after the model parameters are the regulated kernels.
For the external channels these still carry a complex orientation. -/
def Waveforms (α Λ c l m : ℝ)
    (L : ℝ → ℝ → ℝ → ℕ → ℝ → Reg) (B : ℝ → ℝ → ℝ → Reg)
    (T : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Reg) : Prop :=
  (∀ k₁ k₂ k₃ k₄ : ℝ, 0 < k₁ → 0 < k₂ → 0 < k₃ → 0 < k₄ → ∀ j : ℕ,
    let K := k₁+k₂
    let J := k₃+k₄
    LocalTracks (fun n h e a => ↑(collapsedNorm α Λ (n*m) k₁ k₂ k₃ k₄) *
      L (n*l) (n*m) (J/K) j h e a)
      (fun n => TeX.collapsedWave α Λ c (n*l) (n*m) K J (k₁*k₂*k₃*k₄))) ∧
  (∀ k₁ k₂ k₃ : ℝ, 0 < k₁ → 0 < k₂ → 0 < k₃ →
    Tracks 2 (fun n => orientations (squeezedNorm α Λ k₁ k₂ k₃)
      (B (n*l) (n*m) ((k₁+k₂)/k₃)))
      (fun n => TeX.squeezedWave α Λ c (n*l) (n*m) k₁ k₂ k₃)) ∧
  (∀ k₁ k₂ k₃ k₄ : ℝ, 0 < k₁ → 0 < k₂ → 0 < k₃ → 0 < k₄ →
    let K := k₁+k₂+k₃
    let r := k₁/K
    let t := k₂/K
    let u := k₃/K
    2*r < 1 → 2*t < 1 → 2*u < 1 →
    Tracks 1 (fun n => orientations (singleNorm α Λ k₁ k₂ k₃ k₄)
      (T (n*l) (n*m) r t u (K/k₄)))
      (fun n => TeX.singleWave α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ r t u))

lemma hard_ratios {k₁ k₂ k₃ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) :
    let K := k₁+k₂+k₃
    0 < k₁/K ∧ 0 < k₂/K ∧ 0 < k₃/K ∧ k₁/K + k₂/K + k₃/K = 1 := by
  dsimp only
  exact ⟨by positivity,by positivity,by positivity,by rw [← add_div,← add_div,div_self (by positivity)]⟩

lemma squeezed_value {α c l m : ℝ} (ha : α ≠ 0) (hl : 0 < l) :
    Evaluates (squeezed α c l m) (BD.three (1-c) l m) := by
  have e : squeezed α c l m = BD.squeezed α (1-c) l m (-m) := by
    funext ε r
    unfold squeezed BD.squeezed
    rw [hard_match]
  rw [e]
  simpa only [BD.three,sub_eq_add_neg] using BD.squeezed_eval α (1-c) l m (-m) ha hl (neg_sq _)

/-- The three leading real signals, with signs, phases, momentum powers
and dimensional factors. Limits are taken on the projected sector. -/
theorem waveforms (α Λ c l m : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hm : 0 < m) (hl : m < l) :
    Waveforms α Λ c l m (collapsedWave α c) (squeezedAt α c) (physicalSingleAt α c) := by
  refine ⟨?_,?_,?_⟩
  · intro k₁ k₂ k₃ k₄ h₁ h₂ h₃ h₄ j K J
    have hR : 0 < J/K := by unfold J K; positivity
    obtain ⟨ev,lim⟩ := collapsed_wave α c l m ha hm hl j (fun _ => J/K) (fun _ _ => hR)
    let C := fun n => collapsedNorm α Λ (n*m) k₁ k₂ k₃ k₄
    refine ⟨fun n => C n * localWave c (n*l) (n*m) (J/K),?_,?_⟩
    · intro n hn
      obtain ⟨f,hf,he⟩ := ev n hn
      refine ⟨fun h => ↑(C n)*f h,fun h hh => (hf h hh).scale _,?_⟩
      rw [ofReal_mul]
      exact he.const_mul _
    · have e := lim.const_mul (C 1)
      rw [mul_zero] at e
      apply e.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      have ec : C n = C 1 / n := by
        unfold C
        rw [one_mul,collapsed_norm _ _ _ _ _ _ _ hΛ hm h₁ h₂ h₃ h₄,
          collapsed_norm _ _ _ _ _ _ _ hΛ (mul_pos hn hm) h₁ h₂ h₃ h₄]
        simp only [div_eq_mul_inv,mul_inv]
        ring
      rw [match_collapsed _ _ _ _ _ _ _ _ _ hn hm hl,ec,
        show C 1 = collapsedNorm α Λ m k₁ k₂ k₃ k₄ by simp [C],
        collapsed_norm _ _ _ _ _ _ _ hΛ hm h₁ h₂ h₃ h₄]
      unfold K J
      field_simp
  · intro k₁ k₂ k₃ h₁ h₂ h₃
    have hp : 0 < (k₁+k₂)/k₃ := by positivity
    refine track_external (Z := fun n => BD.three (1-c) (n*l) (n*m)) (P := (k₁+k₂)/k₃)
      (fun n hn => squeezedAt_eval hp (squeezed_value ha (mul_pos hn (hm.trans hl))))
      (BD.three_complex c hm hl) ?_
    intro n hn
    rw [squeezed_norm _ _ _ _ _ hΛ h₁ h₂ h₃]
    exact match_squeezed _ _ _ _ _ _ _ _ _ hn hm hl
  · intro k₁ k₂ k₃ k₄ h₁ h₂ h₃ h₄ K r t u ar at' au
    have hp : 0 < K/k₄ := by unfold K; positivity
    obtain ⟨hr,ht,hu,hs⟩ := hard_ratios h₁ h₂ h₃
    obtain ⟨hH,h,G,_⟩ := physical_coefficients α c l m ha hm hl r t u hr ht hu hs ar at' au
    have e := sum_complex ha hm hl hs ar at' au G h
    refine track_external (Z := graphSum α c l m r t u) (P := K/k₄)
      (fun n hn => physicalSingleAt_eval hp (hH n hn) (graphSum_eval ha hm hl hr ht hu hs G n hn))
      (by simpa only [pow_one] using e) ?_
    intro n hn
    rw [pow_one,single_norm _ _ _ _ _ _ hΛ h₁ h₂ h₃ h₄]
    exact match_single _ _ _ _ _ _ _ _ _ _ _ _ _ hn hm hl

end Clock.Paper
