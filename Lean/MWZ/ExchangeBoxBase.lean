module
public import MWZ.BoxTotal

/-! The hard times in the external four-point function range all the way to
the past. The momentum in the soft mixing line is held nonzero during
integration. The initial-time average uses the maximum of the hard times
(in absolute value), as in Spectrum.full. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Span

variable {n : ℕ} {F G : Times n → Wave} {v e x : ℝ}

def Major (F : Times n → Wave) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ᶠ k in pos0,
    (∀ w, ContinuousOn (fun t => F t k) (box w n)) ∧
    ∀ t, ∀ b : ℝ, b < 0 → t ∈ region b n → ‖F t k‖ ≤ C * rad t ^ d

lemma fixed {f : Times n → ℂ} (h : ∀ w, ContinuousOn f (box w n)) (u : Uniform f) :
    Major (fun t _ => f t) := by
  obtain ⟨c,d,hc,r⟩ := u
  exact ⟨c,d,hc,Eventually.of_forall fun _ => ⟨h,r⟩⟩

lemma Major.congr (a : Major F)
    (h : ∀ᶠ k in pos0, ∀ t, (∀ i, t i < 0) → G t k = F t k) : Major G := by
  obtain ⟨c,d,hc,f⟩ := a
  refine ⟨c,d,hc,?_⟩
  filter_upwards [f,h] with k z y
  refine ⟨fun w => (z.1 w).congr (fun t ht => y t (Boxes.negative ht)),?_⟩
  intro t b hb ht
  rw [y t (fun i => (inside hb ht i).2)]
  exact z.2 t b hb ht

lemma Major.add (a : Major F) (b : Major G) :
    Major (fun t k => F t k + G t k) := by
  obtain ⟨c,d,hc,f⟩ := a
  obtain ⟨r,s,hr,g⟩ := b
  refine ⟨c+r,d+s,add_nonneg hc hr,?_⟩
  filter_upwards [f,g] with k y z
  refine ⟨fun w => (y.1 w).add (z.1 w),?_⟩
  intro t m hm ht
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((y.2 t m hm ht).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (big t) (Nat.le_add_right d s)) hc))
    ((z.2 t m hm ht).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (big t) (Nat.le_add_left s d)) hr)))

lemma Major.mul (a : Major F) (b : Major G) :
    Major (fun t k => F t k * G t k) := by
  obtain ⟨c,d,hc,f⟩ := a
  obtain ⟨r,s,hr,g⟩ := b
  refine ⟨c*r,d+s,mul_nonneg hc hr,?_⟩
  filter_upwards [f,g] with k y z
  refine ⟨fun w => (y.1 w).mul (z.1 w),?_⟩
  intro t m hm ht
  have := pos t
  rw [norm_mul]
  exact (mul_le_mul (y.2 t m hm ht) (z.2 t m hm ht)
    (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add];ring)

def before (e x : ℝ) (F : Times n → Wave) : Wave :=
  fun k => Spectrum.full (fun t => F t k) e x

def Integrated (e x v : ℝ) (F : Times n → Wave) : Prop :=
  (∀ᶠ k in pos0, Integrable (Spectrum.weighted e (fun t => F t k)) (Window.base (past (-x)) n)) ∧
  Integrable (Spectrum.weighted e (fun t => read v (F t))) (Window.base (past (-x)) n) ∧
  Tendsto (sample v (before e x F)) pos0 (𝓝 (Spectrum.full (fun t => read v (F t)) e x))

lemma transfer (he : 0 < e) (hx : 0 < x) (a : Major F)
    (h : ∀ t, (∀ i, t i < 0) → ∃ z, Tendsto (sample v (F t)) pos0 (𝓝 z)) :
    Integrated e x v F := by
  obtain ⟨K,j,hK,H⟩ := a
  obtain ⟨M,hM,u⟩ := survivor (n := n) he j
  have hneg := neg_lt_zero.mpr hx
  have := Span.total hneg
  let m := Window.base (past (-x)) n
  let W := fun k => Spectrum.weighted e (fun t => F t k)
  let C := K*M
  have b : ∀ᶠ k in pos0, Integrable (W k) m ∧ (∀ᵐ t ∂m, ‖W k t‖ ≤ C) := by
    filter_upwards [H] with k hk
    refine ⟨Spectrum.integrable hk.1 ⟨K,j,hK,hk.2⟩ he hx,?_⟩
    filter_upwards [supp _ hneg] with t ht
    unfold W Spectrum.weighted
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (hk.2 t _ hneg ht) (norm_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (u t) hK
  let d := Triad.dilation v
  have hd : 0<d := Real.exp_pos _
  have hd' : Tendsto (fun k => d*k) pos0 pos0 := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto :
        Tendsto (fun k : ℝ => d*k) pos0 (𝓝 (d*0)))
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact mul_pos hd (mem_Ioi.mp hk)
  let D := tone v d - tone (-v) d
  let S := fun k (t : Times n) => sample v (fun k => W k t) k
  let J := Spectrum.weighted e (fun t => read v (F t))
  let r := (C+C) / ‖D‖
  have g : ∀ᶠ k in pos0, Integrable (S k) m ∧ (∀ᵐ t ∂m, ‖S k t‖ ≤ r) ∧
      (∫ t, S k t ∂m) = sample v (before e x F) k := by
    filter_upwards [b,hd'.eventually b,self_mem_nhdsWithin] with k y x hk
    have i := x.1.sub (y.1.const_mul (tone (-v) d))
    refine ⟨(i.div_const D).div_const (tone v k),?_,?_⟩
    · filter_upwards [x.2,y.2] with t Xt Yt
      change ‖(W (d*k) t-tone (-v) d * W k t) / D / tone v k‖ ≤ r
      rw [norm_div,norm_div,show ‖tone v k‖=1 from amp_unit _ hk,div_one]
      apply div_le_div_of_nonneg_right _ (norm_nonneg D)
      apply (norm_sub_le _ _).trans
      rw [norm_mul,show ‖tone (-v) d‖=1 from amp_unit _ hd,one_mul]
      exact add_le_add Xt Yt
    · unfold S Triad.sample before Spectrum.full
      rw [integral_div,integral_div,integral_sub x.1
        (y.1.const_mul (tone (-v) d)),integral_const_mul]
  have z : ∀ᵐ t ∂m, Tendsto (fun k => S k t) pos0 (𝓝 (J t)) := by
    filter_upwards [supp _ hneg] with t ht
    obtain ⟨_,l⟩ := h t (fun i => (inside hneg ht i).2)
    simp only [J,Spectrum.weighted,Triad.read]
    rw [l.limUnder_eq]
    apply (l.const_mul (damping e ‖t‖)).congr
    intro k
    simp only [S,W,Spectrum.weighted,Triad.sample]
    ring
  have meas := g.mono (fun _ e => e.1.aestronglyMeasurable)
  have bd := g.mono (fun _ e => e.2.1)
  have tend := tendsto_integral_filter_of_dominated_convergence (fun _ => r)
    meas bd (integrable_const r) z
  have int : Integrable J m := by
    obtain ⟨x,xi⟩ := Filter.exists_seq_tendsto pos0
    obtain ⟨N,hN⟩ := eventually_atTop.mp (xi.eventually (meas.and bd))
    let u := fun i : ℕ => x (i+N)
    have hu : Tendsto u atTop pos0 := xi.comp (tendsto_add_atTop_nat N)
    have zz : ∀ᵐ t ∂m, Tendsto (fun i => S (u i) t) atTop (𝓝 (J t)) := z.mono fun _ ht => ht.comp hu
    exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hN (i+N) (by omega)).1) zz,
      hasFiniteIntegral_of_dominated_convergence (integrable_const r).hasFiniteIntegral
        (fun i => (hN (i+N) (by omega)).2) zz⟩
  exact ⟨b.mono fun _ e => e.1,int,tend.congr' (g.mono fun _ e => e.2.2)⟩
end MWZ.ExchangeBox
