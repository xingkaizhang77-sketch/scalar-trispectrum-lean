module
public import MWZ.ExchangeBox
public import MWZ.TiltHalf

/-! Full negative-time integrals, including the late end. Bounds are imposed
on the sum over the sign of the outer vertex, not on each SK branch. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.Window.Late MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Span
open MWZ.Tilt (Degree allTime cap_bound env_int support env)

variable {n : ℕ} {F : Times n → Wave} {J : Times n → ℂ} {v e : ℝ}

/-- Regulated only in the far past. -/
def integrated (e : ℝ) (G : Times n → ℂ) :=
  ∫ t, Spectrum.weighted e G t ∂Window.base allTime n

def frontier (e : ℝ) (F : Times n → Wave) : Wave :=
  fun k => integrated e (fun t => F t k)

def TimeLimit (e : ℝ) (G : Times n → ℂ) : Prop :=
  Integrable (Spectrum.weighted e G) (Window.base allTime n) ∧
  Tendsto (Tilt.sampled (fun w => ∫ y, Spectrum.weighted e G y ∂Window.base (window w) n))
    Tilt.ends (𝓝 (integrated e G))

lemma complete {G : Times n → ℂ}
    (a : Integrable (Spectrum.weighted e G) (Window.base allTime n)) : TimeLimit e G := by
  refine ⟨a,?_⟩
  have c (w : Cutoffs) : (∫ y, Spectrum.weighted e G y ∂Window.base (window w) n) =
      ∫ y, (box w n).indicator (Spectrum.weighted e G) y ∂Window.base allTime n := by
    rw [integral_indicator (Span.box_ms w),Tilt.cut_eq]
  have m (u : ℝ × ℝ) : MeasurableSet (@Tilt.cutAt n u) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have t : Tendsto (fun u => ∫ y, (Tilt.cutAt u).indicator (Spectrum.weighted e G) y
      ∂Window.base allTime n) Tilt.ends (𝓝 (integrated e G)) := by
    unfold integrated
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ a.norm ?_
    · exact .of_forall fun u => a.aestronglyMeasurable.indicator (m u)
    · exact .of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
    · filter_upwards [support n] with y hy
      exact tendsto_const_nhds.congr' ((Tilt.eventually_in y hy).mono fun _ u =>
        (indicator_of_mem u _).symm)
  apply t.congr'
  filter_upwards [Tilt.allowed_ends] with u hu
  simp only [Tilt.sampled,dite_eq_left hu,c]
  rfl

/-- Both endpoints are taken on the actual time integrals at nonzero
momentum. The last limit concerns only the measured frequency. -/
def AtEnds (e v : ℝ) (F : Times n → Wave) (J : Times n → ℂ) : Prop :=
  (∀ᶠ k in pos0, TimeLimit e (fun t => F t k)) ∧ TimeLimit e J ∧
  Tendsto (sample v (frontier e F)) pos0 (𝓝 (integrated e J))

def Over (F : Times n → Wave) : Prop :=
  ∃ (j : ℕ) (A : ℝ → ℝ), Degree j A ∧
    ∀ᶠ k in pos0, ∀ L : ℝ, 1 ≤ L → ∀ t : Times n, (∀ i, t i ∈ Ico (-L) 0) →
      ‖F t k‖ ≤ A L * majorant L t

lemma bound_all (he : 0<e) (a : Over F) (c : ∀ᶠ k in pos0, ∀ w,
    ContinuousOn (fun t => F t k) (box w n)) :
    ∃ B : Times n → ℝ, Integrable B (Window.base allTime n) ∧ ∀ᶠ k in pos0,
      Integrable (Spectrum.weighted e (fun t => F t k)) (Window.base allTime n) ∧
      (∀ᵐ t ∂Window.base allTime n, ‖Spectrum.weighted e (fun y => F y k) t‖ ≤ B t) := by
  obtain ⟨j,A,⟨C,hC,ca⟩,b⟩ := a
  obtain ⟨M,hM,u⟩ := survivor (n := n) he j
  refine ⟨fun t => C*M*‖env t‖,env_int.norm.const_mul _,?_⟩
  filter_upwards [c,b] with k hc hk
  have q : ∀ᵐ t ∂Window.base allTime n,
      ‖Spectrum.weighted e (fun y => F y k) t‖ ≤ C*M*‖env t‖ := by
    filter_upwards [support n] with t ht
    have y (i : Fin n) : t i ∈ Ico (-rad t) 0 :=
      ⟨neg_le.mp ((neg_le_abs _).trans (Span.size t i)),ht i⟩
    have z : 0 ≤ majorant (rad t) t :=
      Finset.prod_nonneg fun i _ => pow_nonneg (rp (Span.pos t) (ht i)).le _
    rw [Spectrum.weighted,norm_mul]
    apply (mul_le_mul_of_nonneg_left (hk _ (big t) t y) (norm_nonneg _)).trans
    rw [← mul_assoc]
    refine mul_le_mul ?_ ((cap_bound t ht).trans (le_abs_self _)) z (by positivity)
    apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ca _ (big t))) (norm_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (u t) hC
  exact ⟨(env_int.norm.const_mul (C*M)).mono' (Tilt.meas (on_window (F := fun t => F t k) hc · e)) q,q⟩

lemma integrate_first (he : 0<e) (a : Over F)
    (c : ∀ᶠ k in pos0, ∀ w, ContinuousOn (fun t => F t k) (box w n))
    (h : ∀ t, Tilt.neg t → Tendsto (sample v (F t)) pos0 (𝓝 (J t))) :
    AtEnds e v F J := by
  obtain ⟨B,hB,b⟩ := bound_all he a c
  let m := Window.base allTime n
  let W := fun k => Spectrum.weighted e (fun t => F t k)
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
  let J₀ := Spectrum.weighted e J
  let r := fun t => (B t+B t) / ‖D‖
  have hr : Integrable r m := (hB.add hB).div_const _
  have g : ∀ᶠ k in pos0, Integrable (S k) m ∧ (∀ᵐ t ∂m, ‖S k t‖ ≤ r t) ∧
      (∫ t, S k t ∂m) = sample v (frontier e F) k := by
    filter_upwards [b,hd'.eventually b,self_mem_nhdsWithin] with k y x hk
    have i := x.1.sub (y.1.const_mul (tone (-v) d))
    refine ⟨(i.div_const D).div_const (tone v k),?_,?_⟩
    · filter_upwards [x.2,y.2] with t Xt Yt
      change ‖(W (d*k) t-tone (-v) d * W k t) / D / tone v k‖ ≤ r t
      rw [norm_div,norm_div,show ‖tone v k‖=1 from amp_unit _ hk,div_one]
      apply div_le_div_of_nonneg_right _ (norm_nonneg D)
      apply (norm_sub_le _ _).trans
      rw [norm_mul,show ‖tone (-v) d‖=1 from amp_unit _ hd,one_mul]
      exact add_le_add Xt Yt
    · unfold S Triad.sample frontier integrated
      rw [integral_div,integral_div,integral_sub x.1
        (y.1.const_mul (tone (-v) d)),integral_const_mul]
  have z : ∀ᵐ t ∂m, Tendsto (fun k => S k t) pos0 (𝓝 (J₀ t)) := by
    filter_upwards [support n] with t ht
    have l := h t ht
    unfold J₀ Spectrum.weighted
    apply (l.const_mul (damping e ‖t‖)).congr
    intro k
    simp only [S,W,Spectrum.weighted,Triad.sample]
    ring
  have meas := g.mono (fun _ e => e.1.aestronglyMeasurable)
  have bd := g.mono (fun _ e => e.2.1)
  have tend := tendsto_integral_filter_of_dominated_convergence r
    meas bd hr z
  have int : Integrable J₀ m := by
    obtain ⟨x,xi⟩ := Filter.exists_seq_tendsto pos0
    obtain ⟨N,hN⟩ := eventually_atTop.mp (xi.eventually (meas.and bd))
    let u := fun i : ℕ => x (i+N)
    have hu : Tendsto u atTop pos0 := xi.comp (tendsto_add_atTop_nat N)
    have zz : ∀ᵐ t ∂m, Tendsto (fun i => S (u i) t) atTop (𝓝 (J₀ t)) := z.mono fun _ ht => ht.comp hu
    exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hN (i+N) (by omega)).1) zz,
      hasFiniteIntegral_of_dominated_convergence hr.hasFiniteIntegral
        (fun i => (hN (i+N) (by omega)).2) zz⟩
  exact ⟨b.mono fun _ e => complete e.1,complete int,tend.congr' (g.mono fun _ e => e.2.2)⟩
end MWZ.ExchangeBox
