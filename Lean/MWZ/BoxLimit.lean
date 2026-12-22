module
public import MWZ.AttachTotal
/-! Dilation measurement commutes with a finite product of hard integrations.
The estimates are uniform in the soft momentum on each hard window. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Boxes
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad

variable {n : ℕ} {w : Cutoffs} {F G : Times n → Wave} {v : ℝ}
def Bound (w : Cutoffs) (F : Times n → Wave) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in pos0, ContinuousOn (fun t => F t k) (box w n) ∧
    ∀ t ∈ box w n, ‖F t k‖ ≤ C

lemma fixed {f : Times n → ℂ} (h : ContinuousOn f (box w n)) :
    Bound w (fun t _ => f t) := by
  have hc : IsCompact (box w n) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨c,hc⟩ := hc.exists_bound_of_continuousOn h
  exact ⟨max c 0,le_max_right _ _,Eventually.of_forall fun _ =>
    ⟨h,fun t ht => (hc t ht).trans (le_max_left _ _)⟩⟩

lemma Bound.congr (a : Bound w F) (h : ∀ᶠ k in pos0, ∀ t ∈ box w n, G t k = F t k) : Bound w G := by
  obtain ⟨c,hc,f⟩ := a
  refine ⟨c,hc,?_⟩
  filter_upwards [f,h] with k x y
  exact ⟨x.1.congr (fun t ht => y t ht),fun t ht => by rw [y t ht];exact x.2 t ht⟩

lemma Bound.add (a : Bound w F) (b : Bound w G) :
    Bound w (fun t k => F t k + G t k) := by
  obtain ⟨c,hc,f⟩ := a
  obtain ⟨d,hd,g⟩ := b
  refine ⟨c+d,add_nonneg hc hd,?_⟩
  filter_upwards [f,g] with k x y
  exact ⟨x.1.add y.1,fun t ht => (norm_add_le _ _).trans (add_le_add (x.2 t ht) (y.2 t ht))⟩

lemma Bound.mul (a : Bound w F) (b : Bound w G) :
    Bound w (fun t k => F t k * G t k) := by
  obtain ⟨c,hc,f⟩ := a
  obtain ⟨d,hd,g⟩ := b
  refine ⟨c*d,mul_nonneg hc hd,?_⟩
  filter_upwards [f,g] with k x y
  exact ⟨x.1.mul y.1,fun t ht => by
    rw [norm_mul]
    exact mul_le_mul (x.2 t ht) (y.2 t ht) (norm_nonneg _) hc⟩

def total (w : Cutoffs) (F : Times n → Wave) : Wave := fun k => ∫ t, F t k ∂base (window w) n

def Commutes (w : Cutoffs) (v : ℝ) (F : Times n → Wave) :=
  (∀ᶠ k in pos0, Integrable (fun t => F t k) (base (window w) n)) ∧
  Integrable (fun t => read v (F t)) (base (window w) n) ∧
  Tendsto (sample v (total w F)) pos0 (𝓝 (∫ t, read v (F t) ∂base (window w) n))

lemma transfer (a : Bound w F) (h : ∀ t ∈ box w n, ∃ z, Tendsto (sample v (F t)) pos0 (𝓝 z)) :
    Commutes w v F := by
  obtain ⟨C,hc,b⟩ := a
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
  let m := base (window w) n
  let S := fun k (t : Times n) => sample v (F t) k
  let J := fun t => read v (F t)
  let r := (C+C) / ‖D‖
  have g : ∀ᶠ k in pos0, Integrable (S k) m ∧ (∀ᵐ t ∂m, ‖S k t‖ ≤ r) ∧
      (∫ t, S k t ∂m) = sample v (total w F) k := by
    filter_upwards [b,hd'.eventually b,self_mem_nhdsWithin] with k y x hk
    have i := (on_box x.1).sub ((on_box y.1).const_mul (tone (-v) d))
    refine ⟨(i.div_const D).div_const (tone v k),?_,?_⟩
    · filter_upwards [box_mem (n := n) w] with t ht
      change ‖(F t (d*k)-tone (-v) d * F t k) / D / tone v k‖ ≤ r
      rw [norm_div,norm_div,show ‖tone v k‖=1 from amp_unit _ hk,div_one]
      apply div_le_div_of_nonneg_right _ (norm_nonneg D)
      apply (norm_sub_le _ _).trans
      rw [norm_mul,show ‖tone (-v) d‖=1 from amp_unit _ hd,one_mul]
      exact add_le_add (x.2 t ht) (y.2 t ht)
    · unfold S Triad.sample total
      rw [integral_div,integral_div,integral_sub (on_box x.1)
        ((on_box y.1).const_mul (tone (-v) d)),integral_const_mul]
  have z : ∀ᵐ t ∂m, Tendsto (fun k => S k t) pos0 (𝓝 (J t)) := by
    filter_upwards [box_mem (n := n) w] with t ht
    obtain ⟨_,l⟩ := h t ht
    unfold J Triad.read
    rw [l.limUnder_eq];exact l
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
  exact ⟨b.mono fun _ e => on_box e.1,int,tend.congr' (g.mono fun _ e => e.2.2)⟩
end MWZ.Boxes
