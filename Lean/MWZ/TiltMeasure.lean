module
public import MWZ.TiltWeight
/-! A global integrable envelope on the complete negative orthant,
with the physical conformal measure. No relation between endpoints. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Late
variable {n : ℕ} {F : Times n → ℂ}

def line : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (Dyson.scale t ^ 4))
def allTime := line.restrict (Iio 0)
instance : SigmaFinite line := SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
instance : SigmaFinite allTime := by unfold allTime; infer_instance
def cap (t : ℝ) := min 1 (r 1 t ^ 13)
def env (y : Times n) := ∏ j, cap (y j)
def neg (t : Times n) := ∀ i, t i < 0

lemma cap_pos (t : ℝ) (ht : t < 0) : 0 ≤ cap t :=
  le_min one_pos.le (pow_nonneg (rp one_pos ht).le _)

lemma cap_int : Integrable cap allTime := by
  change IntegrableOn cap (Iio 0) line
  have s : Iio (0:ℝ) = Iic (-1) ∪ Ico (-1) 0 := by
    ext t
    simp only [mem_Iio,mem_union,mem_Iic,mem_Ico]
    constructor
    · intro h
      rcases le_total t (-1) with h'|h'
      · exact .inl h'
      · exact .inr ⟨h',h⟩
    · rintro (h|h)
      · linarith
      · exact h.2
  have c : Continuous cap := by
    unfold cap r
    fun_prop (disch := norm_num)
  rw [s,integrableOn_union]
  constructor
  · have t : line.restrict (Iic (-1)) = Span.past (-1) :=
      restrict_withDensity measurableSet_Iic _
    have a := Span.total (show (-1:ℝ) < 0 by norm_num)
    unfold IntegrableOn
    rw [t]
    apply (integrable_const (1:ℝ)).mono' c.aestronglyMeasurable
    have h : ∀ᵐ u ∂Span.past (-1), u ∈ Iic (-1:ℝ) :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Iic)
    filter_upwards [h] with u hu
    rw [Real.norm_of_nonneg (cap_pos u ((mem_Iic.mp hu).trans_lt (by norm_num)))]
    exact min_le_left _ _
  · have t : line.restrict (Ico (-1) 0) = entire 1 :=
      restrict_withDensity measurableSet_Ico _
    unfold IntegrableOn
    rw [t]
    apply (envOne one_pos).mono' c.aestronglyMeasurable
    have h : ∀ᵐ u ∂entire 1, u ∈ Ico (-1:ℝ) 0 :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)
    filter_upwards [h] with u hu
    rw [Real.norm_of_nonneg (cap_pos u hu.2)]
    exact min_le_right _ _

lemma env_int : Integrable (@env n) (base allTime n) :=
  Integrable.fintype_prod (μ := fun _ : Fin n => allTime) (f := fun _ => cap) (fun _ => cap_int)
lemma support (n : ℕ) : ∀ᵐ y ∂base allTime n, neg y := by
  have h : ∀ᵐ u ∂allTime, u ∈ Iio (0:ℝ) := ae_restrict_mem measurableSet_Iio
  exact ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => allTime) i).ae h

lemma cap_bound (t : Times n) (ht : neg t) :
    majorant (Span.rad t) t ≤ env t := by
  have h (i : Fin n) : t i ∈ Ico (-Span.rad t) 0 :=
    ⟨neg_le.mp ((neg_le_abs _).trans (Span.size t i)),ht i⟩
  refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (rp (Span.pos t) (ht i)).le _) ?_
  intro i _
  refine le_min (pow_le_one₀ (rp (Span.pos t) (ht i)).le (ru (Span.pos t) (h i))) ?_
  exact pow_le_pow_left₀ (rp (Span.pos t) (ht i)).le (Real.rpow_le_rpow
    (div_nonneg (neg_nonneg.mpr (ht i).le) (Span.pos t).le)
    (div_le_div_of_nonneg_left (neg_nonneg.mpr (ht i).le) one_pos (Span.big t)) (by norm_num)) 13

lemma cut_eq (w : Cutoffs) :
    (base allTime n).restrict (box w n) = base (window w) n := by
  have t : allTime.restrict (Icc w.a w.b) = window w := by
    rw [allTime,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (show Icc w.a w.b ⊆ Iio 0 from fun _ h => h.2.trans_lt w.hb)]
    exact restrict_withDensity measurableSet_Icc _
  unfold Window.base box
  rw [Measure.restrict_pi_pi]
  exact congrArg (fun m : Measure ℝ => Measure.pi (fun _ : Fin n => m)) t

abbrev ends := (atBot : Filter ℝ) ×ˢ future
def cutAt (u : ℝ × ℝ) := univ.pi (fun _ : Fin n => Icc u.1 u.2)

lemma eventually_in (y : Times n) (hy : neg y) :
    ∀ᶠ u in ends, y ∈ cutAt u := by
  simp only [cutAt,Set.mem_pi,mem_univ,true_implies,eventually_all]
  intro i
  have a : Tendsto Prod.fst ends atBot := tendsto_fst
  have b : Tendsto Prod.snd ends future := tendsto_snd
  filter_upwards [a.eventually (eventually_le_atBot (y i)),
    b.eventually (Ioo_mem_nhdsLT (hy i))] with u h v using ⟨h,v.1.le⟩

lemma allowed_ends : ∀ᶠ u in ends, u.1 < 0 ∧ u.2 < 0 :=
  (tendsto_fst.eventually (eventually_lt_atBot _)).and (tendsto_snd.eventually
    (eventually_mem_set.mpr self_mem_nhdsWithin))

lemma meas (g : ∀ w : Cutoffs, Integrable F (base (window w) n)) :
    AEStronglyMeasurable F (base allTime n) := by
  let A (u : ℝ × ℝ) := (cutAt u).indicator F
  have c (u : ℝ × ℝ) (h : u.1<0 ∧ u.2<0) : Integrable (A u) (base allTime n) := by
    let w : Cutoffs := ⟨u.1,u.2,h.1,h.2⟩
    have k : IntegrableOn F (box w n) (base allTime n) := by rw [IntegrableOn,cut_eq];exact g w
    exact k.integrable_indicator (Span.box_ms w)
  apply aestronglyMeasurable_of_tendsto_ae ends (fun u =>
    (show Integrable (if u.1<0 ∧ u.2<0 then A u else 0) (base allTime n) by
      split
      · exact c u ‹_›
      · exact integrable_zero _ _ _).aestronglyMeasurable)
  filter_upwards [support n] with y hy
  apply tendsto_const_nhds.congr'
  filter_upwards [allowed_ends,eventually_in y hy] with u a v
  rw [ite_eq_left a]
  exact (indicator_of_mem v F).symm
end MWZ.Tilt
