module
public import MWZ.LateKernel
import all Clock.BDModeWindow
/-! Common future cut and its removal. The early cutoff -L stays fixed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L x y s m D d : ℝ}

variable {n : ℕ} {C : ℝ}
def entire (L : ℝ) : Measure ℝ :=
  (volume.restrict (Ico (-L) 0)).withDensity (fun t => ENNReal.ofReal (Dyson.scale t ^ 4))
instance (L : ℝ) : SigmaFinite (entire L) :=
  SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
def majorant (L : ℝ) (t : Times n) : ℝ := ∏ i, r L (t i)^13

lemma envOne (l : 0 < L) : Integrable (fun t => r L t^13) (entire L) := by
  unfold entire
  rw [integrable_withDensity_iff (by unfold Dyson.scale;fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have j : IntervalIntegrable (fun t : ℝ => (L^((13:ℝ)/4))⁻¹*(-t)^(-(3/4:ℝ))) volume (-L) 0 := by
    have k := (intervalIntegral.intervalIntegrable_rpow' (a := L) (b := 0)
      (by norm_num : -1 < -(3/4:ℝ))).comp_sub_left 0
    simpa only [zero_sub,neg_zero] using k.const_mul ((L^((13:ℝ)/4))⁻¹)
  apply ((intervalIntegrable_iff_integrableOn_Ico_of_le (neg_nonpos.mpr l.le)).mp j).congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  have hp := neg_pos.mpr ht.2
  rw [ENNReal.toReal_ofReal (by positivity),r,← Real.rpow_mul_natCast (by positivity),
    Real.div_rpow hp.le l.le,show (1:ℝ)/4*↑(13:ℕ) = 13/4 by norm_num,
    show -(3/4:ℝ) = 13/4 - ↑(4:ℕ) by norm_num,Real.rpow_sub_natCast hp.ne',Dyson.scale]
  ring

lemma env (l : 0 < L) : Integrable (@majorant n L) (base (entire L) n) :=
  Integrable.fintype_prod (μ := fun _ : Fin n => entire L)
    (f := fun _ t => r L t^13) (fun _ => envOne l)
lemma support (L : ℝ) :
    ∀ᵐ t ∂base (entire L) n, ∀ i : Fin n, t i ∈ Ico (-L) 0 := by
  have j : ∀ᵐ t ∂entire L, t ∈ Ico (-L) 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)
  exact ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => entire L) i).ae j

def clip (L b : ℝ) (n : ℕ) : Set (Times n) := univ.pi (fun _ => Icc (-L) b)
lemma clipMeas (L b : ℝ) (n : ℕ) : MeasurableSet (clip L b n) :=
  MeasurableSet.pi (countable_univ) fun _ _ => measurableSet_Icc

def cut (l : 0 < L) {b : ℝ} (hb : b < 0) : Cutoffs :=
  ⟨-L,b,neg_lt_zero.mpr l,hb⟩
lemma restrict (l : 0 < L) {b : ℝ} (hb : b < 0) :
    (base (entire L) n).restrict (clip L b n) = base (window (cut l hb)) n := by
  have eq : (entire L).restrict (Icc (-L) b) = window (cut l hb) := by
    rw [entire,restrict_withDensity measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (show Icc (-L) b ⊆ Ico (-L) 0 from fun _ ht => ⟨ht.1,ht.2.trans_lt hb⟩)]
    rfl
  unfold base clip
  rw [Measure.restrict_pi_pi]
  simp only [eq]

def normCost (L C : ℝ) (n : ℕ) := C*∫ t, majorant L t ∂base (entire L) n
lemma cost_nonneg (L : ℝ) (hc : 0 ≤ C) (n : ℕ) : 0 ≤ normCost L C n := by
  apply mul_nonneg hc
  apply integral_nonneg_of_ae
  filter_upwards [support (n := n) L] with t ht
  exact Finset.prod_nonneg fun i _ => pow_nonneg (Real.rpow_nonneg
    (div_nonneg (neg_nonneg.mpr (ht i).2.le) (by linarith [(ht i).1,(ht i).2])) _) _

structure Uniform (L C s : ℝ) (G : Times n → ℂ) : Prop where
  integrable : Integrable G (base (entire L) n)
  bound : ∀ b : ℝ, ‖∫ t in clip L b n, G t ∂base (entire L) n‖ ≤ C*s^2
  limit : Tendsto (fun b => ∫ t in clip L b n, G t ∂base (entire L) n) future
    (𝓝 (∫ t, G t ∂base (entire L) n))
  final_bound : ‖∫ t, G t ∂base (entire L) n‖ ≤ C*s^2

theorem uniform {G : Times n → ℂ} (l : 0 < L)
    (w : ∀ b : ℝ, ∀ hb : b < 0, Integrable G (base (window (cut l hb)) n))
    (h : ∀ t : Times n, (∀ i, t i ∈ Ico (-L) 0) → ‖G t‖ ≤ C*s^2*majorant L t) :
    Uniform L (normCost L C n) s G := by
  let μ := base (entire L) n
  have seq : ∀ᵐ t ∂μ, Tendsto (fun b => (clip L b n).indicator G t) future (𝓝 (G t)) := by
    filter_upwards [support (n := n) L] with t ht
    have e : ∀ᶠ b in future, ∀ i, t i < b :=
      eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (ht i).2)
    exact tendsto_const_nhds.congr' (e.mono fun b hb =>
      (indicator_of_mem (show t ∈ clip L b n from fun i _ => ⟨(ht i).1,(hb i).le⟩) G).symm)
  have m : AEStronglyMeasurable G μ := by
    let J (b : ℝ) := if b < 0 then (clip L b n).indicator G else (0 : Times n → ℂ)
    apply aestronglyMeasurable_of_tendsto_ae future (f := J)
    · intro b
      by_cases hb : b < 0
      · have wi : IntegrableOn G (clip L b n) μ := by
          unfold IntegrableOn μ
          rw [restrict l hb]
          exact w b hb
        simp only [J,ite_eq_left hb]
        exact ((integrable_indicator_iff (clipMeas _ _ _)).mpr wi).aestronglyMeasurable
      · simp only [J,ite_eq_right hb]
        exact aestronglyMeasurable_zero
    · filter_upwards [seq] with t ht
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with b hb
      simp [J,mem_Iio.mp hb]
  have ee : ∀ᵐ t ∂μ, ‖G t‖ ≤ C*s^2*majorant L t := (support L).mono h
  have I := (env (n := n) l).const_mul (C*s^2)
  have a := I.mono' m ee
  have B : (∫ t, C*s^2*majorant L t ∂μ) = normCost L C n*s^2 := by
    rw [integral_const_mul];unfold normCost μ;ring
  refine ⟨a,?_,?_,(norm_integral_le_of_norm_le I ee).trans B.le⟩
  · intro b
    rw [← integral_indicator (clipMeas _ _ _)]
    apply le_trans _ B.le
    apply norm_integral_le_of_norm_le I
    filter_upwards [ee] with t ht
    exact (norm_indicator_le_norm_self _ _).trans ht
  · simp_rw [← integral_indicator (clipMeas _ _ _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖G t‖)
      (.of_forall fun b => (a.indicator (clipMeas _ _ _)).aestronglyMeasurable)
      (.of_forall fun b => .of_forall fun t => ?_) a.norm seq
    exact norm_indicator_le_norm_self _ _
end MWZ.Window.Late
