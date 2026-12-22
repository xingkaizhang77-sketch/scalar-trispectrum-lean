module
public import MWZ.WindowSection
public import MWZ.RotatedLate
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {n : ℕ} {w : Cutoffs}
def put {α : Type} (i : Fin (n+1)) (x : α) (v : Fin n → α) : Fin (n+1) → α :=
  i.insertNth (α := fun _ => α) x v
def cap (w : Cutoffs) (x : ℝ) : Cutoffs := ⟨w.a,if x < 0 then x else w.b,
  w.ha,by split; assumption; exact w.hb⟩
def inside (w : Cutoffs) (x : ℝ) := x ∈ Icc w.a w.b
lemma support (w : Cutoffs) : ∀ᵐ x ∂window w, inside w x := (Dyson.conformal w).support
lemma inside.neg {x} (hx : inside w x) : x < 0 := hx.2.trans_lt w.hb
lemma smaller {x : ℝ} (hx : inside w x) :
    (window w).restrict (Iic x) = window (cap w x) := by
  have h : Iic x ∩ Icc w.a w.b = Icc w.a x := by
    ext t; simp only [mem_inter_iff,mem_Iic,mem_Icc]; exact
      ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hx.2⟩⟩
  simp only [window,Dyson.Chart.measure,Dyson.Chart.domain,Dyson.conformal,cap,
    ite_eq_left hx.neg,restrict_withDensity measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,h]

lemma density (w : Cutoffs) (hw : w.a ≤ w.b) (f : Wave) :
    (∫ t, f t ∂window w) = ∫ t in w.a..w.b, f t/(t:ℂ)^4 := by
  rw [intervalIntegral.integral_of_le hw,← integral_Icc_eq_integral_Ioc]
  unfold window Dyson.Chart.measure
  rw [integral_withDensity_eq_integral_toReal_smul
    (by simp only [Dyson.conformal,Dyson.scale,id_eq]; fun_prop)
    (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with t
  rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
  simp only [Dyson.conformal,id_eq,Dyson.scale,ofReal_pow,ofReal_div,ofReal_neg,ofReal_one]
  ring

def Has (w : Cutoffs) (z : ℂ) (f : Wave) :=
  Integrable f (window w) ∧ z = ∫ t, f t ∂window w

lemma Has.add {f g : Wave} {z y : ℂ} (h : Has w z f) (j : Has w y g) :
    Has w (z+y) (fun t => f t + g t) :=
  ⟨h.1.add j.1, by rw [integral_add h.1 j.1,h.2,j.2]⟩
lemma Has.congr {f g : Wave} {z : ℂ} (h : Has w z f)
    (e : ∀ x, inside w x → f x = g x) : Has w z g := by
  have he : f =ᵐ[window w] g := (support w).mono e
  exact ⟨h.1.congr he,h.2.trans (integral_congr_ae he)⟩
lemma Has.sum {ι : Type} [Fintype ι] {f : ι → Wave} {z : ι → ℂ}
    (h : ∀ i, Has w (z i) (f i)) : Has w (∑ i, z i) (fun t => ∑ i, f i t) := by
  have hi : ∀ i ∈ (Finset.univ : Finset ι), Integrable (f i) (window w) := fun i _ => (h i).1
  exact ⟨integrable_finsetSum _ hi, by rw [integral_finsetSum _ hi]; exact Finset.sum_congr rfl (fun i _ => (h i).2)⟩

lemma noPoint (w : Cutoffs) (x : ℝ) : ∀ᵐ t ∂window w, t ≠ x := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply Measure.absolutelyContinuous_restrict.ae_le
  exact ae_iff.mpr (by simp)

lemma peel (i : Fin (n+1)) {F : Times (n+1) → ℂ} (h : Integrable F (base (window w) (n+1))) :
    Has w (∫ t, F t ∂base (window w) (n+1))
      (fun x => ∫ t, F (put i x t) ∂base (window w) n) := by
  have p := (measurePreserving_piFinSuccAbove (fun _ => window w) i).symm _
  have j := (p.integrable_comp h.aestronglyMeasurable).mpr h
  have e := (p.integral_comp' F).symm.trans (integral_prod _ j)
  exact ⟨j.integral_prod_left,e⟩

lemma distinct_times (w : Cutoffs) :
    ∀ᵐ t ∂base (window w) (n+1), Function.Injective t := by
  unfold Function.Injective
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : j=i
  · exact Eventually.of_forall fun _ _ => h.symm
  obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq h
  subst j
  have a : ∀ᵐ r ∂(window w).prod (base (window w) n), r.2 z ≠ r.1 := by
    apply (Measure.ae_prod_iff_ae_ae (by exact (measurableSet_eq_fun
      ((measurable_pi_apply (X := fun _ : Fin n => ℝ) z).comp measurable_snd) measurable_fst).compl)).mpr
    exact Eventually.of_forall fun x =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => window w) z).ae (noPoint w x)
  have b : ∀ᵐ r ∂(base (window w) (n+1)), r (i.succAbove z) ≠ r i :=
    (measurePreserving_piFinSuccAbove (fun _ => window w) i).quasiMeasurePreserving.ae a
  exact b.mono fun _ h₁ he => (h₁ he.symm).elim

def topSite (i : Fin (n+1)) : Set (Times (n+1)) := {t | ∀ j, t j ≤ t i}
lemma topMeas (i : Fin (n+1)) : MeasurableSet (topSite i) := by
  unfold topSite
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

def slice (w : Cutoffs) (F : Times (n+1) → ℂ) (i : Fin (n+1)) (x : ℝ) :=
  ∫ t, F (put i x t) ∂base (window (cap w x)) n

lemma topSlice {F : Times (n+1) → ℂ} (i : Fin (n+1)) (h : Integrable F (base (window w) (n+1))) :
    Has w (∫ t, (topSite i).indicator F t ∂base (window w) (n+1)) (slice w F i) := by
  apply (peel i (h.indicator (topMeas i))).congr
  intro x hx
  let A : Set (Times n) := univ.pi (fun _ => Iic x)
  have ha : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have H (t : Times n) : put i x t ∈ topSite i ↔ t ∈ A := by
    change (∀ j, put i x t j ≤ put i x t i) ↔ _
    simp only [put,Fin.insertNth_apply_same]
    constructor
    · intro h j _
      simpa only [Fin.insertNth_apply_succAbove,mem_Iic] using h (i.succAbove j)
    · intro hh j
      by_cases e : j=i
      · subst j; simp
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
      rw [Fin.insertNth_apply_succAbove]
      exact hh k trivial
  have he : (fun t => (topSite i).indicator F (put i x t)) = A.indicator (fun t => F (put i x t)) := by
    funext t
    by_cases e : t ∈ A
    · rw [indicator_of_mem ((H t).mpr e),indicator_of_mem e]
    · rw [indicator_of_notMem (mt (H t).mp e),indicator_of_notMem e]
  rw [he,integral_indicator ha]
  unfold A Window.base slice
  rw [Measure.restrict_pi_pi]
  simp only [smaller hx,Window.base]

theorem latest {F : Times (n+1) → ℂ} (h : Integrable F (base (window w) (n+1))) :
    Has w (∫ t, F t ∂base (window w) (n+1)) (fun x => ∑ i, slice w F i x) := by
  have r := Has.sum (fun i => topSlice i h)
  have e : (∫ t, F t ∂base (window w) (n+1)) =
      ∑ i, ∫ t, (topSite i).indicator F t ∂base (window w) (n+1) := by
    rw [← integral_finsetSum _ (fun i _ => h.indicator (topMeas i))]
    apply integral_congr_ae
    filter_upwards [distinct_times w] with t ht
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
    have hm : t ∈ topSite i := fun j => hi j (Finset.mem_univ _)
    rw [Finset.sum_eq_single i,indicator_of_mem hm]
    · intro j _ hj
      exact indicator_of_notMem (fun (hn : t ∈ topSite j) => hj (ht (le_antisymm (hm j) (hn i)))) _
    · simp
  rw [e]; exact r
end MWZ.Link
