module
public import MWZ.OrdersGap
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Sector
open MWZ.Spectrum MWZ.Window Ordered

variable {h T r : ℝ} {F : ℝ×ℝ → ℂ}

def domain (h : ℝ) (W : ℝ×ℝ) :=
  {z : ℝ×ℝ | h*z.1*z.2 ∈ Ioc (-W.2) (-W.1) ∧ z.2 ∈ Ioc (-W.2) (-W.1)}

def cap (h T : ℝ) := {z : ℝ×ℝ | h*z.1*z.2 ≤ -T ∧ z.2 ≤ -T}

def window (h : ℝ) (F : ℝ×ℝ → ℂ) (W : ℝ×ℝ) :=
  ∫ z, (domain h W).indicator F z ∂planeMeasure

lemma md (h : ℝ) (W : ℝ×ℝ) : MeasurableSet (domain h W) :=
  (measurableSet_Ioc.preimage ((measurable_const.mul measurable_fst).mul measurable_snd)).inter
    (measurableSet_Ioc.preimage measurable_snd)

lemma exhaust {α : Type} {l : Filter α} [l.IsCountablyGenerated] {u : α → ℝ×ℝ}
    {G : ℝ×ℝ → ℂ} (hf : Integrable F planeMeasure)
    (g : ∀ z ∈ Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ), ∀ᶠ x in l, (domain h (u x)).indicator F z = G z) :
    Tendsto (fun x => window h F (u x)) l (𝓝 (∫ z, G z ∂planeMeasure)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖)
    (.of_forall fun x => (hf.indicator (md h (u x))).aestronglyMeasurable)
    (.of_forall fun x => .of_forall fun z => ?_) hf.norm ?_
  · by_cases a : z ∈ domain h (u x) <;> simp [a]
  filter_upwards [Central.support] with z hz
  exact tendsto_const_nhds.congr' ((g z hz).mono fun _ a => a.symm)

lemma less (x : ℝ) : ∀ᶠ T in atBot, x≤ -T :=
  (eventually_le_atBot (-x)).mono fun _ g => by linarith
lemma more {x : ℝ} (hx : 0<x) : ∀ᶠ r in future, -r < x :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (neg_lt_zero.mpr hx))).mono
    fun _ g => by linarith

lemma joint_window (hh : 0<h) (hf : Integrable F planeMeasure) :
    Tendsto (window h F) Tilt.ends (𝓝 (∫ z, F z ∂planeMeasure)) := by
  apply exhaust (u:=id) hf
  intro z hz
  have x := mul_pos (mul_pos hh hz.1.1) (mem_Ioi.mp hz.2)
  filter_upwards [tendsto_fst.eventually (less (h*z.1*z.2)),tendsto_fst.eventually (less z.2),
    tendsto_snd.eventually (more x), tendsto_snd.eventually (more (mem_Ioi.mp hz.2))]
    with W a b c d
  exact indicator_of_mem (show z ∈ domain h W from ⟨⟨c,a⟩,d,b⟩) _

lemma closing_window (T : ℝ) (hh : 0<h) (hf : Integrable F planeMeasure) :
    Tendsto (fun r => window h F (T,r)) future
      (𝓝 (∫ z, (cap h T).indicator F z ∂planeMeasure)) := by
  apply exhaust hf
  intro z hz
  filter_upwards [more (mul_pos (mul_pos hh hz.1.1) (mem_Ioi.mp hz.2)),
    more (mem_Ioi.mp hz.2)] with r c d
  have g : (z ∈ domain h (T,r)) ↔ (z ∈ cap h T) := by
    simp only [cap,domain,mem_ofPred_eq,mem_Ioc,c,d,true_and]
  by_cases a : z ∈ cap h T
  · rw [indicator_of_mem a,indicator_of_mem (g.mpr a)]
  rw [indicator_of_notMem a,indicator_of_notMem (fun b => a (g.mp b))]

lemma past_window (r : ℝ) (_hh : 0<h) (lh : h≤1) (hf : Integrable F planeMeasure) :
    Tendsto (fun T => window h F (T,r)) atBot
      (𝓝 ((∫ z, F z ∂planeMeasure) - (∫ z in strip h (-r), F z ∂planeMeasure))) := by
  rw [← integral_indicator (ms h (-r)),← integral_sub hf (hf.indicator (ms h (-r)))]
  apply exhaust hf
  intro z hz
  filter_upwards [less (h*z.1*z.2),less z.2] with T a b
  have x : h*z.1*z.2 ≤ z.2 := mul_le_of_le_one_left (mem_Ioi.mp hz.2).le
    ((mul_le_of_le_one_left hz.1.1.le lh).trans hz.1.2.le)
  by_cases g : z ∈ strip h (-r)
  · rw [indicator_of_mem g,indicator_of_notMem (show z ∉ domain h (T,r) from fun h =>
      not_lt.mpr g h.1.1),sub_self]
  have k : -r < h*z.1*z.2 := lt_of_not_ge g
  rw [indicator_of_notMem g,indicator_of_mem
    (show z ∈ domain h (T,r) from ⟨⟨k,a⟩,k.trans_le x,b⟩),sub_zero]

lemma ends_window (hh : 0<h) (lh : h≤1) (hf : Integrable F planeMeasure) :
    Ends (window h F) (∫ z, F z ∂planeMeasure) := by
  refine ⟨joint_window hh hf,.of_forall fun r => ?_,.of_forall fun T => ?_⟩
  · rw [past,(past_window r hh lh hf).limUnder_eq]
    exact past_window r hh lh hf
  rw [late,(closing_window T hh hf).limUnder_eq]
  exact closing_window T hh hf

end MWZ.Orders.Sector
