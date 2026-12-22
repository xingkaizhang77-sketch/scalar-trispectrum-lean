module
public import MWZ.OpenDirect
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! All 98 terms after the initial cutoff and common damping are removed. The remaining later damping and the common final surface are explicit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

variable (W : Cutoffs) (hb : -1 ≤ W.b) (p : Model) (hp : 0<p.l) {δ : ℝ} (hd : 0<δ)

lemma regroup (K : Mom) (e δ : ℝ) :
    directSum p W K e δ + mixedSum p W K e δ = Rate.localPart W p e δ true K := by
  unfold directSum mixedSum Rate.localPart Rate.factors Rate.sequence
  rw [add_add_add_comm]
  congr 1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul,Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases z with x|⟨_|_,y⟩ <;> simp only [Tilt.sumEnd,pairTime,Fintype.sum_sum_type]

def result (K : Mom) (hl : 0<mag (K 1)) (eq : mag (K 0) = mag (K 1)) (b δ : ℝ) :=
  directLimit p K b δ + mixedLimit p K hl eq b δ

include hb hp hd in
theorem ledger (K : Mom) (hl : 0<mag (K 1)) (eq : mag (K 0) = mag (K 1))
    (hz : K 0+K 1=0) (hm : 0<mag (K 2)) (hn : 0<mag (K 3)) :
    Tendsto (fun d : ℝ × ℝ => Rate.localPart (Sector.clip W d.2) p d.1 δ true K)
      scan (𝓝 (result p K hl eq W.b δ)) := by
  apply ((direct_sum W hb p K hl eq hz hm hn hd).add (mixed_sum W hb p hp K hl eq hz hm hn hd)).congr'
  exact .of_forall fun _ => regroup _ _ _ _ _

lemma read_inner {f : ℝ × ℝ → ℂ} {g : ℝ → ℂ} {z : ℂ}
    (h : Tendsto f scan (𝓝 z))
    (k : ∀ᶠ d in pos0, Tendsto (fun x => f (d,x)) atBot (𝓝 (g d))) :
    Tendsto g pos0 (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have a := Metric.tendsto_nhds.mp h (ε/2) (by positivity)
  rw [scan,eventually_curry_iff] at a
  filter_upwards [a,k] with d hd h'
  exact lt_of_le_of_lt (le_of_tendsto (h'.dist tendsto_const_nhds)
    (hd.mono fun _ hx => hx.le)) (by linarith)

variable {k r : ℝ} (hk : 0<k) (kr : k<r)
lemma shape (hk : 0<k) (kr : k<r) :
    let K := Geometry.quad k r 0
    0<mag (K 1) ∧ mag (K 0)=mag (K 1) ∧ K 0+K 1=0 ∧ 0<mag (K 2) ∧ 0<mag (K 3) := by
  have hr := hk.trans kr
  obtain ⟨a,b,c,f⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
  refine ⟨b.symm ▸ hk,a.trans b.symm,?_,c.symm ▸ hr,f.symm ▸ hr⟩
  apply (Geometry.duo k r 0).1.trans
  ext i
  fin_cases i <;> rfl

def value (b δ : ℝ) :=
  result p (Geometry.quad k r 0) (shape hk kr).1 (shape hk kr).2.1 b δ

include hb hp hd in
theorem anchored :
    Tendsto (fun e => Rate.anchored W p k r e δ) pos0 (𝓝 (value p hk kr W.b δ)) := by
  obtain ⟨a,b,c,d,f⟩ := shape hk kr
  exact read_inner (ledger W hb p hp hd _ a b c d f) (Rate.compare W p hk kr hd).1

include hb hp hd in
theorem read :
    Tendsto (fun t : ℝ × ℝ => Sector.six W p k r (t.1^((1:ℝ)/24)) δ t.2 t.1 false)
      (pos0.curry pos0) (𝓝 (value p hk kr W.b δ)) := by
  have h := ((anchored W hb p hp hd hk kr).comp Tilt.diagonal_rate.1).comp
    (show Tendsto Prod.fst (pos0.curry pos0) pos0 from tendsto_fst.mono_left curry_le_prod)
  have y := (Rate.read W p hk kr hd).add h
  rw [zero_add] at y
  apply y.congr'
  filter_upwards with t
  exact sub_add_cancel _ _
end MWZ.OpenEnd
