module
public import MWZ.SwitchRead
/-! The nonlocal check starts with samples of the finite Hankel integrals.
The regime includes a diagonal path and the iterated soft-then-switch limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e : ℝ)

open MWZ.Angle MWZ.Moving MWZ.Spectrum MWZ.FiniteCollapsed
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a : ℝ} (H : Family Y X a d D)
  {ι : Type} {l : Filter ι} {E S : ι → ℝ} (soft : Tendsto S l pos0)
  (release : Tendsto E l pos0)
  (rate : Tendsto (fun t => Tilt.rate (S t) (E t)) l (𝓝 0))

lemma nested {f : ι → ℝ} {r : Filter ℝ} (h : Tendsto f l r) :
    Tendsto (fun z : ι × ℝ × ℝ => f z.1) (l.curry Tilt.ends) r :=
  h.comp (tendsto_fst.mono_left curry_le_prod)

lemma positive {f : ι → ℝ} (h : Tendsto f l pos0) :
    ∀ᶠ x in l, 0 < f x ∧ f x ≤ 1 :=
  (h.eventually (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))).mono fun _ t => ⟨t.1,t.2.le⟩

include H soft release rate in
theorem nonlocal_check (ha : p.α ≠ 0) :
    Tendsto (fun z : ι × ℝ × ℝ =>
      channelPart (windowAt z.2) p (E z.1) X (S z.1) true -
      printed p (S z.1) (X 0)) (l.curry Tilt.ends) (𝓝 0) := by
  have h := extraction p H (nested soft) (positive (nested release))
    (nested rate) (fun z => windowAt z.2) true
  have a : Tendsto (fun z : ι × ℝ × ℝ =>
      bothSoft (windowAt z.2) p (E z.1) (X 0) (S z.1) -
      printed p (S z.1) (X 0)) (l.curry Tilt.ends) (𝓝 0) := by
    refine cascade (waveform p H release ha S (soft.eventually self_mem_nhdsWithin)) ?_
    filter_upwards [positive release] with t ht
    exact (result_window p _ H (S t) ht.1 ht.2).sub_const _
  simpa only [ite_true,sub_add_sub_cancel,zero_add] using h.add a

lemma after_windows {F : ι → (ℝ × ℝ) → ℂ} {g : ι → ℂ}
    (h : Tendsto (fun z : ι × ℝ × ℝ => F z.1 z.2) (l.curry Tilt.ends) (𝓝 0))
    (a : ∀ᶠ x in l, Tendsto (F x) Tilt.ends (𝓝 (g x))) : Tendsto g l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have b := Metric.tendsto_nhds.mp h (ε/2) (by positivity)
  rw [eventually_curry_iff] at b
  filter_upwards [a,b] with x hx bx
  obtain ⟨v,i,j⟩ := ((Metric.tendsto_nhds.mp hx (ε/2) (by positivity)).and bx).exists
  rw [dist_comm] at i
  exact (dist_triangle _ (F x v) _).trans_lt (by linarith)

include H soft release rate in
theorem endpoint_check (ha : p.α ≠ 0) :
    Tendsto (fun t => full p (E t) X (S t) - printed p (S t) (X 0)) l (𝓝 0) := by
  apply after_windows (F := fun x t => channelPart (windowAt t) p (E x) X (S x) true -
    printed p (S x) (X 0)) (nonlocal_check p H soft release rate ha)
  filter_upwards [soft.eventually (measured p H),positive release] with x h hx
  exact (h _ hx.1 hx.2).sub_const _
end MWZ.Switch
