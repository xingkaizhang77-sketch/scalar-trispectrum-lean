module
public import MWZ.WedgeScale
/-! Remove the common upper endpoint at fixed lower endpoint after summing the SK signs. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Tilt MWZ.Window.Late
def slice (a : ℝ) (n : ℕ) := Set.univ.pi (fun _ : Fin n => Ici a)

lemma future_window {F : Times n → ℂ} (g : Integrable F (base allTime n))
    {a : ℝ} (ha : a < 0) :
    Tendsto (fun b : ℝ => ∫ y, F y ∂base (window (Switch.windowAt (a,b))) n)
      future (𝓝 (∫ y in slice a n, F y ∂base allTime n)) := by
  have m (b : ℝ) : MeasurableSet (@cutAt n (a,b)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [← integral_indicator (show MeasurableSet (slice a n) from
    MeasurableSet.univ_pi fun _ => measurableSet_Ici)]
  have t : Tendsto (fun b : ℝ => ∫ y, (cutAt (a,b)).indicator F y ∂base allTime n)
      future (𝓝 (∫ y, (slice a n).indicator F y ∂base allTime n)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ g.norm ?_
    · exact .of_forall fun b => g.aestronglyMeasurable.indicator (m b)
    · exact .of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
    · filter_upwards [support n] with y hy
      have k : ∀ᶠ b in future, ∀ j, y j ≤ b := by
        rw [eventually_all]
        exact fun j => (show ∀ᶠ b in future, b ∈ Ioo (y j) 0 from Ioo_mem_nhdsLT (hy j)).mono (fun _ d => d.1.le)
      apply tendsto_const_nhds.congr'
      filter_upwards [k] with b hb
      have z : y ∈ cutAt (a,b) ↔ y ∈ slice a n := by
        simp only [cutAt,slice,Set.mem_pi,mem_Icc,mem_Ici,hb,and_true]
      by_cases r : y ∈ slice a n
      · rw [indicator_of_mem r,indicator_of_mem (z.mpr r)]
      · rw [indicator_of_notMem r,indicator_of_notMem (mt z.mp r)]
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [Switch.windowAt,dite_eq_left (show (a,b).1 < 0 ∧ (a,b).2 < 0 from ⟨ha,hb⟩),
    ← Tilt.cut_eq,← integral_indicator (Span.box_ms _)]
  rfl
variable {a : ℝ} {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
    (q u : Bool)
open MWZ.Tilt in
lemma after (ha : a < 0) {v : ℝ} {G : Weight n} {r : Fin n} (he : 0<e) (he' : e≤1)
    (reg : ∀ w, Order.acceptable w G)
    {j : ℕ} {C : ℝ → ℝ} (c : Degree j C)
    (m : ∀ L : ℝ, 1 ≤ L → ∀ t : Times n, (∀ i, t i ∈ Ico (-L) 0) →
      ‖signedEnd v G r t‖ ≤ C L * majorant L t) :
    Tendsto (fun t => Switch.signed (Switch.windowAt (a,t)) e v G r) future (𝓝 (∫ y in slice a n, Tilt.signed e v G r y ∂base allTime n)) := by
  refine (future_window (abs_moment he he' reg c m) ha).congr' (.of_forall fun t => ?_)
  simp only [Switch.signed,Split.moment]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    exact .of_forall fun y => by simp only [Tilt.signed,signedEnd,Finset.mul_sum,Tilt.tilt,mul_assoc]
  exact fun a _ => on_box ((Common.regular _ e (reg _) a).mul (power_reg _ _ _))


def cutArm (a : ℝ) (k l : Vec) (q u : Bool) (e : ℝ) :=
  ∑ z : Order.Tag, Tilt.sumEnd p (!q) k l
    (fun n G r => ∫ y in slice a n, Tilt.signed e (index p.m u) G r y ∂base allTime n) z

open MWZ.Tilt in
include hk hl in
theorem finish (ha : a < 0) (he : 0<e) (he' : e≤1) :
    Tendsto (fun t => Switch.fold (Switch.windowAt (a,t)) p e k l q u) future (𝓝 (cutArm p a k l q u e)) := by
  unfold cutArm Switch.fold
  refine tendsto_finsetSum Finset.univ fun z _ => ?_
  obtain ⟨R⟩ := available p
  let d := min (mag k) (mag l)
  let D := max (mag k) (mag l)
  have hd : 0<d := lt_min hk hl
  have hD : 0<D := hk.trans_le (le_max_left _ _)
  have i : Band d D k := ⟨min_le_left _ _,le_max_left _ _⟩
  have j : Band d D l := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨c,b⟩ := arm_degrees R d D
  let v := index p.m u
  rcases z with y|⟨_|_,y⟩ <;> simp only [sumEnd,Bool.not_not]
  · exact after ha he he' (fun w => direct_reg w p k l q y)
      c (fun _ => Tilt.single R hd hD i j q v y)
  · exact after ha he he' (fun w => mix_reg w p k l hl q y)
      b (fun _ => double R hd hD i j q v y)
  · exact after ha he he' (fun w => mix_reg w p l k hk q y)
      b (fun _ => double R hd hD j i q v y)

end MWZ.Wedge
