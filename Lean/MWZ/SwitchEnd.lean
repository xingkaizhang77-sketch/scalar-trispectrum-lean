module
public import MWZ.SwitchFold
/-! Joint removal of the initial and final surfaces at positive damping.
Absolute convergence is used only after summing the internal SK signs. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e : ℝ)

open MWZ.Moving MWZ.FiniteCollapsed MWZ.Spectrum
variable {n : ℕ}

def windowAt (t : ℝ × ℝ) : Cutoffs :=
  if h : t.1 < 0 ∧ t.2 < 0 then ⟨t.1,t.2,h.1,h.2⟩ else ⟨-2,-1,by norm_num,by norm_num⟩

open MWZ.Tilt in
lemma windows {F : Times n → ℂ} (h : Integrable F (base allTime n)) :
    Tendsto (fun t => ∫ y, F y ∂base (window (windowAt t)) n)
      ends (𝓝 (∫ y, F y ∂base allTime n)) := by
  have m (v : ℝ × ℝ) : MeasurableSet (@cutAt n v) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have t : Tendsto (fun v => ∫ y, (cutAt v).indicator F y ∂base allTime n)
      ends (𝓝 (∫ y, F y ∂base allTime n)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h.norm ?_
    · exact .of_forall fun v => h.aestronglyMeasurable.indicator (m v)
    · exact .of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
    · filter_upwards [support n] with y hy
      exact tendsto_const_nhds.congr' ((eventually_in y hy).mono fun _ u =>
        (indicator_of_mem u F).symm)
  apply t.congr'
  filter_upwards [allowed_ends] with v hv
  rw [windowAt,dite_eq_left hv,← Tilt.cut_eq,← integral_indicator (Span.box_ms _)]
  rfl

variable {e : ℝ} {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
    (q u : Bool)
open MWZ.Tilt in
lemma remove {v : ℝ} {G : Weight n} {r : Fin n} (he : 0<e) (he' : e≤1)
    (reg : ∀ w, Order.acceptable w G)
    {j : ℕ} {C : ℝ → ℝ} (c : Degree j C)
    (m : ∀ L : ℝ, 1 ≤ L → ∀ t : Times n, (∀ i, t i ∈ Ico (-L) 0) →
      ‖signedEnd v G r t‖ ≤ C L * majorant L t) :
    Tendsto (fun t => Switch.signed (windowAt t) e v G r) ends (𝓝 (momentValue e v G r)) := by
  refine (windows (abs_moment he he' reg c m)).congr' (.of_forall fun t => ?_)
  simp only [Switch.signed,Split.moment]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    exact .of_forall fun y => by simp only [Tilt.signed,signedEnd,Finset.mul_sum,tilt,mul_assoc]
  exact fun a _ => on_box ((Common.regular _ e (reg _) a).mul (power_reg _ _ _))

def arm (k l : Vec) (q u : Bool) (e : ℝ) :=
  ∑ z : Order.Tag, Tilt.valued p (!q) (!u) k l e z

open MWZ.Tilt in
include hk hl in
theorem arm_window (he : 0<e) (he' : e≤1) :
    Tendsto (fun t => fold (windowAt t) p e k l q u) ends (𝓝 (arm p k l q u e)) := by
  unfold arm fold
  refine tendsto_finsetSum Finset.univ fun z _ => ?_
  simp only [valued,Bool.not_not]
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
  · exact remove he he' (fun w => direct_reg w p k l q y)
      c (fun _ => Tilt.single R hd hD i j q v y)
  · exact remove he he' (fun w => mix_reg w p k l hl q y)
      b (fun _ => double R hd hD i j q v y)
  · exact remove he he' (fun w => mix_reg w p l k hk q y)
      b (fun _ => double R hd hD j i q v y)
end MWZ.Switch
