module
public import MWZ.SwitchPhysical
/-! Identify the zero-switch pieces before removing any endpoint.
No endpoint claim for the unsplit local plus ordered part is implicit. -/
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

theorem zero_split (hs : 0<s) (hd : 0<d) (B : HardBand d D k)
    (C : k 0+k 1+(k 2+k 3)=0) :
    bothSoft w p 0 k s = Probe.diagonal p s k w w ∧
    independent w p 0 k = Common.factor p k w w + Common.remainder p w k := by
  have h := same_window w p hs hd B C
  rw [← release w p hs hd B C,← release w p (shift_pos p.m hs) hd B C,
    roll _ _ _ hs,initial] at h
  have r := Common.trees p w k hs hd B C
  rw [← release w p hs hd B C,initial,Common.kept] at r
  constructor
  · linear_combination h / 2
  · linear_combination r - h / 2

include H in
lemma dyson (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) :
    Tendsto (fun s => Link.dyson4 w p p.BG (Y s) - bothSoft w p 0 (X 0) s -
      independent w p 0 (X 0)) pos0 (𝓝 (Link.complementary w p (X 0))) := by
  have j := (Common.action p H g pot hg w).sub_const (Common.remainder p w (X 0))
  rw [add_sub_cancel_left] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨L,R⟩ := zero_split w p (mem_Ioi.mp hs) H.lower H.refband
    (by rw [H.zero.1,H.zero.2,add_zero])
  rw [L,R,Common.kept]
  abel

abbrev path := pos0.curry pos0

lemma soft_first :
    Tendsto Prod.snd path pos0 ∧ Tendsto Prod.fst path pos0 ∧
    Tendsto (fun t : ℝ × ℝ => Tilt.rate t.2 t.1) path (𝓝 0) := by
  refine ⟨tendsto_snd.mono_left curry_le_prod,tendsto_fst.mono_left curry_le_prod,?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [eventually_curry_iff]
  refine .of_forall fun e => ?_
  have t : Tendsto (fun s => Tilt.rate s e) pos0 (𝓝 0) := by
    simpa only [Tilt.rate,id_eq,pos0,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] using
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := (0:ℝ)))).pow 2).div_const (e^23)
  exact Metric.tendsto_nhds.mp t ε hε

include H in
theorem paths (ha : p.α ≠ 0) :
    Tendsto (fun t : ℝ × ℝ => full p t.1 X t.2 - printed p t.2 (X 0)) path (𝓝 0) ∧
    Tendsto (fun s : ℝ => full p (s^((1:ℝ)/24)) X s - printed p s (X 0)) pos0 (𝓝 0) :=
  ⟨endpoint_check p H soft_first.1 soft_first.2.1 soft_first.2.2 ha,
    endpoint_check p H tendsto_id Tilt.diagonal_rate.1 Tilt.diagonal_rate.2 ha⟩
end MWZ.Switch
