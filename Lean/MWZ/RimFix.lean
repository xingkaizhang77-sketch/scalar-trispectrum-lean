module
public import MWZ.RimReading
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late
open MWZ.Probe MWZ.Pure MWZ.LogPlane MWZ.Moving MWZ.Spectrum
variable {θ k r h x s l e a d : ℝ} {w W : Cutoffs} (ht : Allowed θ θ) (p : Model)
    (hk : 0<k) (hr : 0<r)

open MWZ.Moment (diff diff_lim)
variable (hp : 0<p.l) (hs : 0<s) (hh : 0<h) (hu : h≤1) (kr : k<r/h)
  (hx : 0<x) (hx' : x≤1) (z : Bool)

open MWZ.Late
lemma fixed {C : ℝ} (f : ℝ → ℂ) (t : ∀ {x y : ℝ},
    0<x → x≤1 → 0<y → y≤x → ‖f x - f y‖ ≤ C * rate h x) :
    Inner.has (fun b => f (-b)) := by
  suffices ∃ u, Tendsto f pos0 (𝓝 u) from
    this.imp (fun _ v => v.comp Shore.flip)
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  let D := {x | 0<x ∧ x≤1 ∧ C*rate h x < ε}
  have l : Tendsto (fun x => C*rate h x) pos0 (𝓝 0) := by
    have u : Tendsto (fun x : ℝ => x^((1:ℝ)/16)) pos0 (𝓝 0) := by
      simpa only [ContinuousWithinAt,id_eq,Real.zero_rpow (by norm_num : (1:ℝ)/16≠0)] using
        (continuousAt_id.rpow_const (p:=(1:ℝ)/16) (Or.inr (by norm_num : 0≤(1:ℝ)/16)) :
          ContinuousAt (fun x : ℝ => x^((1:ℝ)/16)) 0).continuousWithinAt (s:=Ioi 0)
    simpa only [rate,mul_zero] using (u.const_mul (h⁻¹^33)).const_mul C
  have u : D ∈ pos0 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos,l.eventually (gt_mem_nhds he)] with x hx m
    exact ⟨hx.1,hx.2.le,m⟩
  refine ⟨f '' D,mem_map.mpr (mem_of_superset u (subset_preimage_image f _)),?_⟩
  rintro _ ⟨x,⟨a,b,c⟩,rfl⟩ _ ⟨y,⟨j,k,l⟩,rfl⟩
  rw [dist_eq_norm]
  rcases le_total y x with v|v
  · exact lt_of_le_of_lt (t a b j v) c
  rw [norm_sub_rev]
  exact lt_of_le_of_lt (t j k a v) l

include ht hp hk hr hs in
theorem finish_second (ha : 0≤a) (hd : 0≤d) (hd' : d≤1) :
    Inner.finishes (fun X => diff d (signal θ p k r s z X.1 (-X.2)) 2 a) := by
  obtain ⟨C,_,v⟩ := control ht p hk hr hp hs z
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hk),Ioo_mem_nhdsGT one_pos] with h hv hx
  have g : k<r/h := (lt_div_iff₀ hv.1).mpr ((mul_comm k h).trans_lt ((lt_div_iff₀ hk).mp hv.2))
  exact fixed (h:=h) (C:=C) (fun x => diff d (signal θ p k r s z h x) 2 a)
    (fun j k u y => v hv.1 hx.2.le g j k u y ha hd hd')

end MWZ.Rim
