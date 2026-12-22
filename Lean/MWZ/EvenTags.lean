module
public import MWZ.EvenPast
/-! Uniform bounds for all seven ordered cubic terms. -/
open Complex Filter Asymptotics Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Even
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
open MWZ.Wedge
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
open MWZ.Window.Late
variable {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
    (ha : a<0) (eq : mag i = mag j) (he : 0<e) (he' : e≤1)

include hk hl ha he he' in
lemma past_tags (m : ℝ) (z : Tag) :
    Tendsto (fun x : ℝ × ℝ => (cubic (W a x.2) p q k l m e x.1 z -
      Tilt.plain (W a x.2) p q m e k l z)/(x.1:ℂ)^(3/2:ℂ)) joint (𝓝 0) := by
  obtain ⟨P⟩ := available p
  let d := min (mag k) (mag l)
  let D := max (mag k) (mag l)
  have hd : 0<d := lt_min hk hl
  have hD : 0<D := hk.trans_le (le_max_left _ _)
  have b₁ : Band d D k := ⟨min_le_left _ _,le_max_left _ _⟩
  have b₂ : Band d D l := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨c,b⟩ := Tilt.arm_degrees P d D
  rcases z with y|⟨_|_,y⟩
  · exact past_limit p q m ha he he' 0 (fun w => direct_reg w p k l (!q) y)
      (direct_growth p hl hk (!q) y) c (fun _ => one_far (!q) P hd hD b₁ b₂ y)
  · exact past_limit p q m ha he he' 0 (fun w => mix_reg w p k l hl (!q) y)
      (mixed_growth p hl hk (!q) y) b (fun _ => two_far (!q) P hd hD b₁ b₂ y)
  · exact past_limit p q m ha he he' 0 (fun w => mix_reg w p l k hk (!q) y)
      (mixed_growth p hk hl (!q) y) b (fun _ => two_far (!q) P hd hD b₂ b₁ y)

lemma adjust (hh : 0<h) (A B D : ℂ) :
    (A-(h:ℂ)^3*B)/(h:ℂ)^(9/2:ℂ) =
      (A-(h:ℂ)^3*D)/(h:ℂ)^(9/2:ℂ) + (D-B)/(h:ℂ)^(3/2:ℂ) := by
  rw [← Mean.scale9_eq hh,Mean.scale9]
  have t := ofReal_ne_zero.mpr hh.ne'
  have u : (h:ℂ)^(3/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl t)
  field_simp
  ring

def piece (k l : Vec) (e h : ℝ) (z : Tag) :=
  if hh : 0<h then Tilt.sumEnd p q (Mean.up h k) (Mean.up h l)
      (fun _ G r => against (phys w hh) (Tilt.tilt (e/h) G) r
        (Trace.residual p hi hj q (phys w hh))) z else 0

include hk hl eq he he' in
lemma each (z : Tag) :
    Tendsto (fun x : ℝ × ℝ =>
      (piece (W a x.2) p q hi hj k l e x.1 z -
       (x.1:ℂ)^3 * Tilt.plain (W a x.2) p q (mag j) e k l z)/(x.1:ℂ)^(9/2:ℂ)
       - Mean.cycle p q x.1 * tag p q hi hj ha k l e z x) joint (𝓝 0) := by
  apply (past_tags p q hk hl ha he he' (mag j) z).congr'
  filter_upwards [start,both.eventually (Ioo_mem_nhdsLT ha)] with x hx hx'
  have hw : (W a x.2).a ≤ x.1*(W a x.2).b := by rw [window_eq ha hx.2]; exact hx'.1.le
  rw [piece,dite_eq_left hx.1,adjust hx.1 _ _ (cubic (W a x.2) p q k l (mag j) e x.1 z),
    change_tag _ p q hi hj hk hl eq he hx.1 hw]
  have j' : low (W a x.2) p q hi hj k l e x.1 z = tag p q hi hj ha k l e z x := by
    unfold low tag row val R
    rw [window_eq ha hx.2]
    rfl
  rw [j',add_sub_cancel_left]

end MWZ.Even
