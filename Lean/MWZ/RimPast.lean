module
public import MWZ.RimFinite
public import MWZ.MomentSix
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late
open MWZ.Probe MWZ.Pure MWZ.LogPlane MWZ.Moving MWZ.Spectrum
variable {θ k r h x s l e a d : ℝ} {w W : Cutoffs} (ht : Allowed θ θ) (p : Model)
    (hk : 0<k) (hr : 0<r)

/-- Unprojected, full-mode channel on the two tilted contours. -/
def data (w : Cutoffs) (θ : ℝ) (p : Model) (k r h s e y : ℝ) :=
  Sector.sum w θ p (Geometry.quad k (r/h) s) s e (y/h) collapsed

include ht hk hr in
theorem past :
    ∃ C : ℝ, 0≤C ∧ ∀ {w W : Cutoffs} {s h e l d a x : ℝ},
      -x≤w.b → -x≤W.b → x≤1 → 0<h → h≤1 → 0≤a → 0≤d → d≤1 → 0<l → l≤1 → l≤e →
      0<s → s≤min k r/4 →
      ‖Moment.diff d (data w θ p k r h s e) 2 a - Moment.diff d (data W θ p k r h s e) 2 a‖ ≤
        C * loss l h x := by
  obtain ⟨C,c,g⟩ := finite p (lt_min hk hr) (hk.trans_le (le_max_left k r))
  refine ⟨C,c,?_⟩
  intro w W s h e l d a x bw bW hx hh hu ha hd h1 hl hl' he hs hs'
  have R := div_pos hr hh
  have E := hl.trans_le he
  have U : r ≤ r/h := (le_div_iff₀ hh).mpr (mul_le_of_le_one_right hr.le hu)
  have J : 3*s<min k (r/h) := lt_of_lt_of_le (by linarith : 3*s<min k r) (min_le_min_left k U)
  let K := Geometry.quad k (r/h) s
  have j := Pure.quad hk R hs J
  have L (X : Cutoffs) (y : ℝ) (hy : 0≤y) :
      Tendsto (Sector.start X p K s e (y/h)) atBot (𝓝 (data X θ p k r h s e y)) := by
    unfold data
    rw [Pure.real X p (Action.mu_pos p.principal).ne' hs j ht E (div_nonneg hy hh.le)]
    exact Sector.real_limit X p hs j.1 E (div_nonneg hy hh.le)
  have t (X : Cutoffs) := Moment.diff_lim (f:=fun z y => Sector.start X p K s e (y/h) z) (L X) 2 hd ha
  apply le_of_tendsto ((t w).sub (t W)).norm
  have B : HardBand (min k r) (max k r/h) K := by
    obtain ⟨u,v,y,z⟩ := Geometry.lengths hk R (s:=s) ⟨hs.le,by linarith⟩
    have v0 : k ≤ max k r/h := (le_div_iff₀ hh).mpr
      ((mul_le_of_le_one_right hk.le hu).trans (le_max_left _ _))
    have v1 := div_le_div_of_nonneg_right (le_max_right k r) hh.le
    intro i hi
    interval_cases i <;> simp [Band,K,Geometry.quad,Link.mom,u,v,y,z,v0,v1,
      (min_le_right k r).trans U]
  have M : K 0+K 1+(K 2+K 3)=0 := by rw [← add_assoc];exact Geometry.total _ _ _
  filter_upwards [eventually_le_atBot w.b,eventually_le_atBot W.b] with z hw hW
  have Z : Slab (Sector.clip w z) (Sector.clip W z) x :=
    ⟨by simp [Sector.clip,min_eq_left hw,min_eq_left hW],bw,bW,hx⟩
  exact g Z hh hu ha hd h1 hl hl' he hs B M (Geometry.pair k (r/h) hs).1

end MWZ.Rim
