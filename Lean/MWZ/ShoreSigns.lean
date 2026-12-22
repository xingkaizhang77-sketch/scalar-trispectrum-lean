module
public import MWZ.ShorePart
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Separate the cancelling diagonal from the weighted sign difference before taking the endpoint limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable (p : Model) (q : Bool) {s t : Vec} (ss : 0<mag s) (st : 0<mag t)
    {δ : ℝ} (hd : 0<δ) (hd' : δ≤1)

open MWZ.Window.Late
include ss st hd hd' in
lemma diagonal :
    Integrable (Tilt.signed (δ/2) 0 (Even.bare p q s t) 0) (Window.base Tilt.allTime 1) := by
  obtain ⟨P⟩ := available p
  let d := min (mag s) (mag t)
  let D := max (mag s) (mag t)
  have h : 0<d := lt_min ss st
  have j : 0<D := ss.trans_le (le_max_left _ _)
  have b₁ : Band d D s := ⟨min_le_left _ _,le_max_left _ _⟩
  have b₂ : Band d D t := ⟨min_le_right _ _,le_max_right _ _⟩
  exact Tilt.abs_moment (half_pos hd) (by linarith) (fun W => direct_reg W p s t (!q) none)
    (Tilt.arm_degrees P d D).1 (fun _ => Tilt.single P h j b₁ b₂ (!q) 0 none)

lemma masks_add (G : Weight 1) (w : ℝ) (V : ℝ → Wave) (x : ℝ × ℝ) :
    row δ (Even.mask G 0 true) 0 w V x + row δ (Even.mask G 0 false) 0 w V x =
    row δ G 0 w V x := by
  simp [row,splitSigns,OpenEnd.final,Tilt.tilt,Even.mask]

lemma signed (G : Weight 1) (w : ℝ) (z : Times 1) :
    Tilt.signed δ w (Even.mask G 0 true) 0 z =
     Tilt.tilt δ (Even.mask G 0 true) ![true] z * Bulk.power (Δ w) (z 0) := by
  simp [Tilt.signed,Tilt.signedEnd,splitSigns,Tilt.tilt,Even.mask,mul_assoc]
  exact Or.inl (Or.inl (congrArg (fun a => G a z) (by funext i;fin_cases i;rfl)))

def arc (s t : Vec) (δ : ℝ) (L : ℝ → Wave) (x : ℝ × ℝ) (z : Times 1) :=
  Tilt.tilt δ (Even.mask (Even.bare p q s t) 0 true) ![true] z *
    (Mean.cycle p q x.1 * (L (x.1*x.2) (x.1*z 0) / Strip.diameter x.1))

variable (V : Bool → Bool → ℝ → Wave)
def fibre (i a : Bool) (b c : ℝ) :=
  Rate.coeff p a i * Bulk.power (Δ (index p.m (!i))) c * V i a b c

lemma power_phase (i : Bool) {h : ℝ} (hh : 0<h) :
    Mean.cycle p q h * (h:ℂ)^Δ (index p.m (!i)) = Strip.diameter h * wave p q i h := by
  rw [Mean.cycle,Spectrum.wave,Strip.diameter,← cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'),
    ← cpow_add _ _ (ofReal_ne_zero.mpr hh.ne')]
  congr 1
  simp only [Δ,ix]
  push_cast
  ring

include ss st hd hd' in
lemma part_i (hv : ∀ i a, Ready (V i a)) (i : Bool) :
    Part (fun x => wave p q i x.1 * ∑ a, Rate.coeff p a i *
     row δ (Even.mask (Even.bare p q s t) 0 a) 0 (index p.m (!i)) (V i a) x)
     (arc p q s t δ (fun b c => fibre p V i true b c - fibre p V i false b c)) := by
  let G := Even.bare p q s t
  let w := index p.m (!i)
  have u := direct_growth p st ss (!q) none
  have j := fun W => direct_reg W p s t (!q) none
  have m (a : Bool) : Part (row δ (Even.mask G 0 true) 0 w (V i a))
        (face δ (Even.mask G 0 true) w (V i a)) := by
    have f := split_row hd (fun W => Even.mask_reg W true 0 (j W)) (growth_mask 0 u true) w (hv i a)
    exact ⟨f.1,f.2⟩
  have d := close hd j u 0 w (hv i false) (diagonal p q ss st hd hd')
  apply ((((m true).mul (Rate.coeff p true i)).sub ((m false).mul (Rate.coeff p false i))).shift
    (d.mul (Rate.coeff p false i)) |>.scale (wave p q i) 1
      (fun _ hh => (Spectrum.unit p q i hh).le)).replace
  · filter_upwards with x
    rw [Fintype.sum_bool]
    change _ * (_ + _ * row δ G 0 w (V i false) x) = _
    rw [← masks_add G w (V i false) x]
    unfold G w
    ring
  filter_upwards [Wedge.start] with x hx
  filter_upwards [support hx.2] with z hz
  have dn : Strip.diameter x.1 ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  simp only [face,arc,fibre,signed,Mean.expand _ hx.1 (hz.2.trans_lt hx.2),G,w]
  field_simp
  linear_combination -Tilt.tilt δ (Even.mask (Even.bare p q s t) 0 true) ![true] z *
    Bulk.power (Δ (index p.m (!i))) (z 0) *
    (Rate.coeff p true i * V i true (x.1*x.2) (x.1*z 0) -
     Rate.coeff p false i * V i false (x.1*x.2) (x.1*z 0)) * power_phase p q i hx.1
end MWZ.Shore
