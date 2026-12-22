module
public import MWZ.CrossSplit
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open MWZ.Moment (path)
open MWZ.Shore (Ready grouped cell masks growth_mask arc fibre power_phase masks_add signed across)
variable (p : Model) (q : Bool) {s t : Vec} (ss : 0<mag s) (st : 0<mag t)
include ss st in
lemma diagonal : controlled (Even.bare p q s t) 0 8 := by
  obtain ⟨P⟩ := available p
  let d := min (mag s) (mag t)
  let D := max (mag s) (mag t)
  have h : 0<d := lt_min ss st
  have j : 0<D := ss.trans_le (le_max_left _ _)
  have b₁ : Band d D s := ⟨min_le_left _ _,le_max_left _ _⟩
  have b₂ : Band d D t := ⟨min_le_right _ _,le_max_right _ _⟩
  exact ⟨_,(Tilt.arm_degrees P d D).1,fun _ => Tilt.single P h j b₁ b₂ (!q) 0 none⟩

variable (V : Bool → Bool → ℝ → Wave)
include ss st in
lemma part_i (hv : ∀ i a, Ready (V i a)) (g : ∀ i a, Moment.decay (V i a)) (i : Bool) :
    ∀ᶠ m : ℕ in atTop, ∀ c : ℝ, 0<c →
    Part (fun x => wave p q i x.1 * ∑ a, Rate.coeff p a i *
     Shore.row (Moment.path m c x.1) (Even.mask (Even.bare p q s t) 0 a) 0 (index p.m (!i)) (V i a) x)
     (fun x => arc p q s t (Moment.path m c x.1) (fun b c => fibre p V i true b c - fibre p V i false b c) x) := by
  let G := Even.bare p q s t
  let w := index p.m (!i)
  have u := direct_growth p st ss (!q) none
  have j := fun W => direct_reg W p s t (!q) none
  have f (a : Bool) := split_row (G:=Even.bare p q s t) j u w (hv i a) (g i a)
  filter_upwards [eventually_all.mpr f,eventually_gt_atTop (8*(8+1))] with n y hn c hc
  have m (a : Bool) := y a c hc
  have d : near (fun x => Shore.row (Moment.path n c x.1) G 0 w (V i false) x) :=
    small 0 w hn hc j u (hv i false) (g i false) (diagonal p q ss st)
  apply ((((m true).mul (Rate.coeff p true i)).sub ((m false).mul (Rate.coeff p false i))).shift
    (d.mul (Rate.coeff p false i)) |>.scale (wave p q i) 1
      (fun _ hh => (Spectrum.unit p q i hh).le)).replace
  · filter_upwards with x
    rw [Fintype.sum_bool]
    rw [← masks_add G w (V i false) x]
    unfold G w
    ring
  filter_upwards [Wedge.start] with x hx
  filter_upwards [Shore.support hx.2] with z hz
  have dn : Strip.diameter x.1 ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  simp only [Shore.face,arc,fibre,Shore.signed,Mean.expand _ hx.1 (hz.2.trans_lt hx.2),w]
  field_simp
  linear_combination -Tilt.tilt (Moment.path n c x.1) (Even.mask (Even.bare p q s t) 0 true) ![true] z *
    Bulk.power (Δ (index p.m (!i))) (z 0) *
    (Rate.coeff p true i * V i true (x.1*x.2) (x.1*z 0) -
     Rate.coeff p false i * V i false (x.1*x.2) (x.1*z 0)) * power_phase p q i hx.1

end MWZ.Cross
