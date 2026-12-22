module
public import MWZ.RimFix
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

open MWZ.Late MWZ.Wedge
def direct (θ : ℝ) (p : Model) (k r s δ b h : ℝ) :=
  signal θ p k r s false h (-b) δ

include ht hp hk hr hs in
lemma on_positive {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ X in Wedge.joint,
      direct θ p k r s δ X.2 X.1 = Shore.side p k r s δ X.2 X.1 := by
  filter_upwards [Wedge.start,Wedge.ht.eventually (Ioo_mem_nhdsGT (div_pos hr hk)),
    Wedge.ht.eventually (Ioo_mem_nhdsGT one_pos),
    Wedge.bt.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with X hx hv j m
  have g : k<r/X.1 := (lt_div_iff₀ hv.1).mpr ((mul_comm k X.1).trans_lt ((lt_div_iff₀ hk).mp hv.2))
  have y := surface_ok hv.1 j.2.le (neg_pos.mpr hx.2) (by linarith [m.1])
  exact recovers _ y ht p hp hk g hs (div_pos hd hv.1) false

lemma subtract (w : ℝ) (F G : ℝ → ℝ → ℂ) (X : ℝ × ℝ) :
    Shore.inspect p w (fun b h => F b h - G b h) X =
      Shore.inspect p w F X - Shore.inspect p w G X := by
  simp only [Shore.inspect,Strip.adjust,Wedge.linear p w (F _) (G _)]
  ring

include ht hk hr hp hs in
/-- Existence of each complex filtered local reading as the common final
time tends to zero, before extracting the frequency in the hard ratio.
The integrals defining the left hand side never use a real switch. -/
theorem fixed_tones (w : ℝ) :
    Inner.finishes (Shore.inspect p w (direct θ p k r s 0)) := by
  let F := direct θ p k r s 0
  let G := Shore.side p k r s (1/2)
  let H := Shore.side p k r s 1
  let P := fun b h => (F b h - G b h) - (G b h - H b h)
  have J : Inner.finishes (fun X => P X.2 X.1) := by
    apply (finish_second ht p hk hr hp hs false le_rfl
      (by norm_num : (0:ℝ)≤1/2) (by norm_num)).congr
    filter_upwards [on_positive ht p hk hr hp hs (by norm_num : (0:ℝ)<1/2),
      on_positive ht p hk hr hp hs one_pos] with X j l
    unfold P F G H
    rw [← j,← l]
    simp only [Moment.diff,zero_add,show (1:ℝ)/2+1/2=1 by norm_num]
    rfl
  have V := (Inner.measurement p w J).adjust w
  have A : Inner.finishes (Shore.inspect p w G) :=
    (Shore.tones p hp hk hr hs (by norm_num) (by norm_num) w).1
  have B : Inner.finishes (Shore.inspect p w H) :=
    (Shore.tones p hp hk hr hs one_pos le_rfl w).1
  apply ((V.add (A.sub B)).add A).congr
  apply Eventually.of_forall
  intro X
  change Shore.inspect p w P X + (Shore.inspect p w G X - Shore.inspect p w H X) +
    Shore.inspect p w G X = Shore.inspect p w F X
  unfold P
  rw [subtract p w (fun b h => F b h - G b h) (fun b h => G b h - H b h),
    subtract p w F G,subtract p w G H]
  abel

end MWZ.Rim
