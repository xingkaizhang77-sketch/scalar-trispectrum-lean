module
public import MWZ.ShoreFilter
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Use the signed combinations of the same six full-mode samples throughout the joint limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable (p : Model) (hp : 0<p.l) {k r s h δ : ℝ} (hk : 0<k) (hr : 0<r)
  (hs : 0<s) (hh : 0<h) (kr : k<r/h) (hd : 0<δ) (hd' : δ≤1)

def side (k r s δ b : ℝ) := Tie.input p k r s δ (-b) false

include hp hk hr hs hd in
theorem samples :
    let K := Geometry.quad k r 0
    ∀ᶠ x in Wedge.joint, side p k r s δ x.2 x.1 =
      OpenEnd.result p (Span.change K x.1) (quad hk hr).1 (quad hk hr).2.1 (x.1*x.2) (δ/x.1) := by
  intro K
  have := Tie.well
  filter_upwards [Wedge.start,Wedge.ht.eventually (Ioo_mem_nhdsGT (div_pos hr hk)),
    Wedge.both.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with x hx hx' d
  have g : k<r/x.1 := (lt_div_iff₀ hx.1).mpr ((mul_comm k x.1).trans_lt ((lt_div_iff₀ hk).mp hx'.2))
  have z : (frame (-1) (x.1*(-x.2))).b = x.1*x.2 := by
    rw [mul_neg,frame_eq (mul_neg_of_pos_of_neg hx.1 hx.2),value (mul_neg_of_pos_of_neg hx.1 hx.2)]
  have j := Tie.joint (frame (-1) (x.1*(-x.2))) (z.symm ▸ d.1.le) p hp hk g hs (div_pos hd hx.1)
  rw [nhds_prod_eq,z] at j
  rw [side,Tie.input,Tie.pairRead,j.fst.limUnder_eq]
  obtain ⟨_,_,m⟩ := Common.physical hk hr hx.1 g.le
  rw [Common.sorted_quad hk (div_pos hr hx.1) g.le] at m
  unfold OpenEnd.value
  congr 1

def cubic (k r δ b : ℝ) := Tilt.leading p (Geometry.quad k r 0) (Wedge.W (-1) b) δ

include hp hk hr hs hd hd' in
theorem fit :
    let K := Geometry.quad k r 0
    Good (fun x => cut (side p k r s δ) (cubic p k r δ) (Strip.allSigns p K δ) x /
        (x.1:ℂ)^(9/2:ℂ) - Wedge.synthesis p (atEnd p K δ) x.1) := by
  intro K
  obtain ⟨l,j,z,m,n,_⟩ := quad hk hr
  apply (expansion p K l j m n hd hd' z hp).congr
  filter_upwards [samples p hp hk hr hs hd] with x hx
  rw [cut,hx]
  rfl

include hp hk hr hs hd hd' in
theorem tones (w : ℝ) :
    let M := inspect p w (side p k r s δ)
    let y := Wedge.group p (atEnd p (Geometry.quad k r 0) δ) w
    Inner.finishes M ∧ Tendsto M Wedge.joint (𝓝 y) ∧
    Tendsto (fun h => limUnder future (fun b => M (h,b))) pos0 (𝓝 y) := by
  have g := fit p hp hk hr hs hd hd'
  have j := readout p w _ _ _ _ g
  exact ⟨j.1,j.2,successive p w _ _ _ _ g⟩

open MWZ.Join
def lateRead (k r s δ h : ℝ) :=
  ∑ w ∈ Finset.univ.image (freqAt p), tone w h * limUnder pos0 (fun u =>
    limUnder future (fun b => inspect p w (side p k r s δ) (u,b)))

include hp hk hr hs hd hd' in
theorem rebuild (x : ℝ) :
    lateRead p k r s δ x = Wedge.synthesis p (atEnd p (Geometry.quad k r 0) δ) x := by
  have j (w : ℝ) := (tones p hp hk hr hs hd hd' w).2.2.limUnder_eq
  simp only [lateRead,j,Wedge.group,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  have g (i : Labels) : freqAt p i ∈ Finset.univ.image (freqAt p) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [Finset.sum_ite_eq,g,ite_true,Fintype.sum_prod_type]
  rfl
end MWZ.Shore
