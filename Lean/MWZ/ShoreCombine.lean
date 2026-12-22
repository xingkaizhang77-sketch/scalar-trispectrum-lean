module
public import MWZ.ShoreResidual
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Combine both orientations at arbitrary fixed or jointly shrinking final time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable (p : Model) (K : Mom) (hl : 0<mag (K 1)) (eq : mag (K 0)=mag (K 1))
    (hm : 0<mag (K 2)) (hn : 0<mag (K 3)) {δ : ℝ} (hd : 0<δ) (hd' : δ≤1)
    (hz : K 0+K 1=0) (hp : 0<p.l)

lemma flip : Tendsto (fun t : ℝ => -t) future pos0 := by
  simpa using (tendsto_neg_nhdsLT (a:=(0:ℝ)))

lemma frame_eq {b : ℝ} (hb : b<0) : frame (-1) (-b) = Wedge.W (-1) b := by
  rw [Wedge.window_eq (by norm_num) hb,frame,dite_eq_left
    (show (-1:ℝ)<0 ∧ 0< -b from ⟨by norm_num,neg_pos.mpr hb⟩)]
  simp [restrictTo]

lemma value {b : ℝ} (hb : b<0) : (Wedge.W (-1) b).b = b := by
  rw [Wedge.window_eq (by norm_num) hb];rfl

include hm hn hd hd' in
lemma future_right (q i : Bool) :
    Tendsto (fun b => Join.right (Wedge.W (-1) b) p q i δ (K 2) (K 3)) future
      (𝓝 (∑ z, Tilt.valued p q i (K 2) (K 3) δ z)) := by
  apply ((tendsto_finsetSum Finset.univ fun z _ =>
      Tilt.value_at p hm hn q i hd hd' (by norm_num : (-1:ℝ)<0) z).comp flip).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  simp only [Function.comp_apply,frame_eq (mem_Iio.mp hb),Join.right]

include hl eq hm hn hd hd' hz hp in
theorem each (q i : Bool) :
    Good (fun x : ℝ × ℝ =>
      Join.packet p i (shifted p hl eq q (x.1*x.2)) *
        latter p (!q) (!i) (x.1*x.2) (δ/x.1) (Mean.up x.1 (K 2)) (Mean.up x.1 (K 3)) /
          (x.1:ℂ)^(9/2:ℂ) - Spectrum.wave p q i x.1 * atEnd p K δ q i) := by
  let R := fun b => Join.right (Wedge.W (-1) b) p q i δ (K 2) (K 3)
  have m := packet_future p hl eq q hz hp i
  have n := future_right p K hm hn hd hd' q i
  have g : Good (fun x : ℝ × ℝ =>
      Join.packet p i (shifted p hl eq q (x.1*x.2)) * R x.2 - atEnd p K δ q i) := by
    constructor
    · simpa only [R,Function.comp_apply,atEnd,sub_self] using ((m.comp Wedge.both).mul (n.comp Wedge.bt)).sub_const
        (atEnd p K δ q i)
    unfold Inner.finishes
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ⟨_,((m.comp (Wedge.one (mem_Ioi.mp hh))).mul n).sub_const _⟩
  apply (g.scale (Spectrum.wave p q i) 1 (fun _ hh => (Spectrum.unit p q i hh).le)).congr
  filter_upwards [Wedge.start] with x hx
  have j := shifted_right (Wedge.W (-1) x.2) p q hm hn (δ:=δ) i hx.1
  rw [value hx.2] at j
  have t : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  rw [j,Join.normPhase,mul_assoc ((x.1:ℂ)^(9/2:ℂ)),mul_left_comm,mul_div_cancel_left₀ _ t]
  unfold R
  ring

include hm hn hd hd' hz hp in
theorem expansion :
    Good (fun x : ℝ × ℝ =>
      (OpenEnd.result p (Span.change K x.1) hl eq (x.1*x.2) (δ/x.1) -
        (x.1:ℂ)^3 * Tilt.leading p K (Wedge.W (-1) x.2) δ -
        Strip.moment (Strip.allSigns p K δ x.2) x.1) /
        (x.1:ℂ)^(9/2:ℂ) - Wedge.synthesis p (atEnd p K δ) x.1) := by
  have m := (sum (fun q => sum (each p K hl eq hm hn hd hd' hz hp q))).add
    (sum (fun q => ordered p q hm hn hd hd' hl eq))
  apply m.congr
  filter_upwards [Wedge.start] with x hx
  have g := exact_all (Wedge.W (-1) x.2) p K hl eq hm hn hd hx.1
  rw [value hx.2] at g
  have i : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  rw [g,add_sub_cancel_right,sub_div,Strip.moment,← Strip.diameter_eq hx.1,mul_assoc,
    mul_div_cancel_left₀ _ i]
  simp only [pieces,Tie.error,Wedge.synthesis,add_div,Finset.sum_div,Finset.sum_sub_distrib,
    Strip.allSigns,Finset.mul_sum,value hx.2,tail]
  abel
end MWZ.Shore
