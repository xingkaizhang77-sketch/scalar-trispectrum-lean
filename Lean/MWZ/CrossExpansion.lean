module
public import MWZ.CrossOrder
public import MWZ.CrossProduct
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
variable (p : Model) (K : Mom) (hl : 0<mag (K 1)) (eq : mag (K 0)=mag (K 1))
    (hm : 0<mag (K 2)) (hn : 0<mag (K 3)) (ha : mag (K 2)=mag (K 3)) (ht : K 2+K 3=0)
    (hz : K 0+K 1=0) (hp : 0<p.l) {m : ℕ} (hv : 0<m) {c : ℝ} (hc : 0<c)

def amplitudes : Wedge.Amps := fun q i => Join.answer p q i K

include hm hn ha ht hz hp in
theorem expansion :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, 0<c →
    near (fun x =>
      (OpenEnd.result p (Span.change K x.1) hl eq (x.1*x.2) (Moment.path n c x.1/x.1) -
        (x.1:ℂ)^3 * Tilt.leading p K (Wedge.W (-1) x.2) (Moment.path n c x.1) -
        Strip.moment (Strip.allSigns p K (Moment.path n c x.1) x.2) x.1) /
        (x.1:ℂ)^(9/2:ℂ) - Wedge.synthesis p (amplitudes p K) x.1) := by
  filter_upwards [eventually_all.mpr (fun q => ordered p q hm hn hl eq),eventually_gt_atTop 0]
    with n u hn' c hc
  have m := (total (fun q => total (each p K hl eq hm hn ha ht hz hp hn' hc q))).add
    (total (fun q => u q c hc))
  apply m.congr
  filter_upwards [Wedge.start] with x hx
  have g := exact_all (Wedge.W (-1) x.2) p K hl eq hm hn (Moment.positive_path n hc hx.1) hx.1
  rw [Shore.value hx.2] at g
  have i : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  rw [g,add_sub_cancel_right,sub_div,Strip.moment,← Strip.diameter_eq hx.1,mul_assoc,
    mul_div_cancel_left₀ _ i]
  simp only [pieces,Tie.error,Wedge.synthesis,amplitudes,add_div,Finset.sum_div,Finset.sum_sub_distrib,
    Strip.allSigns,Finset.mul_sum,Shore.value hx.2,Shore.tail]
  abel

end MWZ.Cross
