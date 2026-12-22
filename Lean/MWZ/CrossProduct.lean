module
public import MWZ.CrossOne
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

include hm hn ha ht in
theorem second (q i : Bool) :
    Tendsto (fun x : ℝ × ℝ => OpenEnd.latter p (!q) (!i) x.2 x.1 (K 2) (K 3))
      Wedge.joint (𝓝 (sumAt (index p.m (!i)) (out p (K 3) (!q)))) := by
  have j : near (fun x => OpenEnd.latter p (!q) (!i) x.2 x.1 (K 2) (K 3) -
      ∑ z, Tilt.valued p q i (K 2) (K 3) x.1 z) := by
    simp only [OpenEnd.latter,← Finset.sum_sub_distrib]
    apply total
    intro z
    rcases z with u|⟨_|_,y⟩ <;> simp only [Tilt.sumEnd,Tilt.valued,Bool.not_not]
    · exact direct_end p hn ha (!q) _ u
    · exact mix_end p hn ha (!q) y _
    exact mix_end p hm ha.symm (!q) y _
  unfold near at j
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using
    j.add ((Past.all_right p hm hn ha ht q i).comp Wedge.ht)

include hm hn ha ht hz hp hv hc in
theorem each (q i : Bool) :
    near (fun x =>
      Join.packet p i (shifted p hl eq q (x.1*x.2)) *
        latter p (!q) (!i) (x.1*x.2) (Moment.path m c x.1/x.1) (Mean.up x.1 (K 2)) (Mean.up x.1 (K 3)) /
          (x.1:ℂ)^(9/2:ℂ) - Spectrum.wave p q i x.1 * Join.answer p q i K) := by
  have l := (packet_future p hl eq q hz hp i).comp Wedge.both
  have r := (second p K hm hn ha ht q i).comp (((Moment.shrinks hv hc).comp Wedge.ht).prodMk Wedge.bt)
  have g : near (fun x => Join.packet p i (shifted p hl eq q (x.1*x.2)) *
      latter p (!q) (!i) x.2 (Moment.path m c x.1) (K 2) (K 3) - Join.answer p q i K) := by
    simpa only [near,Function.comp_apply,Join.answer,sub_self] using
      (l.mul r).sub_const (Join.answer p q i K)
  apply (scale g (g:=Spectrum.wave p q i) 1 (fun _ hh => (Spectrum.unit p q i hh).le)).congr
  filter_upwards [Wedge.start] with x hx
  have j := shifted_right (Wedge.W (-1) x.2) p q hm hn (δ:=Moment.path m c x.1) i hx.1
  have z : Join.right (Wedge.W (-1) x.2) p q i (Moment.path m c x.1) (K 2) (K 3) =
      latter p (!q) (!i) x.2 (Moment.path m c x.1) (K 2) (K 3) := by
    apply Finset.sum_congr rfl
    intro z _
    rcases z with u|⟨_|_,y⟩ <;>
      simp only [Tilt.osc,Tilt.sumEnd,Tilt.second,OpenEnd.right,OpenEnd.final,
        Bool.not_not,Shore.value hx.2,mul_one]
  rw [Shore.value hx.2,z] at j
  have t : (x.1:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.1.ne'))
  rw [j,Join.normPhase,mul_assoc ((x.1:ℂ)^(9/2:ℂ)),mul_left_comm,mul_div_cancel_left₀ _ t]
  ring

end MWZ.Cross
