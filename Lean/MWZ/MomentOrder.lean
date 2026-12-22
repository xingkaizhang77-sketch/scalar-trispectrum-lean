module
public import MWZ.MomentFactor
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
open MWZ.OpenEnd MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Past MWZ.Window.Split
variable (W : Cutoffs) (hb : -1 ≤ W.b) (p : Model) (hp : 0<p.l) {k r : ℝ}
  (hk : 0<k) (hr : 0<r)
variable {θ s : ℝ} (ht : Allowed θ θ) (hs : 0<s) {m : ℕ} (hm : 0<m)

def smallOrder (m : ℕ) : Prop :=
  ∀ c : ℝ, 0<c → Tendsto (fun h => Tie.error W p (Geometry.quad k r 0)
    (Tie.quad hk hr).1 (Tie.quad hk hr).2.1 (path m c h) h /
      (h:ℂ)^(9/2:ℂ)) pos0 (𝓝 0)

include ht hp hs hk hr in
lemma evaluation :
    let K := Geometry.quad k r 0
    ∀ᶠ h in pos0, ∀ d : ℝ, 0<d → entry W θ p k r s d h =
      OpenEnd.result p (Span.change K h) (Tie.quad hk hr).1 (Tie.quad hk hr).2.1 (h*W.b) (d/h) := by
  intro K
  have t : ∀ᶠ h in pos0, -1<h*W.b := (Mean.towards W.hb).eventually
    (show ∀ᶠ b in future, -1<b from mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (-1:ℝ)<0)))
  filter_upwards [t,Ioo_mem_nhdsGT (div_pos hr hk)] with h hb' hh d hd
  have g : k<r/h := (lt_div_iff₀ hh.1).mpr ((mul_comm k h).trans_lt ((lt_div_iff₀ hk).mp hh.2))
  obtain ⟨_,_,v⟩ := Common.physical hk hr hh.1 g.le
  rw [Common.sorted_quad hk (div_pos hr hh.1) g.le] at v
  have e := Tie.joint (Span.phys W hh.1) hb'.le p hp hk g hs (div_pos hd hh.1)
  have := Tie.well
  rw [nhds_prod_eq] at e
  rw [entry,reading,dite_eq_left hh.1,recovers _ hb'.le ht p hp hk g hs (div_pos hd hh.1),
    e.fst.limUnder_eq]
  unfold OpenEnd.value
  congr 1

include hb hp ht hs hm in
theorem onPath (ord : smallOrder W p hk hr m) {c : ℝ} (hc : 0<c) :
    let K := Geometry.quad k r 0
    Tendsto (fun h : ℝ => (entry W θ p k r s (path m c h) h -
      (h:ℂ)^3 * Tilt.leading p K W (path m c h)) / (h:ℂ)^(9/2:ℂ) -
      Wedge.synthesis p (waves W p hk hr) h) pos0 (𝓝 0) := by
  intro K
  have z := (factor W hb p hp hk hr (shrinks hm hc)).add (ord c hc)
  rw [zero_add] at z
  apply z.congr'
  filter_upwards [evaluation W p hp hk hr ht hs,self_mem_nhdsWithin] with h e hh
  have u := Tie.quad hk hr
  have d := positive_path m hc (mem_Ioi.mp hh)
  rw [e _ d,Tie.exact_all W p K u.1 u.2.1 u.2.2.2.1 u.2.2.2.2.1 d (mem_Ioi.mp hh),
    add_sub_cancel_right,add_div]
  abel

end MWZ.Moment

