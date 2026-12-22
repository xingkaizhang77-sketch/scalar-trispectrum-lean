module
public import MWZ.CrossExpansion
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.Pure MWZ.LogPlane MWZ.Spectrum MWZ.Probe MWZ.Moving MWZ.FiniteCollapsed
open MWZ.Late
variable {θ : ℝ} (ht : Allowed θ θ) (p : Model) (hp : 0<p.l)
  {k r s h : ℝ} (hk : 0<k) (hr : 0<r) (hs : 0<s) (hh : 0<h) (kr : k<r/h)
  (ha : p.α≠0)

include ht hp hk hr hs in
theorem actual :
    let K := Geometry.quad k r 0
    ∀ᶠ x in Wedge.joint, ∀ δ : ℝ, 0<δ →
      Rim.direct θ p k r s δ x.2 x.1 =
      OpenEnd.result p (Span.change K x.1) (Tie.quad hk hr).1 (Tie.quad hk hr).2.1 (x.1*x.2) (δ/x.1) := by
  intro K
  have := Tie.well
  filter_upwards [Wedge.start,Wedge.ht.eventually (Ioo_mem_nhdsGT (div_pos hr hk)),
    Wedge.both.eventually (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with x hx hx' d δ hd
  have g : k<r/x.1 := (lt_div_iff₀ hx.1).mpr ((mul_comm k x.1).trans_lt ((lt_div_iff₀ hk).mp hx'.2))
  have z : (frame (-1) (x.1*(-x.2))).b = x.1*x.2 := by
    rw [mul_neg,Shore.frame_eq (mul_neg_of_pos_of_neg hx.1 hx.2),Shore.value (mul_neg_of_pos_of_neg hx.1 hx.2)]
  have a : Rim.direct θ p k r s δ x.2 x.1 = Shore.side p k r s δ x.2 x.1 :=
    Pure.recovers _ (z.symm ▸ d.1.le) ht p hp hk g hs (div_pos hd hx.1) false
  have j := Tie.joint (frame (-1) (x.1*(-x.2))) (z.symm ▸ d.1.le) p hp hk g hs (div_pos hd hx.1)
  rw [nhds_prod_eq,z] at j
  rw [a,Shore.side,Tie.input,Tie.pairRead,j.fst.limUnder_eq]
  obtain ⟨_,_,m⟩ := Common.physical hk hr hx.1 g.le
  rw [Common.sorted_quad hk (div_pos hr hx.1) g.le] at m
  unfold OpenEnd.value
  congr 1

include ht hp hk hr hs in
theorem along :
    let K := Geometry.quad k r 0
    ∀ᶠ m : ℕ in atTop, Rim.along p m (Rim.direct θ p k r s) (Shore.cubic p k r)
      (Strip.allSigns p K) (amplitudes p K) := by
  intro K
  obtain ⟨l,j,z,u,n,a,b,_⟩ := Tie.quad hk hr
  filter_upwards [expansion p K l j u n a b z hp] with m g c hc
  apply Tendsto.congr' _ (g c hc)
  filter_upwards [actual ht p hp hk hr hs,Wedge.start] with x hx h
  rw [Shore.cut,hx _ (Moment.positive_path m hc h.1)]
  rfl

include ht hp hk hr hs in
theorem tones (w : ℝ) :
    let M := Shore.inspect p w (Rim.direct θ p k r s 0)
    let y := Wedge.group p (amplitudes p (Geometry.quad k r 0)) w
    Inner.finishes M ∧ Tendsto M Wedge.joint (𝓝 y) ∧
      Tendsto (fun h => limUnder future (fun b => M (h,b))) pos0 (𝓝 y) := by
  obtain ⟨m,hm,t⟩ := ((eventually_gt_atTop 0).and (along ht p hp hk hr hs)).exists
  exact Rim.reverse ht p hk hr hp hs hm t w

end MWZ.Cross
