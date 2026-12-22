module
public import MWZ.BDOrderBCFourth
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External MWZ.ExchangeSurface MWZ.ExchangeBox
open MWZ.ExchangeCharged MWZ.GeneralB
open MWZ.Attach (cycle)
variable {p : Model} {q r t i : ℝ} {K : Mom} {X : ℝ → Mom}
  {s : ℝ → Vec} {D : Central.Data}
  {g : Action.Grad} {pot : Wave}

lemma regular_path (sh : Attach.Shape K r t i) (m : PhysicalPath X K)
    (hr : r<t+i) (ht : t<r+i) : ∀ᶠ q in pos0, OpenLegs (X q) q := by
  have u := tendsto_pi_nhds.mp m.1
  have d (n) := vector_cont.continuousAt.tendsto.comp (u n)
  have b (o : Option Bool) : ∀ᶠ q in pos0,
      0<ExchangeCharged.diagonal (X q) q o ∧
      ExchangeCharged.diagonal (X q) q o < currentT (X q) o + mag (X q 1) ∧
      ExchangeCharged.diagonal (X q) q o < currentR (X q) o + currentT (X q) o := by
    have dr : Tendsto (fun q => currentR (X q) o) pos0 (𝓝 (currentR K o)) := d _
    have dt : Tendsto (fun q => currentT (X q) o) pos0 (𝓝 (currentT K o)) := d _
    have dh : Tendsto (fun q => ExchangeCharged.diagonal (X q) q o) pos0 (𝓝 (currentR K o)) := by
      simp only [ExchangeCharged.diagonal,cEdge,currentR]
      split
      · rw [sh.R,← sh.S]
        exact vector_cont.continuousAt.tendsto.comp ((u 0).add (u 1))
      have w := (u 0).add ray_limit
      rw [add_zero] at w
      exact vector_cont.continuousAt.tendsto.comp w
    have j : 0<currentR K o := by unfold currentR;split;exact hard2 sh;exact hard0 sh
    have k : 0<currentT K o := by unfold currentT;split;exact hard0 sh;exact hard2 sh
    have p : currentR K o < currentT K o + mag (K 1) := by
      rw [sh.U]
      unfold currentR currentT
      split
      · rw [sh.R,sh.T];exact hr
      rw [sh.T,sh.R];exact ht
    exact (dh.eventually (lt_mem_nhds j)).and
      ((dh.eventually_lt (dt.add (d 1)) p).and (dh.eventually_lt (dr.add dt) (by linarith)))
  filter_upwards [(d 0).eventually (lt_mem_nhds (hard0 sh)),
    (d 1).eventually (lt_mem_nhds (hard1 sh)),(d 2).eventually (lt_mem_nhds (hard2 sh)),
    eventually_all.mpr b] with q x y z j
  exact ⟨x,y,z,fun o => (j o).1,fun o => (j o).2.1,fun o => (j o).2.2⟩

theorem fourth_all (v : General.Inputs D p g pot) (ha : p.α≠0) (hl : 0<p.l)
    (m : GeneralB.Path D X s) : ∀ᶠ q in pos0, Fourth p p.BG (frame X s q) q := by
  obtain ⟨f,u,h,bg,_⟩ := v.built.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  have d : ∀ᶠ q in pos0, OpenLegs (frame X s q) q ∧
      OpenLegs (cycle (frame X s q)) q ∧ OpenLegs (cycle (cycle (frame X s q))) q := by
    apply m.transfer (F:=fun Y q => OpenLegs (Y q) q ∧ OpenLegs (cycle (Y q)) q ∧
      OpenLegs (cycle (cycle (Y q))) q)
    · intro A B q e;rw [e];exact id
    intro K Y k y
    obtain ⟨_,_,_,t⟩ := Clock.Paper.hard_ratios D.hx D.hy D.hz
    have a := D.ax
    have b := D.ay
    have c := D.az
    exact (regular_path k.1.R y (by linarith) (by linarith)).and
      ((regular_path k.1.T y.rotate (by linarith) (by linarith)).and
        (regular_path k.1.U y.rotate.rotate (by linarith) (by linarith)))
  filter_upwards [Orders.B.all v ha hl m,d,self_mem_nhdsWithin] with q j b hq
  rw [←bg] at j ⊢
  exact fourth h hp ha b.1 hq b.2.1 b.2.2 j

end MWZ.BDOrderBC
