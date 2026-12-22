module
public import MWZ.GeneralBSignal

/-! Existence of every Appendix B hard integral on the rotated,
conserving path. Read the inner Wick limit and the outer vacuum
boundary value before adding placements or cyclic images. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralB
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
open MWZ.ExchangeBox MWZ.ExchangeCharged MWZ.ExchangeSurface
open MWZ.Attach (cycle)
open MWZ.ExchangeSingle (total)

variable {D : Central.Data} {X : ℝ → Mom} {s : ℝ → Vec}
  {p : Model} {K : Mom} {r t i : ℝ} {g : Action.Grad} {pot f u : Wave}
  {P : Bool → Wave}

/-- The zero-damping limit exists, before reading any frequency. -/
def VacuumValue (U : ℝ → ℂ) := Tendsto U pos0 (𝓝 (limUnder pos0 U))

/-- At a fixed q, use the actual K for the inner and outer integrals.
The constant path only encodes the value at that point. -/
structure CurrentAt (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) : Prop where
  inner : Resolves p B (fun _ => K) o a q
  outer : ∀ e : ℝ, 0<e → ExchangeDirect.Measured p a p.m (physical p (fun _ => K) o a q e)
  value : VacuumValue (unexpanded p a (physical p (fun _ => K) o a) q)

structure NeutralAt (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (a : Bool) : Prop where
  inner : ∀ j x, x<0 → Tendsto (innerE p B K a j q x) SoftRetarded.endFilter
    (𝓝 (limUnder SoftRetarded.endFilter (innerE p B K a j q x)))
  outer : ∀ e : ℝ, 0<e → Tendsto
    (fun w : ℝ × ℝ => ∫ x in w.1..w.2, wickE p B K a q e x)
    Tilt.ends (𝓝 (readE p B (fun _ => K) a q e))
  value : VacuumValue (readE p B (fun _ => K) a q)

structure HardAt (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop where
  Cinner : ∀ b a x y, x<0 → y<0 →
    Tendsto (innerC p B K q b a x y) SoftRetarded.endFilter (𝓝 (cWick p K q b a x y))
  charged : ∀ o a, CurrentAt p B K q o a
  neutral : ∀ a, NeutralAt p B K q a

/-- The logarithmic subtraction for (d) is defined on the branch sum. -/
structure DirectAt (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop where
  finite : ∀ e : ℝ, 0<e →
    Tendsto (ExchangeDirect.partialD p B (fun _ => K) e q) Tilt.ends
      (𝓝 (ExchangeDirect.released p B (fun _ => K) e q))
  value : VacuumValue (fun e => ExchangeDirect.released p B (fun _ => K) e q)

structure EndsAt (p : Model) (K : Mom) (q : ℝ) : Prop where
  first : HardAt p p.BG K q
  second : HardAt p p.BG (cycle K) q
  third : HardAt p p.BG (cycle (cycle K)) q
  direct : DirectAt p p.BG (cycle (cycle K)) q

variable (h : EOM p g pot f u) (hp : External.Physical p P) (ha : p.α≠0)
    (sh : Attach.Shape K r t i) (x : PhysicalPath X K)
include h hp ha sh x

private theorem neutral_at (a : Bool) :
    ∀ᶠ q in pos0, NeutralAt p (f 0) (X q) q a := by
  obtain ⟨_,l,j,_⟩ := physical_readE h hp ha sh x a (v:=p.m) rfl
  filter_upwards [l,j.1] with q a b
  exact ⟨a.1,a.2,b⟩

private theorem current_at (o : Option Bool) (hs : currentR K o < currentT K o + mag (K 1))
    (a : Bool) : ∀ᶠ q in pos0, CurrentAt p (f 0) (X q) q o a := by
  have u := tendsto_pi_nhds.mp x.1
  have d (n) := vector_cont.continuousAt.tendsto.comp (u n)
  have dr : Tendsto (fun q => currentR (X q) o) pos0 (𝓝 (currentR K o)) := d _
  have dt : Tendsto (fun q => currentT (X q) o) pos0 (𝓝 (currentT K o)) := d _
  have dh : Tendsto (fun q => diagonal (X q) q o) pos0 (𝓝 (currentR K o)) := by
    simp only [ExchangeCharged.diagonal,cEdge,currentR]
    split
    · rw [sh.R,← sh.S]
      exact vector_cont.continuousAt.tendsto.comp ((u 0).add (u 1))
    have w := (u 0).add ray_limit
    rw [add_zero] at w
    exact vector_cont.continuousAt.tendsto.comp w
  have hr : 0<currentR K o := by unfold currentR;split;exact hard2 sh;exact hard0 sh
  have ht : 0<currentT K o := by unfold currentT;split;exact hard0 sh;exact hard2 sh
  have z := ExchangeCharged.path hp ha o.isSome a dr dh dt (u 1) hr ht (hard1 sh) hs
  obtain ⟨_,_,j⟩ := z.2.terminal p.m rfl
  have row := placement h hp ha sh x o hs (v:=p.m) rfl
  filter_upwards [row.reached a,row.measured a,j.1] with q b c d
  exact ⟨b,c,d⟩

private theorem hard_at (hr : r<t+i) (ht : t<r+i) :
    ∀ᶠ q in pos0, HardAt p (f 0) (X q) q := by
  have a (o : Option Bool) : currentR K o < currentT K o + mag (K 1) := by
    rw [sh.U]
    unfold currentR currentT
    split
    · rw [sh.R,sh.T]
      exact hr
    rw [sh.T,sh.R]
    exact ht
  have b := eventually_all.mpr fun o => eventually_all.mpr (current_at h hp ha sh x o (a o))
  have g := eventually_all.mpr (neutral_at h hp ha sh x)
  filter_upwards [cEquals h hp ha sh x,b,g] with q u j k
  exact ⟨u,j,k⟩


omit h hp ha sh x in
private theorem direct_at {B : ℂ}
    (j : ExchangeSingle.Combined D p B K X) :
    ∀ᶠ q in pos0, DirectAt p B (cycle (cycle (X q))) q := by
  obtain ⟨r,t,u,_⟩ := Clock.Paper.hard_ratios D.hx D.hy D.hz
  let N := SK.Triangle.norm (D.x/total D) (D.y/total D) (D.z/total D)
  have a : N ≠ 0 := by
    unfold N SK.Triangle.norm ExchangeSingle.total
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero
      (mul_ne_zero (ofReal_ne_zero.mpr t.ne') (ofReal_ne_zero.mpr u.ne'))
      (ofReal_ne_zero.mpr r.ne')))
  have e := (j.placed p.m (neg_sq _)).direct
  filter_upwards [e.1,e.2.1.1] with q b c
  refine ⟨b,?_⟩
  let F := fun e => ExchangeDirect.released p B (fun _ => cycle (cycle (X q))) e q
  change Tendsto (fun e => N * F e) pos0 (𝓝 (limUnder pos0 (fun e => N * F e))) at c
  have d : Tendsto F pos0 (𝓝 (N⁻¹ * limUnder pos0 (fun e => N * F e))) :=
    (c.const_mul N⁻¹).congr fun e => inv_mul_cancel_left₀ a (F e)
  change Tendsto F pos0 (𝓝 (limUnder pos0 F))
  rw [d.limUnder_eq]
  exact d

omit h hp ha sh x in
theorem endpoints (v : General.Inputs D p g pot) (ha : p.α≠0) (hl : 0<p.l)
    (m : Path D X s) : ∀ᶠ q in pos0, EndsAt p (frame X s q) q := by
  obtain ⟨f,u,h,bg,_⟩ := v.built.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  apply m.transfer (F:=fun Y q => EndsAt p (Y q) q)
  · intro A B q e
    rw [e]
    exact id
  intro K Y k y
  obtain ⟨_,_,_,ht⟩ := Clock.Paper.hard_ratios D.hx D.hy D.hz
  have a := D.ax
  have b := D.ay
  have c := D.az
  have r := hard_at h hp ha k.1.R y (by linarith) (by linarith)
  have t := hard_at h hp ha k.1.T y.rotate (by linarith) (by linarith)
  have i := hard_at h hp ha k.1.U y.rotate.rotate (by linarith) (by linarith)
  rw [bg] at r t i
  filter_upwards [r,t,i,direct_at (v.built.singleRead K Y k y)] with q A B C E
  exact ⟨A,B,C,E⟩

end MWZ.GeneralB
