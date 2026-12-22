module
public import MWZ.ExchangeChargedResolve
/-! Both SK signs and both attachments. The same integrals work for
physical paths with arbitrary convergent hard triangle. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
open MWZ.ExchangeBox
variable {p : Model} {P : Bool → Wave} {K : Mom} {v r t i : ℝ}
  {g : Action.Grad} {pot f u : Wave} {X : ℝ → Mom}

def integral (p : Model) (X : ℝ → Mom) (s : Option Bool) (q e : ℝ) :=
  ∑ a : Bool, unexpanded p a (physical p X s a) q e
def limit (p : Model) (c : Bool) (r t : ℝ) (i : Vec) (v : ℝ) :=
  ∑ a : Bool, limUnder pos0 (reference p c a r t i v)

structure Placement (p : Model) (B : ℂ) (K : Mom) (X : ℝ → Mom)
    (s : Option Bool) (R T v : ℝ) : Prop where
  reached : ∀ a, ∀ᶠ q in pos0, Resolves p B X s a q
  measured : ∀ a, ∀ᶠ q in pos0, ∀ e, 0<e → ExchangeDirect.Measured p a p.m (physical p X s a q e)
  terminal : Terminal (integral p X s) v (limit p s.isSome R T (K 1) v)

theorem placement (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (sh : Attach.Shape K r t i) (x : PhysicalPath X K) (s : Option Bool)
    (hs : currentR K s < currentT K s + mag (K 1)) (hv : v^2=p.m^2) :
    Placement p (f 0) K X s (currentR K s) (currentT K s) v := by
  have u := tendsto_pi_nhds.mp x.1
  have d (n) := vector_cont.continuousAt.tendsto.comp (u n)
  have dr : Tendsto (fun q => currentR (X q) s) pos0 (𝓝 (currentR K s)) := d _
  have dt : Tendsto (fun q => currentT (X q) s) pos0 (𝓝 (currentT K s)) := d _
  have dh : Tendsto (fun q => diagonal (X q) q s) pos0 (𝓝 (currentR K s)) := by
    simp only [diagonal,cEdge,currentR]
    split
    · rw [sh.R,← sh.S]
      exact vector_cont.continuousAt.tendsto.comp ((u 0).add (u 1))
    have w := (u 0).add ray_limit
    rw [add_zero] at w
    exact vector_cont.continuousAt.tendsto.comp w
  have hr : 0<currentR K s := by unfold currentR;split;exact hard2 sh;exact hard0 sh
  have ht : 0<currentT K s := by unfold currentT;split;exact hard0 sh;exact hard2 sh
  have z (a) := path hp ha s.isSome a dr dh dt (u 1) hr ht (hard1 sh) hs
  refine ⟨?_,fun a => (z a).2.integrable,?_⟩
  · intro a
    obtain ⟨d,D,w⟩ := controls sh x.1
    filter_upwards [w,(z a).1,self_mem_nhdsWithin] with q hq n j
    exact resolves h hp ha s a j (hq.lo.trans_le hq.x.1) (hq.lo.trans_le hq.y.1)
      (hq.lo.trans_le hq.z.1) hq.link n
  unfold integral limit
  apply Terminal.sum Finset.univ (U:=fun a => unexpanded p a (physical p X s a))
  intro a _
  obtain ⟨C,c,j⟩ := (z a).2.terminal _ hv
  unfold reference
  rw [c.limUnder_eq]
  exact j

structure Ordered (p : Model) (B : ℂ) (K : Mom) (X : ℝ → Mom) (r t v : ℝ) : Prop where
  b : Placement p B K X none r t v
  left : Placement p B K X (some true) r t v
  right : Placement p B K X (some false) t r v

theorem ordered (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (sh : Attach.Shape K r t i) (x : PhysicalPath X K) (hr : r<t+i) (ht : t<r+i)
    (hv : v^2=p.m^2) : Ordered p (f 0) K X r t v := by
  have l (s : Option Bool) (b : s.getD true = true) : Placement p (f 0) K X s r t v := by
    have j : currentR K s = r := by simpa only [currentR,b,ite_true] using sh.R
    have k : currentT K s = t := by simpa only [currentT,b,ite_true] using sh.T
    rw [← j,← k]
    apply placement h hp ha sh x s _ hv
    rwa [j,k,sh.U]
  refine ⟨l _ rfl,l _ rfl,?_⟩
  have j : currentR K (some false) = t := sh.T
  have k : currentT K (some false) = r := sh.R
  rw [← j,← k]
  apply placement h hp ha sh x _ _ hv
  rwa [j,k,sh.U]

end MWZ.ExchangeCharged
