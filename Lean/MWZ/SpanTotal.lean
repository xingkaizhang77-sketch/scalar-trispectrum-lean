module
public import MWZ.SpanRemoval
/-! Common initial time on the two sides. Distinguish the two orders
of taking the ratio limit and removing the past weight. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Probe
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom}
  {a d D : ℝ} (H : Family Y X a d D) (w : Cutoffs) {h e : ℝ}

def change (K : Mom) (h : ℝ) : Mom := fun n =>
  if n < 2 then K n else Mean.up h (K n)

def remainder (e h : ℝ) :=
  let K := sortedMom (X 0)
  ∑ q : Bool, ∑ z : Tag, moved w p (Trace.pos H 0) (Trace.pos H 1) q e (K 2) (K 3) z h

def leading (p : Model) (K : Mom) (w : Cutoffs) (e : ℝ) :=
  ∑ q : Bool, ∑ z : Tag, main w p (j := K 1) q e (K 2) (K 3) z

theorem anchor : remainder p H w 0 1 = Trace.rest p H w := by
  simp only [remainder,at_one,Trace.rest,Trace.other]

theorem shared (he : 0<e) :
    Tendsto (fun h : ℝ => (remainder p H w e h -
      (h:ℂ)^3 * leading p (sortedMom (X 0)) w e) / (h:ℂ)^(9/2:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have v (q : Bool) (z : Tag) := each w p (Trace.pos H 0) (Trace.pos H 1) q
    (Trace.pos H 2) (Trace.pos H 3) he (Trace.aligned H).1.1 z
  simpa only [remainder,leading,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div,
    Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun q _ =>
      tendsto_finsetSum Finset.univ fun z _ => v q z

theorem release (hh : 0<h) :
    let K := change (sortedMom (X 0)) h
    let v := phys w hh
    Tendsto (fun e => remainder p H w e h - Trace.signal p K (Trace.pos H 1) v.a v)
      (𝓝[>] 0) (𝓝 (orderedRest v p K)) := by
  intro K v
  have r := tendsto_finsetSum Finset.univ (fun q _ => tendsto_finsetSum Finset.univ
    (fun z _ => fixed w p (Trace.pos H 0) (Trace.pos H 1) q (Trace.pos H 2) (Trace.pos H 3)
      hh (Trace.aligned H).1.1 z))
  rw [Trace.ordered p K (Trace.pos H 0) (Trace.pos H 1) (Mean.pos hh (Trace.pos H 2))
    (Mean.pos hh (Trace.pos H 3)) v (Trace.aligned H).1.1]
  exact r.sub_const _

theorem check (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hlam : 0 < p.l)
    (ha : p.α ≠ 0) {s : ℝ} (hs : 0 < s) :
    let K := sortedMom (X 0)
    let z : ℂ := TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag (X 0 1)) (mag (X 0 1))
      (mag (X 0 3)) (mag (X 0 3)) s
    let u := Trace.harmonics p K
    (∀ w, Tendsto (fun t => Link.dyson4 w p p.BG (Y t) - Mean.split p H t w w) (𝓝[>] 0)
      (𝓝 (remainder p H w 0 1 + Link.complementary w p (X 0)))) ∧
    Mean.Converges (Local.four p s (X 0)) z ∧ Mean.Converges (Mean.piece p H) u ∧
    Mean.Converges (Mean.split p H s) (z - u) ∧
    (∀ w : Cutoffs, ∀ h : ℝ, ∀ hh : 0<h, let v := phys w hh
      Tendsto (fun e => remainder p H w e h - Trace.signal p (change K h) (Trace.pos H 1) v.a v)
        (𝓝[>] 0) (𝓝 (orderedRest v p (change K h)))) ∧
    ∀ w : Cutoffs, ∀ e : ℝ, 0<e → Tendsto (fun h : ℝ =>
      (remainder p H w e h - (h:ℂ)^3 * leading p K w e) / (h:ℂ)^(9/2:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,u,k,t⟩ := Mean.result p H g pot hg hlam ha hs
  exact ⟨fun v => by rw [anchor];exact r v,u,k,t,fun v _ hh => release p H v hh,
    fun v _ he => shared p H v he⟩
end MWZ.Span
