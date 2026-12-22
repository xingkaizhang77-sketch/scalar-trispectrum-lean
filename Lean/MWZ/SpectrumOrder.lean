module
public import MWZ.SpectrumTags
/-! Sum before extracting the high-ratio asymptote. The regulator multiplies
the later weights inside all 98 ordered terms, including the residue. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Order MWZ.Span MWZ.FiniteCollapsed MWZ.Probe
variable (p : Model) (K : Mom) (hj : 0<mag (K 1)) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom}
  {a d D : ℝ} (H : Family Y X a d D) (w : Cutoffs) {h e : ℝ}

def integralSum (w : Cutoffs) (e h : ℝ) :=
  ∑ q : Bool, ∑ z : Tag, arm w p q (K 0) (K 1) e (K 2) (K 3) z h

def coeff (a : ℝ) (q u : Bool) (e x : ℝ) :=
  left p hj q a u * right p (K 2) (K 3) (!q) (index p.m (!u)) e x

def profile (a h e x : ℝ) :=
  ∑ q : Bool, ∑ u : Bool, wave p q u h * coeff p K hj a q u e x

def truncated (w : Cutoffs) (e h : ℝ) :=
  ∑ q : Bool, ∑ u : Bool, wave p q u h * (left p hj q w.a u *
    ∑ z, closeTag w p (K 2) (K 3) (!q) (index p.m (!u)) e z h)

lemma original (hh : 0<h) :
    integralSum p K w 0 h = orderedRest (phys w hh) p (change K h) := by
  unfold integralSum orderedRest Order.entry
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => zero_arm w p b hh z

lemma anchor : integralSum p K w 0 1 = orderedRest w p K := by
  rw [original p K w one_pos,show phys w one_pos = w by simp [phys,restrictTo]]
  have r : change K 1 = K := by funext i j;simp [change,Mean.up,ite_apply]
  rw [r]

include H in
theorem remove (hh : 0<h) :
    let K := sortedMom (X 0)
    Tendsto (fun e => integralSum p K w e h) (𝓝[>] 0) (𝓝 (orderedRest (phys w hh) p (change K h))) := by
  intro K
  rw [← original p K w hh]
  exact tendsto_finsetSum Finset.univ (fun q _ => tendsto_finsetSum Finset.univ
    (fun z _ => fixed_arm w p (Trace.pos H 0) (Trace.pos H 1) q (Trace.pos H 2)
      (Trace.pos H 3) hh (Trace.aligned H).1.1 z))

theorem separate (hh : 0<h) (ord : w.a ≤ h*w.b) :
    let K := sortedMom (X 0)
    integralSum p K w e h = remainder p H w e h - (h:ℂ)^(9/2:ℂ) *
      truncated p K (Trace.pos H 1) w e h := by
  intro K
  simp only [integralSum,remainder,truncated,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm (f := fun (u : Bool) (z : Tag) => (h:ℂ)^(9/2:ℂ) * (wave p q u h *
    (left p (Trace.pos H 1) q w.a u * closeTag w p (K 2) (K 3) (!q) (index p.m (!u)) e z h))),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by
    simpa only [Finset.mul_sum] using factor w p (Trace.pos H 0) (Trace.pos H 1) q
      (Trace.pos H 2) (Trace.pos H 3) (e := e) hh ord (Trace.aligned H).1.1 z

include H in
theorem difference_limit (he : 0<e) :
    let K := sortedMom (X 0)
    Tendsto (fun h => truncated p K (Trace.pos H 1) w e h -
      profile p K (Trace.pos H 1) w.a h e (-w.b)) (𝓝[>] 0) (𝓝 0) := by
  intro K
  have v (q u : Bool) : Tendsto (fun h => wave p q u h * (left p (Trace.pos H 1) q w.a u *
        ∑ z, closeTag w p (K 2) (K 3) (!q) (index p.m (!u)) e z h) - wave p q u h *
        coeff p K (Trace.pos H 1) w.a q u e (-w.b)) (𝓝[>] 0) (𝓝 0) := by
    have t := (((grow w (index p.m (!u)) p (Trace.pos H 2) (Trace.pos H 3) (!q) he).const_mul
      (left p (Trace.pos H 1) q w.a u)).sub_const (coeff p K (Trace.pos H 1) w.a q u e (-w.b))).norm
    simp only [K,coeff,sub_self,norm_zero] at t
    apply squeeze_zero_norm' _ t
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [← mul_sub,norm_mul,unit p q u (mem_Ioi.mp hh),one_mul]; exact le_rfl
  simpa only [truncated,profile,← Finset.sum_sub_distrib,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun u _ => v q u

include H in
theorem expansion (he : 0<e) :
    let K := sortedMom (X 0)
    Tendsto (fun h : ℝ => (integralSum p K w e h - (h:ℂ)^3 * leading p K w e) /
      (h:ℂ)^(9/2:ℂ) + profile p K (Trace.pos H 1) w.a h e (-w.b)) (𝓝[>] 0) (𝓝 0) := by
  intro K
  have v := (shared p H w he).sub (difference_limit p H w he)
  rw [sub_zero] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin,(Mean.towards w.hb).eventually
    (Ioo_mem_nhdsLT w.ha)] with h hh u
  have j : (h:ℂ)^(9/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (mem_Ioi.mp hh).ne'))
  rw [separate p H w hh u.1.le]
  dsimp only [K]
  field_simp
  ring
end MWZ.Spectrum
