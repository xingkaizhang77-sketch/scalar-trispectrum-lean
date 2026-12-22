module
public import MWZ.ExchangeDirectSplit
public import MWZ.ExchangeSqueezedPathWhole

/-! The physical endpoint order of the single-soft direct vertex.
The normalization applied to the sum is the one in Attach.placedD.
After the two time endpoints, we take the vacuum boundary value of the
entire subtracted SK sum, including the finite reference integral. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDirect
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
open MWZ.ExchangeAbel
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {K : Mom} {r y z v : ℝ} {X : ℝ → Mom}

def Traversed (p : Model) (P : Bool → Wave) (X : ℝ → Mom) (r y z : ℝ) : Prop :=
  ∀ a : Bool, ExchangeLate.Whole p P a (three p a r y z) (kernel p X a)

def OrderedD (p : Model) (B : ℂ) (K : Mom) (v r y z : ℝ) (X : ℝ → Mom) : Prop :=
  let Y := fun q => cycle (cycle (X q))
  let V := Triad.factor p v * Q (p.l+v) r y z
  (∀ᶠ q in pos0, ∀ e : ℝ, 0<e →
    Tendsto (partialD p B Y e q) Tilt.ends (𝓝 (released p B Y e q))) ∧
  Terminal (fun q e => SK.Triangle.norm r y z * released p B Y e q) v V ∧
  SK.Reads (placedD p B (cycle (cycle K)) v r y z) V

variable (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
include hp ha

lemma rest_zero (k : inputs K r y z) (hX : Tendsto X pos0 (𝓝 K))
    (j : Traversed p P X r y z) : Reads (rest p P X) 0 := by
  have c : Tendsto (ExchangeReference.readout p) pos0 (𝓝 0) := by
    apply (ExchangeReference.absent p (ExchangeReference.constant p) (ExchangeReference.residue p)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ExchangeReference.contact_limit hp ha ht).limUnder_eq.symm
  have t := ((j false).error.add (j true).error).sub (frozen ((bounds k hX).1.mul c))
  rw [mul_zero,zero_add,sub_zero] at t
  exact t

include h hv
lemma projected_abel (k : Triplet K r y z) (hs : r+y+z=1) (j : Traversed p P X r y z) :
    Reads (fun q e => SK.Triangle.norm r y z * projected p X v q e)
      (Triad.factor p v * Q (p.l+v) r y z) := by
  have t := ((ExchangeAbel.const (SK.Triangle.norm r y z)).mul
    (((j false).coeff v).add ((j true).coeff v))).add (undamped (abel h hp ha hv k hs))
  rw [zero_add,mul_zero,zero_add] at t
  apply t.congr
  filter_upwards with q
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [both_at h hp ha hv (on_cycle k) he,projected]
  ring

theorem orderedD_of (k : Triplet K r y z) (hs : r+y+z=1)
    (path : ExchangeBox.PhysicalPath X K)
    (j : Traversed p P (fun q => cycle (cycle (X q))) r y z) :
    OrderedD p (f 0) K v r y z X := by
  have s := splitD h hp ha hv (on_cycle k) path.rotate.rotate.1
  have m : 0<p.m := Action.mu_pos p.principal
  have n : v ≠ 0 := by intro t; rw [t] at hv; nlinarith
  have d := (ExchangeAbel.const (SK.Triangle.norm r y z)).mul
    (rest_zero hp ha (on_cycle k) path.rotate.rotate.1 j)
  rw [mul_zero] at d
  refine ⟨s.mono (fun _ i e he => (i e he).1),
    terminal n (projected_abel h hp ha hv k hs j)
      (projected_abel h hp ha (v := -v) (by rw [neg_sq,hv]) k hs j) d ?_,?_⟩
  · filter_upwards [s] with q i
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [(i e he).2]
    ring
  let D := BD.Schlafli.vacuum k.R.pr n
  apply SK.reads_window ((SK.read_Q p.l y z D.kernel (by linarith) k.R.pt.ne'
    k.R.pu.ne' k.R.pr.ne').scale _)
  intro c hc
  rw [Attach.direct_eq h hp ha hv k,Attach.integrated h hp ha hv k.R.pr k.R.pt k.R.pu D hc]
  rfl

omit h hv in
lemma traverse (pr : Prepared p P) (k : inputs K r y z) (hX : Tendsto X pos0 (𝓝 K)) :
    Traversed p P X r y z := by
  obtain ⟨rfl,rfl,rfl,hr,hy,hz⟩ := k
  have d (i : ℕ) : Tendsto (fun q => mag (X q i)) pos0 (𝓝 (mag (K i))) :=
    ExchangeBox.vector_cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hX i)
  exact fun a => ExchangeLate.three_whole hp ha pr a hr hy hz (d 0) (d 1) (d 2)

theorem physicalD_order (pr : Prepared p P) (k : Triplet K r y z) (hs : r+y+z=1)
    (path : ExchangeBox.PhysicalPath X K) : OrderedD p (f 0) K v r y z X :=
  orderedD_of h hp ha hv k hs path (traverse hp ha pr (on_cycle k) path.rotate.rotate.1)

end MWZ.ExchangeDirect
