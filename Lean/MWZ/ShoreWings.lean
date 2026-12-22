module
public import MWZ.ShoreWingSize
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The integrated earlier tails have an extra quadratic zero and a fixed-time limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge

variable {β : ℝ} {f g : Wave} (A : Early β f) {c : ℝ}
include A in
lemma endpoint_fixed (L : Later β g) (hc : -1≤c) :
    Tendsto (fun b => OpenEnd.endpoint A g true b c) future (𝓝 (OpenEnd.endpoint A g true 0 c)) := by
  simp_rw [wing_none A g hc]
  have i := L.small.const_mul (A.tailLimit 1)
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => (i.indicator (strip_ms _ _ _)).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _) i.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hz.1)] with b hb
  simp [indicator,strip,Rate.low,hb.1.le,hz.1.le]

def Bound (F : ℝ → Wave) (D : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ b c, -1≤c → c<0 → ‖F b c‖ ≤ C * D c

variable {F G : ℝ → Wave} {D : ℝ → ℝ}
lemma Bound.add (u : Bound F D) (v : Bound G D) :
    Bound (fun b c => F b c + G b c) D := by
  obtain ⟨C,k,m⟩ := u
  obtain ⟨L,j,n⟩ := v
  refine ⟨C+L,by positivity,fun b c hc h => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (m _ _ hc h) (n _ _ hc h))

lemma pair {f : Bool → ℝ → Wave} (u : ∀ a, Bound (f a) D) :
    Bound (fun b c => ∑ a, f a b c) D := by
  simp only [Fintype.sum_bool]
  exact (u true).add (u false)

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a : Bool) (v : ℝ)

include hl eq in
lemma shells_bound : Bound (shells p hl eq q y a v) (fun c => c^2) := by
  have h (d : Bool) : Bound (fun b => sliceEnd (b:=b) p hl eq q y a v true false d) (fun c => c^2) := by
    obtain ⟨C,hC,g⟩ := sharp p hl eq q y a v d
    let E := (earlier_bound p q y v hl eq false d).some
    exact ⟨‖E.tailLimit 1‖ * C,by positivity,fun _ _ hc ht => wing_norm E hC g hc ht⟩
  exact (h true).add (h false)

include hl eq in
lemma one_bound : Bound (oneWing p hl eq q y) (fun c => ‖Trace.envelope c‖ * c^2) := by
  unfold oneWing
  apply pair
  intro i
  obtain ⟨C,j,h⟩ := (shells_bound p hl eq q y true (index p.m i)).add
    (shells_bound p hl eq q y false (index p.m i))
  unfold Order.basis
  refine ⟨C * ‖-deltaWeight p.m 1 i i‖,by positivity,fun b c hc ht => ?_⟩
  have u : ‖Bulk.power (Δ (-index p.m i)) c‖ = ‖Trace.envelope c‖ := by
    rw [Trace.envelope,Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht),
      norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht)]
    simp [Δ,ix]
  rw [norm_mul,norm_mul,u]
  exact (mul_le_mul_of_nonneg_left (h b c hc ht) (by positivity)).trans_eq (by ring)

include hl eq in
theorem bound : Bound (wingSum p hl eq q) (fun c => ‖Trace.envelope c‖ * c^2) :=
  (pair (one_bound p hl eq q)).add (pair (one_bound p (eq.symm ▸ hl) eq.symm q))

include hl eq in
theorem wing_fixed (hc : -1≤c) : Inner.has (fun b => wingSum p hl eq q b c) := by
  have h {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (y a : Bool) (v : ℝ) :
      Inner.has (fun b => shells p hl eq q y a v b c) := by
    have g (d : Bool) := endpoint_fixed (earlier_bound p q y v hl eq false d).some
      (Branch.later_bound p hl eq q y a v false d) hc
    exact ⟨_,(g true).add (g false)⟩
  simp only [wingSum,oneWing,Fintype.sum_bool]
  repeat' first | apply h | apply Inner.has.add | apply Inner.has.scale
end MWZ.Shore
