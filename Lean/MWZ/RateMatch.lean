module
public import MWZ.RateAct
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Compare the finite-window expressions only through actual past limits. The common rate is then taken to zero. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
open MWZ.Moving MWZ.FiniteCollapsed
variable (W : Cutoffs) {n : ℕ} {G : Weight n} {r : ℝ} {F : Times 2 → ℂ}
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v e : ℝ) (z : Bool)

abbrev Readout := ℝ → Cutoffs → Bool → ℂ
def MatchesRate (L : Readout) : Prop :=
  ∃ g : ℝ → ℂ, Tendsto g pos0 (𝓝 0) ∧ ∀ᶠ d in pos0,
    Tendsto (fun x => L d (Sector.clip W x) false - L d (Sector.clip W x) true) atBot (𝓝 (g d))

variable {W : Cutoffs} {L M : Readout}
lemma same (h : ∀ e w, L e w false = L e w true) : MatchesRate W L := by
  refine ⟨fun _ => 0,tendsto_const_nhds,.of_forall fun d => ?_⟩
  simp_rw [h,sub_self]
  exact tendsto_const_nhds
lemma MatchesRate.add (h : MatchesRate W L) (b : MatchesRate W M) :
    MatchesRate W (fun d w z => L d w z + M d w z) := by
  obtain ⟨f,t,u⟩ := h
  obtain ⟨g,s,v⟩ := b
  refine ⟨_,by simpa only [add_zero] using t.add s,?_⟩
  filter_upwards [u,v] with d j k
  apply (j.add k).congr'
  filter_upwards with x
  ring
lemma MatchesRate.mul (c : ℂ) (h : MatchesRate W L) :
    MatchesRate W (fun d w z => c * L d w z) := by
  obtain ⟨f,t,u⟩ := h
  refine ⟨_,by simpa only [mul_zero] using t.const_mul c,?_⟩
  filter_upwards [u] with d j
  simpa only [mul_sub] using j.const_mul c
lemma sums {ι : Type} [Fintype ι] {H : ι → Readout} (h : ∀ i, MatchesRate W (H i)) :
    MatchesRate W (fun d w z => ∑ i, H i d w z) := by
  unfold MatchesRate at h
  choose f t u using h
  refine ⟨fun d => ∑ i, f i d,?_,?_⟩
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ => t i
  filter_upwards [eventually_all.mpr u] with d j
  simp only [← Finset.sum_sub_distrib]
  exact tendsto_finsetSum _ fun i _ => j i
lemma MatchesRate.replace (h : MatchesRate W L)
    (a : ∀ᶠ e in pos0, ∀ w z, L e w z = M e w z) : MatchesRate W M := by
  obtain ⟨f,t,u⟩ := h
  refine ⟨f,t,?_⟩
  filter_upwards [a,u] with d j k
  simpa only [j] using k

variable (hg : ∀ w, Order.acceptable w G) (u : ∀ a, Uniform (G a)) (j : Fin n) (w : ℝ)
    (a : Signs n) (o : Bool) (W : Cutoffs)
include hg u in
lemma box_int (hr : 0<r) (h : Integrable F space) :
    Integrable (fun t => (Tilt.tilt r G a t * Bulk.power (Δ w) (t j)) * inner W F o (t j))
      (base (window W) n) := by
  simp_rw [inner_eq,← Span.cut]
  exact (remote_int hg u j w a W.hb hr o (h.indicator (Span.box_ms W))).restrict

include hl eq hg u in
lemma compare_box {δ : ℝ} (hδ : 0<δ) :
    MatchesRate W (fun d X z =>
      boxValue X (d+δ) G j w a o (source p q y a₀ v d z k l)) := by
  let f (e : ℝ) (z : Bool) := remote W.b (e+δ) G j w a o (source p q y a₀ v e z k l)
  refine ⟨fun d => f d false - f d true, ?_, ?_⟩
  · have s := transfer p hl eq q y a₀ v hg u j w a W.hb
      (half_pos hδ) o (fun d => d+δ) (by
        filter_upwards [self_mem_nhdsWithin] with d hd; linarith [mem_Ioi.mp hd])
    apply s.congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with d hd
    have m := show 0<d+δ from add_pos hd.1 hδ
    have g (z : Bool) := source_int p hl eq q y a₀ v d z hd.1 hd.2.le
    unfold f remote
    rw [← integral_sub (remote_int hg u j w a W.hb m o (g false))
      (remote_int hg u j w a W.hb m o (g true)),← source_diff]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [← mul_sub]
    simp only [sliced,Pi.sub_apply, integral_sub (g false).integrableOn (g true).integrableOn]
  filter_upwards [Ioo_mem_nhdsGT one_pos] with d hd
  exact (box_limit W hg u (add_pos hd.1 hδ) j w a o
    (source_int p hl eq q y a₀ v d false hd.1 hd.2.le)).sub
    (box_limit W hg u (add_pos hd.1 hδ) j w a o
      (source_int p hl eq q y a₀ v d true hd.1 hd.2.le))
end MWZ.Rate
