module
public import MWZ.OpenRest
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The earlier end with a common switch. The missing late strip vanishes for every simultaneous approach of damping and endpoint to zero. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable {ι : Type} {l₀ : Filter ι} {E B : ι → ℝ} {b : ℝ}
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)
variable (H : Path l₀ E B b) (o : Bool)

lemma Path.doubled (h : Path l₀ E B b) : Path l₀ (fun x => 2*E x) B b := by
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩,h.lower,h.surface⟩
  · simpa using ((tendsto_nhdsWithin_iff.mp h.shrinks).1.const_mul 2)
  filter_upwards [h.shrinks.eventually self_mem_nhdsWithin] with x hx
  exact mul_pos (by norm_num) (mem_Ioi.mp hx)

lemma shared (k l : Vec) (e : ℝ) :
    Rate.source p q y a₀ v e true k l = arm p q y a₀ v k l (2*e) := by
  funext t
  norm_num [Rate.source,Rate.switch,arm]

lemma edge_zero :
    edge (b:=0) p hl eq q y a₀ v false 0 = 0 := by
  have hu := (piece_limit p hl eq q y a₀ v (fixed (show (-1:ℝ) ≤ 0 by norm_num)) false).limit 0
  apply tendsto_nhds_unique hu
  apply tendsto_const_nhds.congr'
  filter_upwards with e
  simp only [piece]
  rw [← integral_indicator (gate_ms _ _ _)]
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [Tilt.support 2] with t ht
  have hh : t ∉ gate 0 0 false := by simp [gate,Rate.domain,(ht 0).le,(ht 1).le]
  exact indicator_of_notMem hh _

def sample (k l : Vec) (e b : ℝ) := Rate.sliced (Rate.source p q y a₀ v e true k l) b false 0

include hl eq in
lemma sample_past (W : Cutoffs) {e : ℝ} (he : 0<e) (he' : e≤1) :
    Tendsto (fun x => Rate.moment (Sector.clip W x) e true (Split.mixed p k l q y) 0 a₀ v)
    atBot (𝓝 (sample p q y a₀ v k l e W.b)) := by
  apply (Rate.inner_limit W (Rate.source_int p hl eq q y a₀ v e true he he') false 0).congr'
  exact .of_forall fun x => (Rate.selected _ p hl q y a₀ v e true k).symm

include H in
lemma sample_diff [l₀.IsCountablyGenerated] :
    Tendsto (fun x => Branch.mixedValue p k l q y a₀ v (2*E x)⁻¹ -
      sample p q y a₀ v k l (E x) (B x)) l₀
      (𝓝 (edge (b:=b) p hl eq q y a₀ v false 0)) := by
  have h := ((Branch.difference p hl eq q y a₀ v).comp H.shrinks).add
    ((piece_limit p hl eq q y a₀ v H.doubled false).limit 0)
  rw [zero_add] at h
  apply h.congr'
  have hk : 0<mag k := eq.symm ▸ hl
  filter_upwards [H.shrinks.eventually self_mem_nhdsWithin,
    (tendsto_nhdsWithin_iff.mp H.shrinks).1.eventually (ge_mem_nhds zero_lt_one)] with x he he'
  have j : 0<E x := he
  have w := integral_add_compl (Rate.domain_ms (B x) 0 false)
    (Rate.pure p hl eq q y a₀ v (show 0<2*E x by positivity))
  simp only [Function.comp_apply,Branch.mixedValue,inv_inv,show 2*E x/2=E x by ring,
    (Branch.mixed_diff p hk hl q (v:=v) y a₀ j he').2,sample,shared]
  change _ - (_ : ℂ) + _ = _ - (_ : ℂ)
  have g : sample p q y a₀ v k l (E x) (B x) + piece p q y a₀ v false k l (2*E x) (B x) 0 =
      endAt simple (2*E x) v (Branch.block p k l q a₀ y) 0 := by
    rw [sample,shared]
    exact w
  rw [←g,sample,shared]
  ring
end MWZ.OpenEnd
