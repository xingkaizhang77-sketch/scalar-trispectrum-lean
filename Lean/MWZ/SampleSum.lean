module
public import MWZ.SamplePowers
/-! Exact branch sum for the two-rate channel. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

open MWZ.Moving MWZ.FiniteCollapsed

def piece (k : Mom) (s : ℝ) (same z : Bool) :=
  (collapsed.map fun i => entry w p e δ s (i.reroute k) i.q same z i.d).sum

def fourTerms (k : Mom) (s : ℝ) :=
  (∑ z : Bool, piece w p e δ k s true z) + (∑ z : Bool, piece w p e δ k 1 false z)

def ordered (k : Mom) :=
  (collapsed.map fun i => route w p e δ 1 (i.reroute k) i.q true i.d).sum

def together (k : Mom) (s : ℝ) := fourTerms w p e δ k s + ordered w p e δ k

theorem channel_eq (hs : 0<s) (hd : 0<d) (B : HardBand d D k)
    (C : k 0+k 1+(k 2+k 3)=0) :
    channel p k (approxMode s p.m) e δ collapsed w = together w p e δ k s := by
  simp only [channel,together,fourTerms,piece,ordered,Fintype.sum_bool,← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro i hi
  obtain ⟨a,b⟩ := Late.routes i hi
  have v := (Late.permute (i:=i) a B C rfl).1
  rw [one w p e δ _ hs hd v _ b,graph_four w p e δ _ hs hd v _ b]
  simp only [Fintype.sum_bool]

end MWZ.Sample
