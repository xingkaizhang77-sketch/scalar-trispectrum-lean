module
public import MWZ.SwitchPowers
/-! Exactly four components and the unexpanded time-ordering integral.
The same real switching parameter belongs to every original vertex
and remains in the two factors as well as the ordered integral. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e : ℝ)

open MWZ.Moving MWZ.FiniteCollapsed

def piece (k : Mom) (s : ℝ) (same z : Bool) :=
  (collapsed.map fun i => entry w p e s (i.reroute k) i.q same z i.d).sum

def fourTerms (k : Mom) (s : ℝ) :=
  (∑ z : Bool, piece w p e k s true z) + (∑ z : Bool, piece w p e k 1 false z)

def ordered (k : Mom) :=
  (collapsed.map fun i => route w p e 1 (i.reroute k) i.q true i.d).sum

def together (k : Mom) (s : ℝ) := fourTerms w p e k s + ordered w p e k

theorem channel (hs : 0<s) (hd : 0<d) (B : HardBand d D k)
    (C : k 0+k 1+(k 2+k 3)=0) :
    Tilt.channel p k (approxMode s p.m) e collapsed w = together w p e k s := by
  simp only [Tilt.channel,together,fourTerms,piece,ordered,Fintype.sum_bool,← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro i hi
  obtain ⟨a,b⟩ := Late.routes i hi
  have v := (Late.permute (i:=i) a B C rfl).1
  rw [one w p e _ hs hd v _ b,graph_four w p e _ hs hd v _ b]
  simp only [Fintype.sum_bool]

def discrepancy (p : Model) (k : Mom) (s e : ℝ) (w : Cutoffs) :=
  Tilt.channel p k (mode s p.m) e collapsed w - together w p e k s

lemma error_eq (hs : 0<s) (hd : 0<d) (B : HardBand d D k)
    (C : k 0+k 1+(k 2+k 3)=0) :
    discrepancy p k s e = Tilt.error p k s e := by
  funext u
  rw [discrepancy,Tilt.error,channel u p e hs hd B C]

theorem uniform (hd : 0<d) (hD : 0<D) :
    ∃ C : ℝ, 0≤C ∧ ∀ ε : ℝ, 0<ε → ε≤1 → ∀ s : ℝ, 0<s → ∀ K : Mom,
      HardBand d D K → K 0+K 1+(K 2+K 3)=0 → mag (K 0+K 1)=s →
      Tilt.Bounded (C*(s^2/ε^23)) (discrepancy p K s ε) := by
  obtain ⟨C,c,u⟩ := Tilt.uniform p hd hD
  refine ⟨C,c,fun ε a b s hs K B m i => ?_⟩
  rw [error_eq p ε hs hd B m]
  exact u ε a b s hs K B m i

lemma release (hs : 0<s) (hd : 0<d) (B : HardBand d D k)
    (C : k 0+k 1+(k 2+k 3)=0) :
    together w p 0 k s = leadingOrders collapsed w p s k := by
  rw [← channel w p 0 hs hd B C]
  unfold Tilt.channel leadingOrders
  congr 1
  apply List.map_congr_left
  intro i hi
  have h := (Late.routes i hi).2
  generalize i.d = x at *
  cases x <;> try contradiction
  case c x y b => cases b <;> first | contradiction | simp only [Tilt.graph,Tilt.off,substitute]
  all_goals simp only [Tilt.graph,Tilt.off,substitute]
end MWZ.Switch
