module
public import MWZ.EndBoth
/-! Opposite soft exponents. On the earlier half only the mixing
sign is summed inside a two-vertex integral. On the later half both
signs are summed. The direction can change when the two scales cross. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

def opposite (K : Mom) (A : ℝ) (t : Point) (q u : Bool) :=
  if flipAt K then ∑ b : Bool,
    (amp 1 p.m b u * signed p (K 0) (K 1) q u t.1) *
      (amp 1 p.m (!b) (!u) * half p (K 2) (K 3) (!q) A t.2 b (index p.m (!u)))
  else ∑ b : Bool,
    (amp 1 p.m b u * half p (K 0) (K 1) q A t.1 (!b) (index p.m u)) *
      (amp 1 p.m (!b) (!u) * signed p (K 2) (K 3) (!q) (!u) t.2)
def off (K : Mom) (A : ℝ) (t : Point) := ∑ q, ∑ u, opposite p K A t q u

include H in
theorem opposite_limit (q u : Bool) :
    let K := X 0
    ∀ᶠ A in atTop, Tendsto (fun t => opposite p K A t q u) joint
      (𝓝 (tensor (column 1 p.m u (out p (K 1) q)) (column 1 p.m (!u) (out p (K 3) (!q))) (flipAt K))) := by
  intro K
  have b := H.lower.trans_le (H.refband 1 (by decide)).1
  have c := H.lower.trans_le (H.refband 3 (by decide)).1
  have l : Tendsto Prod.fst joint atTop := tendsto_fst
  have r : Tendsto Prod.snd joint atTop := tendsto_snd
  simp only [opposite,tensor,column,← mul_add]
  cases flipAt K
  · have y := eventually_all.mpr fun i => recover p b H.pairs.1 H.zero.1 q i u
    filter_upwards [y] with A h
    simp only [Bool.false_eq_true,ite_false]
    exact tendsto_finsetSum Finset.univ fun i _ =>
      (((h (!i)).comp l).const_mul _).mul
        (((signed_limit p c H.pairs.2 H.zero.2 (!q) (!u)).comp r).const_mul _)
  · have y := eventually_all.mpr fun i => recover p c H.pairs.2 H.zero.2 (!q) i (!u)
    filter_upwards [y] with A h
    simp only [ite_true]
    exact tendsto_finsetSum Finset.univ fun i _ =>
      (((signed_limit p b H.pairs.1 H.zero.1 q u).comp l).const_mul _).mul
        (((h i).comp r).const_mul _)

include H in
theorem off_limit (ha : p.α≠0) :
    let K := X 0
    ∀ᶠ A in atTop, Tendsto (off p K A) joint
      (𝓝 (Local.printedLocal p (mag (K 1)) (mag (K 3)))) := by
  intro K
  have b := H.lower.trans_le (H.refband 1 (by decide)).1
  have c := H.lower.trans_le (H.refband 3 (by decide)).1
  have u : flipAt K = decide (mag (K 3) < mag (K 1)) := by
    simp [flipAt,K,H.pairs.1,H.pairs.2,show mag (X 0 3)+mag (X 0 3) < mag (X 0 1)+mag (X 0 1) ↔
      mag (X 0 3) < mag (X 0 1) by constructor <;> intro <;> linarith]
  rw [← Local.identify p _ _ b c ha,← u]
  filter_upwards [eventually_all.mpr (fun q => eventually_all.mpr (opposite_limit p H q))] with A h
  exact tendsto_finsetSum Finset.univ fun q _ => tendsto_finsetSum Finset.univ fun v _ => h q v
end MWZ.Branch
