module
public import MWZ.CentralContact
public import MWZ.SelectionProof
open Complex Set Filter Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving MWZ.Link MWZ.Probe

variable (w : Cutoffs) (p : Model) (K : Mom)
def collapsedContact :=
  ∑ q : Bool, ∑ x : Tag, ∑ z : Tag, ∑ b : Bool, ∑ u : Bool,
    weigh p u * (MWZ.sign b * total w
      (contracted w p (K 0) (K 1) q b u (K 2) (K 3) x z))

lemma contact_exact :
    account w p K (diagonal w) = collapsedContact w p K := by
  simp only [account,diagonal,coincidence,collapsedContact]

def low := mag (sortedMom K 1)
def high := mag (sortedMom K 3)
def ratio := low K / high K

def boundary := collapsedContact w p K + account w p K (faces w)
theorem boundary_exact :
    boundary w p K = account w p K (diagonalRev w) + account w p K (facesRev w) := by
  rw [boundary,← contact_exact,order_independent]

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
include H in
lemma first_zero : sortedMom (X 0) 0 + sortedMom (X 0) 1 = 0 := by
  unfold sortedMom
  split
  · exact H.zero.2
  · exact H.zero.1

include H in
lemma sorted :
    0 < ratio (X 0) ∧ ratio (X 0) ≤ 1 ∧
    Real.log (1 / ratio (X 0)) = |Real.log ((mag (X 0 3)+mag (X 0 3))/(mag (X 0 1)+mag (X 0 1)))| := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have a : (mag (X 0 3)+mag (X 0 3))/(mag (X 0 1)+mag (X 0 1)) =
      mag (X 0 3)/mag (X 0 1) := by field_simp
  rw [a]
  refine ⟨div_pos (Trace.pos H 1) (Trace.pos H 3),?_⟩
  simp only [ratio,low,high,sortedMom,flipAt,H.pairs.1,H.pairs.2,decide_eq_true_eq]
  split
  · rename_i h
    change mag (X 0 3)/mag (X 0 1) ≤ 1 ∧ Real.log (1/(mag (X 0 3)/mag (X 0 1))) = _
    have lt : mag (X 0 3)/mag (X 0 1) ≤ 1 := (div_le_one j).mpr (by linarith)
    exact ⟨lt,by rw [one_div,Real.log_inv,abs_of_nonpos (Real.log_nonpos (div_pos l j).le lt)]⟩
  · rename_i h
    have le : mag (X 0 1) ≤ mag (X 0 3) := by linarith
    exact ⟨(div_le_one l).mpr le,by rw [one_div,inv_div,abs_of_nonneg (Real.log_nonneg ((one_le_div j).mpr le))]⟩

def selected (Y : ℝ → MWZ.Late.Legs) (s : ℝ) :=
  dyson4 w p p.BG (Y s) - (pureDyson w p p.BG K +
    orders (Selection.rest Selection.pair ledger) w p p.BG K) - boundary w p (sortedMom K)

include H in
theorem soft (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hw : w.a ≤ w.b) :
    Tendsto (fun s => selected w p (X 0) Y s - Local.four p s (X 0) w w -
      orderedBulk w p (low (X 0)) (high (X 0)) 0) (𝓝[>] 0) (𝓝 0) := by
  have r := physical w p H g pot hg hw
  dsimp only at r
  rw [normalized w p _ hw (Trace.pos H 1) (Trace.pos H 3) (Trace.aligned H).1.1
    (Trace.aligned H).1.2 (first_zero H) (Trace.aligned H).2,contact_exact] at r
  have j := r.sub (tendsto_const_nhds (x := orderedBulk w p (low (X 0)) (high (X 0)) 0 +
    collapsedContact w p (sortedMom (X 0)) + account w p (sortedMom (X 0)) (faces w) +
    complementary w p (X 0)))
  unfold low high at j
  rw [sub_self] at j
  apply j.congr
  intro s
  unfold selected boundary low high complementary
  rw [Selection.pair_rows.2]
  abel
end MWZ.Central
