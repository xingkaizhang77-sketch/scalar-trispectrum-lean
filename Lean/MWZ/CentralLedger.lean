module
public import MWZ.CentralInner
public import MWZ.TraceResult
/-! The physical, ordered 98-term sum at fixed hard scales. The first
line has two independent central times. The second has exactly one.
The last line records only exterior faces and the SK subtraction. -/
open Complex Set MeasureTheory Clock Clock.Bulk Filter
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving MWZ.Link MWZ.Probe
variable (w : Cutoffs) (p : Model)

abbrev Record := Bool → Arm → Arm → ℂ → ℂ

def propagation : Record := fun b A B _ => MWZ.sign b * triangle w A.bulk B.bulk
def diagonal : Record := fun b A B _ => MWZ.sign b * coincident w A B
def faces : Record := fun b A B c => MWZ.sign b * exterior w A B + c * total w B.raw

def diagonalRev : Record := fun b A B _ => MWZ.sign b *
  total w (fun t => B.edge t * A.raw t - B.bulk t * A.edge t)
def facesRev : Record := fun b A B c => MWZ.sign b *
  (A.edge w.b * total w B.bulk - B.edge w.a * total w A.raw) + c * total w B.raw

def account (K : Mom) (f : Record) :=
  ∑ q : Bool, ∑ x : Tag, ∑ z : Tag, ∑ b : Bool, ∑ u : Bool, weigh p u *
    f b (arm w p (K 0) (K 1) q b u x) (arm w p (K 2) (K 3) (!q) b (!u) z)
      (side w p (K 0) (K 1) q (index p.m u) x)

lemma account_add (K : Mom) (f g : Record) :
    account w p K (f+g) = account w p K f + account w p K g := by
  simp only [account,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem order_independent (K : Mom) :
    account w p K (diagonal w) + account w p K (faces w) =
    account w p K (diagonalRev w) + account w p K (facesRev w) := by
  rw [← account_add,← account_add]
  congr 1
  funext b A B c
  simp only [Pi.add_apply,diagonal,faces,diagonalRev,facesRev]
  linear_combination MWZ.sign b * reverse w A B

theorem classified (K : Mom) (hw : w.a ≤ w.b)
    (hj : 0 < mag (K 1)) (hl : 0 < mag (K 3))
    (h : mag (K 0) = mag (K 1)) (k : mag (K 2) = mag (K 3)) :
    orderedRest w p K =
      account w p K (propagation w) + account w p K (diagonal w) + account w p K (faces w) := by
  have r : orderedRest w p K = account w p K (rawPiece w) := by
    unfold orderedRest Order.entry account
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun z _ => ordered_tag w p q z hj h hw hl k x
  rw [r,← account_add,← account_add]
  congr 1
  funext b A B c
  simp only [rawPiece,Pi.add_apply,propagation,diagonal,faces,split w A B]
  ring

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
include H in
theorem physical (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (hw : w.a ≤ w.b) :
    let K := sortedMom (X 0)
    Tendsto (fun s => dyson4 w p p.BG (Y s) - Local.four p s (X 0) w w)
      (𝓝[>] 0) (𝓝 (account w p K (propagation w) + account w p K (diagonal w) +
        account w p K (faces w) + complementary w p (X 0))) := by
  have h := Order.combined p H g pot hg w
  rw [classified w p _ hw (Trace.pos H 1) (Trace.pos H 3)
    (Trace.aligned H).1.1 (Trace.aligned H).1.2] at h
  exact h
end MWZ.Central
