module
public import MWZ.CentralContour
/-! Fixed-ratio readout. The result is defined by the regulated integrals
and the integer series. No reference waveform enters Reads. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window
variable (p : Model) (K : Mom) (n : ℕ) (s : ℝ)

def pack (v : Bool → ℂ) :=
  units (low K) (high K) / factor (ratio K) * plusConjugate v

def orderedPart : InIn.Reg := fun e r =>
  pack K (fun u => truncated p n u (ratio K) e r)

def contourFP : InIn.Reg := fun e r =>
  rectangle p K s e r + orderedPart p K n e r

def treeFP : InIn.Reg := fun e r =>
  Shared.simultaneous (Local.four p s K) e r + orderedPart p K n e r

def tailValue := pack K (fun u => regularValue p n u (ratio K))

def Reads (z : ℂ) : Prop :=
  ∃ v : Bool → ℂ, (∀ u, RatioRead p n u (ratio K) (v u)) ∧
    Evaluates (treeFP p K n s) (z + pack K v) ∧
    Evaluates (contourFP p K n s) (z + pack K v)

lemma integrated_order (hh : 0 < ratio K) :
    Evaluates (orderedPart p K n) (tailValue p K n) := by
  have h (u : Bool) := evaluate p n u hh
  have y := ((h true).add (h true).bar).add ((h false).add (h false).bar)
  unfold orderedPart
  simp only [tailValue,pack,plusConjugate,Fintype.sum_bool]
  exact y.scale _

theorem unique {x y : ℂ} (h : Reads p K n s x) (k : Reads p K n s y) : x = y := by
  obtain ⟨v,a,b,_⟩ := h
  obtain ⟨w,c,d,_⟩ := k
  have e : v = w := funext fun u => (a u).2.1.unique (c u).2.1
  subst w
  exact add_right_cancel (Moving.unique_value b d)

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Probe.Family Y X a d D)
include H
theorem measured (ha : p.α ≠ 0) (hs : 0 < s) :
    Reads p (X 0) n s (windowValue p (X 0) s) := by
  have r := (sorted H).1
  have h := integrated_order p (X 0) n r
  have c := (read_rectangle p H ha hs).add h
  refine ⟨_,fun u => exact_ratio p n u r,?_,c⟩
  have t := c.add (same_ends p H hs)
  rw [add_zero] at t
  exact t.congr fun _ _ _ _ => by unfold treeFP; ring

theorem finite (ha : p.α ≠ 0) (hs : 0 < s) (z : ℂ) :
    Reads p (X 0) n s z ↔ z =
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag (X 0 1)) (mag (X 0 1))
        (mag (X 0 3)) (mag (X 0 3)) s : ℂ) :=
  ⟨fun h => unique p _ n s h (measured p n s H ha hs), fun e => e.symm ▸ measured p n s H ha hs⟩

theorem any_degree (ha : p.α ≠ 0) (hs : 0 < s) (m : ℕ) (z : ℂ) :
    Reads p (X 0) n s z ↔ Reads p (X 0) m s z :=
  (finite p n s H ha hs z).trans (finite p m s H ha hs z).symm

def FromTree (Y : ℝ → MWZ.Late.Legs) (z : ℂ) : Prop :=
  (∀ w : Cutoffs, w.a ≤ w.b →
    Tendsto (fun t => selected w p K Y t - Local.four p t K w w -
      orderedBulk w p (low K) (high K) 0) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ w, boundary w p (Order.sortedMom K) =
    account w p (Order.sortedMom K) (diagonalRev w) + account w p (Order.sortedMom K) (facesRev w)) ∧
  (∀ e x y, sumKernel p (ratio K) e x y =
    plusConjugate (fun u => finiteKernel p n u (ratio K) e x y +
      removed p n u (ratio K) e x y) / factor (ratio K)) ∧
  Reads p K n s z

theorem from_tree (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (ha : p.α ≠ 0) (hs : 0 < s) (z : ℂ) :
    FromTree p (X 0) n s Y z ↔ z =
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m (mag (X 0 1)) (mag (X 0 1))
        (mag (X 0 3)) (mag (X 0 3)) s : ℂ) := by
  rw [← finite p n s H ha hs z]
  exact ⟨fun h => h.2.2.2,fun h =>
    ⟨fun w hw => soft w p H g pot hg hw,fun w => boundary_exact w p _,
      kernel_decomposition p n (sorted H).1,h⟩⟩
end MWZ.Central
