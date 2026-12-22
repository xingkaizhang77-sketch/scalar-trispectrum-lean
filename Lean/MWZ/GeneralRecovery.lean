module
public import MWZ.GeneralBridge
public import MWZ.GeneralOrderEdge

/-! Exact bookkeeping before integration, including the ordered part
and the boundary inherited from finite-part subtraction. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Moving (Block)

open MWZ.ExchangeDiff (surface)
open MWZ.Sector (clip)

def reference (w : Cutoffs) (p : Model) (K : Mom) (s e : ℝ) :=
  Sample.channel p K (BD.Schlafli.approxMode s p.m) e 0 collapsed w

def original (w : Cutoffs) (p : Model) (K : Mom) (e : ℝ) :=
  GeneralDyson.switched (Selection.selected Selection.pair Link.ledger) w p p.BG K e

def rest (w : Cutoffs) (p : Model) (K : Mom) :=
  GeneralOrder.wedge w p (Order.sortedMom K) - GeneralOrder.boundary w p (Order.sortedMom K)

def adjusted (w : Cutoffs) (p : Model) (K : Mom) (s e x : ℝ) :=
  original w p K e - (reference w p K s e - reference w p K s 0) - rest w p K +
    (atEnds p K s e x - cut w p K s)

def past (p : Model) (K : Mom) (s e x y : ℝ) :=
  adjusted (clip (surface x) y) p K s e x

structure Recovery (p : Model) (K : Mom) (s : ℝ) : Prop where
  split : ∀ w, reference w p K s 0 = cut w p K s + rest w p K
  full : ∀ w e, original w p K e = Sample.error p K s e 0 w + reference w p K s e
  restored : ∀ w e x, adjusted w p K s e x = Sample.error p K s e 0 w + atEnds p K s e x
  ends : ∃ L : Wave, (∀ᶠ e in pos0, (∀ x, 0<x → Tendsto (past p K s e x) atBot
    (𝓝 (stage p K s e x))) ∧ Tendsto (stage p K s e) pos0 (𝓝 (L e))) ∧
    Tendsto L pos0 (𝓝 (read p K s))

variable {p : Model} {K : Mom} {d D s : ℝ}

theorem recover_at (hd : 0<d) (cfg : GeneralDiff.Config d D K)
    (eq : mag (K 0+K 1)=s) (ready : Fixed p K s) : Recovery p K s := by
  have full (w : Cutoffs) (e : ℝ) : original w p K e =
      Sample.error p K s e 0 w + reference w p K s e := by
    rw [Sample.error,reference,(ready.ledger w).regulated cfg eq e,sub_add_cancel]
    rfl
  have split (w : Cutoffs) : reference w p K s 0 = cut w p K s + rest w p K := by
    have g := (ready.ledger w).selected.trans (ready.identity w)
    unfold Sample.error at g
    rw [GeneralOrder.classified w p hd cfg] at g
    unfold reference rest
    linear_combination g
  refine ⟨split,full,?_,?_⟩
  · intro w e x
    rw [adjusted,full,split]
    abel
  obtain ⟨L,h,b⟩ := ready.physical
  refine ⟨L,?_,b⟩
  filter_upwards [h] with e m
  refine ⟨fun x hx => (m.1 x hx).congr ?_,m.2⟩
  intro y
  unfold past adjusted
  rw [split]
  simp only [raw,original,reference]
  abel

variable {k l : ℝ} {X : ℝ → Mom}

theorem recovery (hk : 0<k) (hl : 0<l) (path : Path k l X) (r : Result p k l X) :
    ∀ᶠ s in pos0, Recovery p (X s) s := by
  obtain ⟨_,_,hd,_,c⟩ := path.band hk hl
  filter_upwards [r.orderedEnds,path.physical,c] with s h a b
  exact recover_at hd b a.2 h
end MWZ.General
