module
public import MWZ.LocalMatch
open Complex Filter Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Local
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Link

variable (p : Model)
def printedLocal (k u : ℝ) : ℂ :=
  AppendixA.localSignal (AppendixA.prefactor p.α p.Λ p.m k k u u)
    p.c p.l p.m ((u+u)/(k+k))

lemma sum_paper (j l : Vec) (s : ℝ) :
    paper p j l s = printedLocal p (mag j) (mag l) +
      (a24 p.α p.Λ p.c p.l p.m (mag j) (mag l) s:ℂ) := by
  rw [paper,← Paper.FiniteMatch.collapsed_eq]
  simp only [AppendixA.signal,printedLocal,a24,AppendixA.nonlocalSignal,
    Paper.FiniteMatch.vertex,AppendixA.prefactor,AppendixA.same,AppendixA.opposite,neg_mul,
    ofReal_add,ofReal_sub,ofReal_one]

def selected (j l : Vec) (f : Bool) :=
  ∑ q : Bool, products p.m (out p j q) (out p l (!q)) f

theorem identify (j l : Vec) (hj : 0 < mag j) (hl : 0 < mag l) (ha : p.α ≠ 0) :
    selected p j l (decide (mag l < mag j)) = printedLocal p (mag j) (mag l) := by
  have h := matched p j l hj hl ha one_pos
  rw [sum_paper,← both p j l hj hl ha one_pos,add_comm (printedLocal _ _ _)] at h
  simp only [foldedValue,answer,labels,Finset.sum_add_distrib,signalPair] at h
  rw [Finset.sum_comm] at h
  exact add_left_cancel h
end MWZ.Local
