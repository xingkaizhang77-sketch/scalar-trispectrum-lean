module
public import MWZ.TriadGraphs
public import Clock.AppendixB
/-! Combine all placements before taking the final hard cutoff limits. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Triad
open MWZ.External MWZ.Window Clock.Bulk.SK.Triangle
variable (p : Model) {m r t u : ℝ} (d h : ℂ) (D : Vacuum r (-m)) (E : Vacuum t (-m))
    (F : Vacuum u (-m)) (l : ℝ)
def group (c : Cutoffs) : ℂ :=
  contact p D l t u c +
    Triangle.norm r t u*(-I*Bulk.cubic d l)*(bPart p d h D l t u c + bPart p d h E l u r c +
      bPart p d h F l r t c) +
    (-I*Bulk.quartic d)*(ePart p d h D l t u c + ePart p d h E l u r c + ePart p d h F l r t c) +
    Triangle.norm r t u*(-I*Bulk.cubic d l^2)*(cPart p d h D E F l c + cPart p d h E F D l c +
      cPart p d h F D E l c)
def measured (j r t u : ℝ) : Cutoffs → ℂ :=
  if a : 0<r ∧ 0<t ∧ 0<u ∧ j ≠ 0 then
    group p (↑(1-p.c:ℝ)) (conj p.BG / p.α)
      (BD.Schlafli.vacuum a.1 (neg_ne_zero.mpr a.2.2.2))
      (BD.Schlafli.vacuum a.2.1 (neg_ne_zero.mpr a.2.2.2))
      (BD.Schlafli.vacuum a.2.2.1 (neg_ne_zero.mpr a.2.2.2)) p.l
  else 0
variable {p} {P : Bool → Wave} (hp : Physical p P) (ha : p.α ≠ 0)
    (hv : (-m)^2=p.m^2) {c : Cutoffs} (hc : c.a ≤ c.b)
    (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1)
include hp ha hv hc
include hh in
lemma group_eq : group p d h D E F l c = Triad.factor p (-m) * Bulk.sum (fullGraphs d h D E F l c) := by
  rw [group,d_eq D l hp ha hv hc,b_eq d h D l hp ha hv hc,b_eq d h E l hp ha hv hc,
    b_eq d h F l hp ha hv hc,e_eq d h D l hp ha hv hc hh,e_eq d h E l hp ha hv hc hh,
    e_eq d h F l hp ha hv hc hh,c_eq d h D E F l hp ha hv hc hh,
    c_eq d h E F D l hp ha hv hc hh,c_eq d h F D E l hp ha hv hc hh]
  simp only [fullGraphs,Bulk.sum]
  ring
theorem sum_eq (hr : 0<r) (ht : 0<t) (hu : 0<u) (hj : m ≠ 0) :
    measured p m r t u c = Triad.factor p (-m) * Bulk.sum (AppendixB.graphs p.α p.c p.l p.m m r t u c) := by
  rw [measured,AppendixB.graphs,dite_eq_left ⟨hr,ht,hu,hj⟩,dite_eq_left ⟨hr,ht,hu,hj⟩]
  exact group_eq _ _ _ _ _ _ hp ha hv hc (dictionary p.α p.l p.m (-m) ha hv).2.2.1
end MWZ.Triad
