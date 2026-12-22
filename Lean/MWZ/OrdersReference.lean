module
public import MWZ.OrdersFour
public import MWZ.OrdersFixedSK

/-! Both presentations of the reference. The actual rotated SK kernel
and the original pair of independently averaged vertices have the same
four readings, with the integer jet removed exactly as in Central.wave. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders.Reference
open MWZ.Spectrum MWZ.Window
variable (p : Model) (K : Mom) (n : ℕ) (s : ℝ)
def tree : Field := fun e w =>
  averageBoth (MWZ.Local.four p s K) e w + Sector.reference p K n e w
def regular : ℂ :=
  Central.pack K (fun u => Central.seriesAt p n u (Central.ratio K))
def signal : Field := fun e w => Axis.joint p n K s e w - regular p K n

structure Inspection : Prop where
  ordered : Proven (Sector.reference p K n) (Central.tailValue p K n)
  reading : Coupled (MWZ.Local.four p s K) (Central.windowValue p K s)
  initial_eq : ∀ e r, tree p K n s e (diagonal r) = Central.treeFP p K n s e r
  jump_eq : ∀ e r, Axis.joint p n K s e (diagonal r) = Central.joint p n K s e r
  averaged : Proven (tree p K n s) (Central.wave p n K s + Central.tailValue p K n)
  actual : Proven (Axis.joint p n K s) (Central.wave p n K s + Central.tailValue p K n)
  subtracted : Proven (signal p K n s) (Central.wave p n K s)
  diagonal_result : Twice pos0 pos0 (fun e r => Central.joint p n K s e r - regular p K n)
    (Central.wave p n K s)

set_option maxHeartbeats 800000 in
lemma assemble (hh : 0<Central.ratio K) (lh : Central.ratio K≤1)
    (y : Coupled (MWZ.Local.four p s K) (Central.windowValue p K s))
    (v : Central.Reads p K n s (Central.windowValue p K s)) : Inspection p K n s := by
  obtain ⟨d,eq,_⟩ := Sector.limit p n K hh lh
  have z := (Central.evaluation p n K s hh v).1
  have a : regular p K n = Central.tailValue p K n := by
    unfold regular Central.tailValue
    exact congrArg (Central.pack K) (funext fun u => (Central.exact_ratio p n u hh).2.1.tsum_eq)
  obtain ⟨V,t,_,e⟩ := v
  have c : V = fun u => Central.regularValue p n u (Central.ratio K) :=
    funext fun u => (t u).2.1.unique (Central.exact_ratio p n u hh).2.1
  rw [c,← Central.joint_eq p n K hh,← z] at e
  have j := Axis.joint_read p n K s hh lh e
  have m := j.sub (fixed (Central.tailValue p K n))
  change Proven _ (Central.wave p n K s + Central.tailValue p K n - Central.tailValue p K n) at m
  rw [add_sub_cancel_right] at m
  refine ⟨d,y,?_,Axis.joint_link p n K s hh,?_,j,?_,?_⟩
  · intro e r
    exact congrArg₂ (fun a b : ℂ => a+b) (diagonal_both (MWZ.Local.four p s K) e r) (eq e r)
  · exact z.symm ▸ (y.total.add d)
  · unfold signal;rw [a];exact m
  · have t := m.linked
    simp only [Axis.joint_link p n K s hh] at t
    rw [a]; exact t

theorem all {k l : ℝ} (hk : 0<k) (hl : 0<l) (ha : p.α≠0) (hs : 0<s) :
    Inspection p (Probe.Geometry.quad k l 0) n s := by
  obtain ⟨_,H⟩ := Probe.Geometry.realizable hk hl
  obtain ⟨hh,lh,_⟩ := Central.sorted H
  exact assemble p _ n s hh lh (Four.simultaneous_signal p H ha hs)
    (Central.measured p n s H ha hs)

def retained (p : Model) (K : Mom) (n : ℕ) :=
  Proven (Sector.live p K n) (GeneralOrder.evaluated p K n) ∧
  (∀ e r, Sector.live p K n e (diagonal r)=GeneralOrder.observed p K n e r) ∧
  Twice pos0 pos0 (GeneralOrder.observed p K n) (GeneralOrder.evaluated p K n)

theorem moved {k l : ℝ} {X : ℝ → Mom} (hk : 0<k) (hl : 0<l) (g : General.Path k l X) :
    ∀ᶠ q in pos0, ∀ n, retained p (X q) n :=
  (GeneralOrder.moving p hk hl g).released.mono fun _ h n => Sector.actual p n _ h.1 h.2.1

end MWZ.Orders.Reference

