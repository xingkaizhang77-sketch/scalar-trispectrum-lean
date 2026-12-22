module
public import MWZ.GeneralOrderSorting

/-! The ordered term at any conserved collapsed path on a fixed time box.
The limiting bulk is exactly the reference with the integer-series
prescription, including the inclusive endpoint at equal energies. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving
open MWZ.Spectrum

variable (w : Cutoffs) (p : Model) {i j : Vec} {X : ℝ → Mom} {k l : ℝ}
  (hk : 0<k) (hl : 0<l) (g : General.Path k l X)

lemma fix_edge (h : i+j=0) (q : Bool) :
    General.fix p i j q w = Local.edge p i j q w := by
  have m : mag i = mag j := by rw [eq_neg_of_add_eq_zero_left h,mag_flip]
  have e : Local.edge p j i q w = Local.edge p i j q w := by
    funext a v
    simp only [Local.edge,localCT,Moving.common,m,add_comm
      (Moving.last p i q true v w + Moving.last p i q false v w)]
  funext a v
  simp only [General.fix,← eq_neg_of_add_eq_zero_left h,
    ← eq_neg_of_add_eq_zero_right h,e,General.average2,General.counter,General.front,m]
  ring

lemma earlier {K : Mom} (h : K 0+K 1=0) (h' : K 2+K 3=0) :
    General.ordered w p K = Local.ordering p w K := by
  simp only [General.ordered,General.extra,Local.ordering,Local.earlier,fix_edge w p h,fix_edge w p h']

open Probe.Geometry
include hk hl
lemma identify (hw : w.a ≤ w.b) :
    let K := quad k l 0
    wedge w p (sortedMom K) - boundary w p (sortedMom K) =
      Central.orderedBulk w p (Central.low K) (Central.high K) 0 +
        Central.boundary w p (sortedMom K) := by
  obtain ⟨_,H⟩ := realizable hk hl
  let K := quad k l 0
  have hm : K 0+K 1+(K 2+K 3)=0 := by rw [H.zero.1,H.zero.2,zero_add]
  have c : GeneralDiff.Config (min k l) (max k l) K := by
    refine ⟨H.refband,hm,?_⟩
    rw [H.zero.1]
    simpa [mag,scalar] using div_pos H.lower (by norm_num : (0:ℝ)<24)
  dsimp only
  rw [← classified w p H.lower c,earlier w p H.zero.1 H.zero.2,
    Order.all w p H.lower H.refband hm H.pairs,
    Central.classified w p _ hw (Trace.pos H 1) (Trace.pos H 3)
      (Trace.aligned H).1.1 (Trace.aligned H).1.2,
    Central.normalized w p _ hw (Trace.pos H 1) (Trace.pos H 3)
      (Trace.aligned H).1.1 (Trace.aligned H).1.2 (Central.first_zero H) (Trace.aligned H).2,
    Central.contact_exact,Central.boundary,Central.low,Central.high,add_assoc]

include g in
theorem ordered_limit (hw : w.a ≤ w.b) :
    let K := quad k l 0
    Tendsto (fun s => General.ordered w p (X s)) pos0
      (𝓝 (Central.orderedBulk w p (Central.low K) (Central.high K) 0 +
        Central.boundary w p (sortedMom K))) := by
  obtain ⟨d,D,hd,_,cfg⟩ := g.band hk hl
  let e := sorted hk hl g
  dsimp only
  rw [← identify w p hk hl hw]
  apply ((wedge_limit w p e).sub (boundary_limit w p hw e)).congr'
  filter_upwards [cfg] with s a
  exact (classified w p hd a).symm

structure Reference (p : Model) (X : ℝ → Mom) (K : Mom) : Prop where
  window : ∀ w : Cutoffs, w.a ≤ w.b →
    Tendsto (fun s => General.ordered w p (X s)) pos0
      (𝓝 (Central.orderedBulk w p (Central.low K) (Central.high K) 0 +
        Central.boundary w p (sortedMom K)))
  faces : ∀ w, Central.boundary w p (sortedMom K) =
    Central.account w p (sortedMom K) (Central.diagonalRev w) +
      Central.account w p (sortedMom K) (Central.facesRev w)
  range : 0 < Central.ratio K ∧ Central.ratio K ≤ 1
  split : ∀ n e x y, Central.sumKernel p (Central.ratio K) e x y =
    Central.plusConjugate (fun u => Central.finiteKernel p n u (Central.ratio K) e x y +
      Central.removed p n u (Central.ratio K) e x y) / Central.factor (Central.ratio K)
  powers : ∀ n u, Central.RatioRead p n u (Central.ratio K)
    (Central.regularValue p n u (Central.ratio K))
  regulator : ∀ n, Tendsto (Central.orderedFP p n (Central.ratio K)) pos0
    (𝓝 (Central.regularTerm p n (Central.ratio K)))
  value : ∀ n, InIn.Evaluates (Central.orderedPart p K n) (Central.tailValue p K n)

include g in
theorem reference : Reference p X (quad k l 0) := by
  obtain ⟨_,H⟩ := realizable hk hl
  obtain ⟨hr,hr',_⟩ := Central.sorted H
  exact ⟨fun w => ordered_limit w p hk hl g,fun w => Central.boundary_exact w p _,⟨hr,hr'⟩,
    fun n => Central.kernel_decomposition p n hr,fun n u => Central.exact_ratio p n u hr,
    fun n => Central.limit p n hr,fun n => Central.integrated_order p _ n hr⟩

end MWZ.GeneralOrder
