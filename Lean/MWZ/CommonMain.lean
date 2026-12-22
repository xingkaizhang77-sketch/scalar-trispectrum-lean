module
public import MWZ.CommonExtension
public import MWZ.CommonBCAnchored
public import MWZ.OrdersComplete
/-! For a fixed nonzero soft momentum, on a common final hypersurface,
the four real orders agree with the tilted contour. Only after these
limits is the target oscillation read. An interior line is calculated
in its own specified order, with no interchange of vertex labels. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonEnd
open MWZ.Window MWZ.Spectrum MWZ.CommonOuter MWZ.CommonTransport
open MWZ.CommonBC MWZ.BoundaryAgreement MWZ.BDOrderBC
open MWZ.Attach (cycle)
open MWZ.GeneralB (frame)
open MWZ.ExchangeSingle (total)
open MWZ.ExchangeSqueezed (Moving)
set_option maxHeartbeats 1400000

variable (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)

structure Placement (K : Mom) (q : ℝ) : Prop where
  branches : BranchB p K q
  interior : ∀ o a, CommonRay.Anchored p K q o a

structure Verified : Prop where
  auxiliary : Orders.Complete D p g pot
  surfaces : CommonSurface.Verified D p g pot
  lines : Lines p
  collapsed : ∀ X, General.Path D.k D.t X → CommonA.Common D p X
  single : ∀ X s, GeneralB.Path D X s → Fourth D p (frame X s) ∧
    ∀ᶠ q in pos0, let K := frame X s q; Placement p K q ∧ Placement p (cycle K) q ∧ Placement p (cycle (cycle K)) q
  squeezed : ∀ R i j s, 0<R → Moving R i j s → Third p R i j s ∧
    ∀ᶠ q in pos0, BranchC p i j s q ∧ BranchC p j i s q

theorem verify (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) : Verified D p g pot := by
  have v := CommonSurface.verify (BoundaryAgreement.verify D p g pot hg ha hl) ha hl
  have z := v.layered.orders.general
  obtain ⟨_,_,h,_,_⟩ := z.paths.built.tree.background
  obtain ⟨_,hp⟩ := External.produce p hl
  refine ⟨Orders.complete D p g pot hg ha hl,v,fun _ hi => CommonA.mixed_line hp ha hi,
    fun _ x => CommonA.full z ha hl x,?_,?_⟩
  · intro X s m
    refine ⟨CommonEnd.single v ha hl m,?_⟩
    filter_upwards [opened m,self_mem_nhdsWithin] with q l hq
    have c {K : Mom} (k : OpenLegs K q) : Placement p K q :=
      ⟨branchB h hp ha k hq,CommonRay.verified hp ha k hq⟩
    exact ⟨c l.1,c l.2.1,c l.2.2⟩
  · intro R i j s hr c
    refine ⟨CommonEnd.third v ha hl hr c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.scale.eventually (lt_mem_nhds hr),
      c.swap.scale.eventually (lt_mem_nhds hr)] with q hq hi hj
    exact ⟨branchC h hp ha c hq hi hj,branchC h hp ha c.swap hq hj hi⟩

theorem main (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) :
    Verified D p g pot ∧
    (∀ n : ℝ, 0<n → Verified D (Central.scale p n) g pot) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  have t (n : ℝ) (hn : 0<n) : Verified D (Central.scale p n) g pot := by
    apply verify D _ g pot hg
    · simpa only [Central.scale,dite_eq_left hn] using ha
    · simpa only [Central.scale,dite_eq_left hn] using mul_pos hn hl
  exact ⟨verify D p g pot hg ha hl,t,fun h K k j =>
    Central.asymptotic D p ha h K j (fun n hn => (t n hn).surfaces.layered.orders.general.paths.built.tree.finite K k j)⟩
end MWZ.CommonEnd
