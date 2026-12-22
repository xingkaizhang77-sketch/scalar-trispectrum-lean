module
public import MWZ.CommonOuterRead
public import MWZ.CommonAFinal
public import MWZ.CommonBCRows
/-! The late observation surface is a single parameter across time
layers. Only the specified soft coefficients require identification. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonSurface
open MWZ.Spectrum MWZ.Window MWZ.CommonOuter MWZ.BoundaryAgreement
variable {D : Central.Data} {p : Model} {g : Action.Grad} {pot : Wave} {X : ℝ → Mom}

structure Collapsed (D : Central.Data) (p : Model) (X : ℝ → Mom) : Prop where
  original : FullA D p X
  changed : ∀ᶠ s in pos0, CommonA.Pair (Orders.A.fromTree p (X s) s)
    (CommonA.fromTree p (X s) s) (General.read p (X s) s)
  evaluate : ∀ᶠ s in pos0, Read (CommonA.fromTree p (X s) s) (General.read p (X s) s)
  agree : ∀ᶠ s in pos0, reading (CommonA.fromTree p (X s) s) = actual p (X s) s
  running : Tendsto (fun s => reading (CommonA.fromTree p (X s) s) -
    General.actual p (X s) s) pos0 (𝓝 0)
  target : ∀ j, Tendsto (fun s => reading (CommonA.fromTree p (X s) s) -
    Central.A (General.setS D s) p j) pos0 (𝓝 0)

theorem collapsed (v : BoundaryAgreement.Verified D p g pot) (hl : 0<p.l)
    (x : General.Path D.k D.t X) : Collapsed D p X := by
  obtain ⟨_,hp⟩ := External.produce p hl
  obtain ⟨_,_,hd,_,cfg⟩ := x.band D.hk D.ht
  have w := v.collapsed X x
  have z : ∀ᶠ s in pos0, CommonA.Pair (Orders.A.fromTree p (X s) s)
      (CommonA.fromTree p (X s) s) (General.read p (X s) s) := by
    filter_upwards [w.ends,cfg] with s a b using CommonA.pair hp (b.legal hd) a.controls
  have t : ∀ᶠ s in pos0, Read (CommonA.fromTree p (X s) s) (General.read p (X s) s) :=
    z.mono fun _ a => a.read
  have eq : ∀ᶠ s in pos0, reading (CommonA.fromTree p (X s) s) = actual p (X s) s :=
    (t.and w.ends).mono fun _ u => u.1.value.trans u.2.physical.symm
  refine ⟨w,z,t,eq,w.hard.congr' ?_,fun j => (w.wave j).congr' ?_⟩
  all_goals filter_upwards [eq] with s e using congrArg (· - _) e.symm

structure Verified (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave) : Prop where
  layered : BoundaryAgreement.Verified D p g pot
  collapsed : ∀ X, General.Path D.k D.t X → Collapsed D p X
  single : ∀ X s, GeneralB.Path D X s → FourthSurface D p (GeneralB.frame X s)
  squeezed : ∀ R i j s, 0<R → ExchangeSqueezed.Moving R i j s → ThirdSurface p R i j s
  rows : ∀ X s R i j u, GeneralB.Path D X s → 0<R → ExchangeSqueezed.Moving R i j u →
      CommonBC.Rows p (GeneralB.frame X s) i j u

theorem verify (v : BoundaryAgreement.Verified D p g pot) (ha : p.α≠0) (hl : 0<p.l) :
    Verified D p g pot := by
  have a := v.orders.general.paths
  refine ⟨v,fun _ x => collapsed v hl x,fun _ _ m =>
    fourth_surface v ha hl m (CommonBC.currents a ha hl m),?_,
    fun _ _ _ _ _ _ => CommonBC.rows a ha hl⟩
  intro R i j s hr c
  obtain ⟨_,_,h,bg,_⟩ := a.built.tree.background
  obtain ⟨_,hp⟩ := External.produce p hl
  have j := CommonBC.mixed h hp ha hr c
  rw [bg] at j
  exact third_surface v ha hl hr c j
end MWZ.CommonSurface
