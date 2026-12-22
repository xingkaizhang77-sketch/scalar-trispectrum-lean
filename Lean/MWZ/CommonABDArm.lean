module
public import MWZ.CommonAFinal
public import MWZ.CommonABDZero
public import MWZ.BoundaryPhysicalA
/-! One pair of hard external legs, with the closing time shared by
its nested propagator and its outer vertex before taking any limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.BDOrderBC MWZ.FiniteCollapsed
open MWZ.Orders (Proven)
open MWZ.General
open MWZ.BDOrderA
variable {p : Model} {P : Bool → Wave} {i j : Vec} {v b T e : ℝ} {a q : Bool}
set_option maxHeartbeats 1000000

def changeAt (X U V : Orders.Field) :=
  ∀ e, 0<e → ∀ T b, T≤b → b<0 → U e (T,b) = X e (T,b) - V e (T,b)

private lemma transport (L : Orders.Field)
    {X Y W R A B C D E F G H : Orders.Field} {z : ℂ}
    (d : Proven (fun e w => L e w+(X e w-Y e w)+(W e w-R e w)) z)
    (ix : changeAt X A E) (iy : changeAt Y B F) (iw : changeAt W C G) (ir : changeAt R D H)
    (u : Proven E 0) (v : Proven F 0) (s : Proven G 0) (t : Proven H 0) :
    Proven (fun e w => L e w+(A e w-B e w)+(C e w-D e w)) z := by
  have h := (d.sub (u.sub v)).sub (s.sub t)
  simp only [sub_zero] at h
  apply h.congr
  intro e he T b ht hb hn
  have r := (ht.trans hb).le
  rw [ix e he T b r hn,iy e he T b r hn,iw e he T b r hn,ir e he T b r hn]
  abel

def checkedArm (p : Model) (i j : Vec) :=
  ∀ q a u, Proven (fun e w => Protocol.hard (shared e w) p i j q a (index p.m u))
    (General.side p i j q a (index p.m u))

theorem shared_arm (hp : Physical p P) (hi : 0<mag i) (hj : 0<mag j)
    (l : armOK p i j) (h : Orders.A.Hard p i j) : checkedArm p i j := by
  intro q a u
  obtain ⟨_,g,t,r,s⟩ := l q a u
  let v := index p.m u
  let D := fun e w x y => Native.realDirect p x y q a v e w
  let B := fun e w x => Native.realBefore p x q a v e w
  let L := fun e w => average2 (B e w j) (B e w i) +
    (D e w i j - average2 (D e w (-j) j) (D e w (-i) i))
  have ni : 0<mag (-i) := by rwa [mag_flip]
  have nj : 0<mag (-j) := by rwa [mag_flip]
  have rep {x y : Vec} (hx : 0<mag x) (hy : 0<mag y)
      (f : General.integrals p x y q a v) :
      changeAt (Orders.A.mixed p x y q a v) (CommonOuter.cut (live p x y q a v))
        (extraReal p x y q a v) :=
    fun _ he _ _ hT hb => split hp hx hy f he hT hb
  exact transport L (X:=Orders.A.mixed p i j q a v) (Y:=Orders.A.mixed p (-j) j q a v)
    (W:=Orders.A.mixed p j i q a v) (R:=Orders.A.mixed p (-i) i q a v) (h q a u)
    (rep hi hj g) (rep nj hj t) (rep hj hi r) (rep ni hi s)
    (extra_real_zero p hi hj q a v) (extra_real_zero p nj hj q a v)
    (extra_real_zero p hj hi q a v) (extra_real_zero p ni hi q a v)

def raySide (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  average2 (BoundaryFlat.raw p j q a v θ w) (BoundaryFlat.raw p i q a v θ w) +
    (Native.direct p i j q a v θ w -
      average2 (Native.direct p (-j) j q a v θ w) (Native.direct p (-i) i q a v θ w)) +
    (ray p i j q a v θ w - ray p (-j) j q a v θ w) +
    (ray p j i q a v θ w - ray p (-i) i q a v θ w)

def rayLinked (p : Model) (i j : Vec) :=
  ∀ q a u, Rel (fun e w => Protocol.hard (shared e w) p i j q a (index p.m u))
    (raySide p i j q a (index p.m u))

theorem linkSide (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i) (hj : 0<mag j)
    (l : armOK p i j) : rayLinked p i j := by
  intro q a u
  let v := index p.m u
  obtain ⟨_,g,t,r,s⟩ := l q a u
  have ni : 0<mag (-i) := by rwa [mag_flip]
  have nj : 0<mag (-j) := by rwa [mag_flip]
  have d := Native.minus (Native.direct_rel p hi hj q a v)
    (Native.mean2 (Native.direct_rel p nj hj q a v) (Native.direct_rel p ni hi q a v))
  have f := Native.mean2 (BoundaryFlat.linked (p:=p) hj q a u) (BoundaryFlat.linked (p:=p) hi q a u)
  exact Native.plus (Native.plus (Native.plus f d)
    (Native.minus (live_rel hp ha hi hj g) (live_rel hp ha nj hj t)))
      (Native.minus (live_rel hp ha hj hi r) (live_rel hp ha ni hi s))

end MWZ.CommonA
