module
public import MWZ.LinkPlan
public import MWZ.LinkTips
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
theorem regroup (w : Cutoffs) (M : Model) (S : Setup) (X : Late.Legs) (b : Bool)
    {t : ℝ} (ht : inside w t) :
    mixedV w M S X.p X.q X.r X.s b t = siteJ w M S X.p X.q X.r X.s b t := by
  have hp : 0 < mag (X.p) := X.nonzero _ (by simp)
  have hq : 0 < mag (X.q) := X.nonzero _ (by simp)
  have hr : 0 < mag (X.r) := X.nonzero _ (by simp)
  have hs : 0 < mag (X.s) := X.nonzero _ (by simp)
  have hpq : 0 < mag (X.p+X.q) := X.nonzero _ (by simp)
  have hpr : 0 < mag (X.p+X.r) := X.nonzero _ (by simp)
  have hps : 0 < mag (X.p+X.s) := X.nonzero _ (by simp)
  have hqr : 0 < mag (X.q+X.r) := X.nonzero _ (by simp)
  have hqs : 0 < mag (X.q+X.s) := X.nonzero _ (by simp)
  have hrs : 0 < mag (X.r+X.s) := X.nonzero _ (by simp)
  have dqp : lineD M (X.q+X.p) = lineD M (X.p+X.q) := by rw [add_comm]
  have drp : lineD M (X.r+X.p) = lineD M (X.p+X.r) := by rw [add_comm]

  have drq : lineD M (X.r+X.q) = lineD M (X.q+X.r) := by rw [add_comm]


  have crs := lineEq M (X.r+X.s) (X.p+X.q) (by
    rw [show X.r+X.s+(X.p+X.q)= X.p+X.q+X.r+X.s by abel]; exact X.conservation)
  have cqs := lineEq M (X.q+X.s) (X.p+X.r) (by
    rw [show X.q+X.s+(X.p+X.r)= X.p+X.q+X.r+X.s by abel]; exact X.conservation)
  have cqr := lineEq M (X.q+X.r) (X.p+X.s) (by
    rw [show X.q+X.r+(X.p+X.s)= X.p+X.q+X.r+X.s by abel]; exact X.conservation)
  have sp {i j l : Vec} (hi : 0 < mag i) (hj : 0 < mag j) (hij : 0 < mag (i+j))
      (hl : 0 < mag l) (k : Vec) (z : Bool) := spread M hi hj hij hl k z b (tip ht) S
  simp only [siteJ,J3,Pi.add_apply,
    sp hp hq hpq hs X.r,
    sp hp hq hpq hr X.s,
    sp hp hr hpr hs X.q,
    sp hp hr hpr hq X.s,
    sp hp hs hps hr X.q,
    sp hp hs hps hq X.r,
    sp hq hr hqr hs X.p,
    sp hq hr hqr hp X.s,
    sp hq hs hqs hr X.p,
    sp hq hs hqs hp X.r,
    sp hr hs hrs hq X.p,
    sp hr hs hrs hp X.q]
  simp only [mixedV,foldAll,foldA,foldB,foldC,foldD,foldE,outA,outB,outC,outD,outE,
    rootsA,rootsB,rootsC,rootsE,J2,J1,Pi.add_apply,Bool.not_true,Bool.not_false,
    dqp,drp,drq,crs,cqs,cqr,mul_add]
  ac_rfl
end MWZ.Link
