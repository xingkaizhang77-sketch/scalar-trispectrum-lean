module
public import MWZ.CommonOuterJoin
/-! The physical read uses one late time. All limUnder calls below
are identified with witnessed limits, in the order T, b, e. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonOuter
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded MWZ.ExchangeCharged MWZ.CommonBC MWZ.FiniteCollapsed
set_option maxHeartbeats 1000000
variable {p : Model} {a : Bool} {k e t b x : ℝ} {U V Y : Wave} {N : ℂ}

open MWZ.Attach (cycle)
open MWZ.BDOrderBC
open MWZ.ExchangeSingle (total)
open MWZ.GeneralB (frame)
open MWZ.ExchangeSqueezed (Moving)
open MWZ.BoundaryAgreement Clock.Bulk.SK
variable {D : Central.Data} {X : ℝ → Mom} {i j s : ℝ → Vec} {R q r y v : ℝ}
  {K : Mom} {B : ℂ} {g : Action.Grad} {pot : Wave}

def Read (F : Orders.Field) (v : ℂ) :=
  Orders.Three pos0 future atBot (fun e b T => F e (T,b)) v

def reading (F : Orders.Field) :=
  limUnder pos0 fun e => limUnder future (Orders.past (F e))

lemma Read.value {F : Orders.Field} {v : ℂ} (h : Read F v) : reading F = v := by
  obtain ⟨_,a,b⟩ := h
  apply Tendsto.limUnder_eq
  apply a.congr'
  filter_upwards [b] with e he
  obtain ⟨_,j,l⟩ := he
  exact (j.congr' (l.mono (fun _ t => t.limUnder_eq.symm)) :
    Tendsto (Orders.past (F e)) future _).limUnder_eq.symm

def signalB (D : Central.Data) (p : Model) (Z : ℝ → Mom) (q : ℝ) :=
  ExchangeSingle.prefactor D p * (tone p.l q * reading (fourth D p (Z q) q)).re

def signalC (p : Model) (i j s : ℝ → Vec) (q : ℝ) :=
  let V := tone p.l q * (ExchangeGradient.amplitude p * reading (atC p i j s q))
  V + conj V

structure FourthSurface (D : Central.Data) (p : Model) (Z : ℝ → Mom) : Prop where
  original : Single D p Z
  correction : ∀ᶠ q in pos0, Change (realB D p (Z q) q) (fourth D p (Z q) q) (offsetB D p Z q)
  evaluation : ∀ᶠ q in pos0, Read (fourth D p (Z q) q) (valB D p Z q - offsetB D p Z q)
  difference : Tendsto (fun q => reading (fourth D p (Z q) q) - valB D p Z q) pos0 (𝓝 0)
  target : ∀ K, Central.route D K → Tendsto (fun q => signalB D p Z q - q^(3/2:ℝ) *
    (Central.B (General.setR D (total D*q)) p K).re) pos0 (𝓝 0)

structure ThirdSurface (p : Model) (R : ℝ) (i j s : ℝ → Vec) : Prop where
  original : Squeezed p R i j s
  correction : ∀ᶠ q in pos0, Change (Orders.C.totalAt p p.BG i j s q) (atC p i j s q) (offsetC p i j q)
  evaluation : ∀ᶠ q in pos0, Read (atC p i j s q) (valC p p.BG i j s q - offsetC p i j q)
  difference : Tendsto (fun q => reading (atC p i j s q) - valC p p.BG i j s q) pos0 (𝓝 0)
  target : Tendsto (fun q => signalC p i j s q -
    ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag (i q)) (mag (j q)) q))
    pos0 (𝓝 0)

variable (proofs : BoundaryAgreement.Verified D p g pot) (ha : p.α≠0) (hl : 0<p.l)
include proofs ha hl
theorem fourth_surface (m : GeneralB.Path D X s)
    (w : ∀ᶠ q in pos0, let Y := frame X s q
      CommonBC.Placed p p.BG Y q ∧ CommonBC.Placed p p.BG (cycle Y) q ∧
      CommonBC.Placed p p.BG (cycle (cycle Y)) q) : FourthSurface D p (frame X s) := by
  let Y := frame X s
  obtain ⟨f,u,h,bg,_⟩ := proofs.orders.general.paths.built.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  have d : ∀ᶠ q in pos0, OpenLegs (cycle (cycle (Y q))) q := by
    apply m.transfer (F:=fun Z q => OpenLegs (cycle (cycle (Z q))) q)
    · intro A B q e;rw [e];exact id
    intro K Z k y
    obtain ⟨_,_,_,t⟩ := Clock.Paper.hard_ratios D.hx D.hy D.hz
    have a := D.ax
    have b := D.ay
    have c := D.az
    exact regular_path k.1.U y.rotate.rotate (by linarith) (by linarith)
  have r : ∀ᶠ q in pos0, Change (realB D p (Y q) q) (fourth D p (Y q) q) (offsetB D p Y q) := by
    filter_upwards [w,d,self_mem_nhdsWithin] with q t l hq
    have j := directB h hp ha l hq
    rw [bg] at j
    exact combineB j t.1 t.2.1 t.2.2 _ _ _
  have k := proofs.single X s m
  have z : ∀ᶠ q in pos0, Read (fourth D p (Y q) q) (valB D p Y q - offsetB D p Y q) :=
    (r.and k.joined).mono fun _ y => y.1.apply y.2.real
  refine ⟨k,r,z,?_,fun _ pK => (newB m k pK).congr' ?_⟩
  · have a := (offB p m).neg
    rw [neg_zero] at a
    apply a.congr'
    filter_upwards [z] with q hq
    rw [hq.value];ring
  · filter_upwards [z] with q hq
    unfold signalB observedB
    rw [hq.value]

theorem third_surface (hr : 0<R) (c : Moving R i j s)
    (w : ∀ᶠ q in pos0, CommonBC.Bis p p.BG i j s q ∧ CommonBC.Bis p p.BG j i s q) :
    ThirdSurface p R i j s := by
  obtain ⟨f,u,h,bg,_⟩ := proofs.orders.general.paths.built.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  have r : ∀ᶠ q in pos0, Change (Orders.C.totalAt p p.BG i j s q)
      (atC p i j s q) (offsetC p i j q) := by
    filter_upwards [w,c.scale.eventually (lt_mem_nhds hr),
      c.swap.scale.eventually (lt_mem_nhds hr),self_mem_nhdsWithin] with q t hi hj hq
    have l := directC_eq h hp ha c hq hi hj
    rw [bg] at l
    exact combineC l t.1 t.2
  have k := proofs.squeezed R i j s hr c
  have z : ∀ᶠ q in pos0, Read (atC p i j s q) (valC p p.BG i j s q - offsetC p i j q) :=
    (r.and k.joined).mono fun _ y => y.1.apply y.2.real
  refine ⟨k,r,z,?_,(newC hr c k).congr' ?_⟩
  · have a := (offC p hr c).neg
    rw [neg_zero] at a
    apply a.congr'
    filter_upwards [z] with q hq
    rw [hq.value];ring
  · filter_upwards [z] with q hq
    simp only [signalC,observedC,hq.value]

end MWZ.CommonOuter
