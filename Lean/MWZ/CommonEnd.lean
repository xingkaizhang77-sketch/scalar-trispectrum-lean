module
public import MWZ.CommonRayTotal
public import MWZ.CommonSurface
public import MWZ.CommonBCWick
public import MWZ.CommonABDFinal
public import MWZ.CommonABDGeneric
/-! Keep the same real b in all inner lines and at the upper limit of the
outer integral. Compare the four real orders with the actual two BD rays.
The readout on the contour is evaluated independently of the real readout. -/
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

def observe (G : Orders.Field) := limUnder pos0 fun θ => limUnder future (Orders.past (G θ))

def singleBD (D : Central.Data) (p : Model) (Z : ℝ → Mom) (q : ℝ) :=
  ExchangeSingle.prefactor D p * (tone p.l q * observe (rayFourth D p (Z q) q)).re

def thirdBD (p : Model) (i j s : ℝ → Vec) (q : ℝ) :=
  let V := tone p.l q * (ExchangeGradient.amplitude p * observe (rayC p i j s q))
  V + conj V

structure Fourth (D : Central.Data) (p : Model) (Z : ℝ → Mom) : Prop where
  real : FourthSurface D p Z
  wick : ∀ᶠ q in pos0, WickB p p.BG (Z q) q ∧ WickB p p.BG (cycle (Z q)) q ∧
    WickB p p.BG (cycle (cycle (Z q))) q
  correction : ∀ᶠ q in pos0, Loss (realB D p (Z q) q) (fourth D p (Z q) q) (offsetB D p Z q)
  fixed : ∀ᶠ q in pos0, Joint (fourth D p (Z q) q) (rayFourth D p (Z q) q)
    (valB D p Z q - offsetB D p Z q)
  target : ∀ K, Central.route D K → Tendsto (fun q => singleBD D p Z q - q^(3/2:ℝ) *
    (Central.B (General.setR D (total D*q)) p K).re) pos0 (𝓝 0)

structure Third (p : Model) (R : ℝ) (i j s : ℝ → Vec) : Prop where
  real : ThirdSurface p R i j s
  wick : ∀ᶠ q in pos0, WickC p p.BG i j s q ∧ WickC p p.BG j i s q
  correction : ∀ᶠ q in pos0, Loss (Orders.C.totalAt p p.BG i j s q) (atC p i j s q) (offsetC p i j q)
  fixed : ∀ᶠ q in pos0, Joint (atC p i j s q) (rayC p i j s q)
    (valC p p.BG i j s q - offsetC p i j q)
  target : Tendsto (fun q => thirdBD p i j s q -
    ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag (i q)) (mag (j q)) q))
    pos0 (𝓝 0)

theorem coincide {F G : Orders.Field} {v : ℂ} (h : Joint F G v) :
    reading F = observe G := (Read.value h.real.pastFirst).trans h.val.limUnder_eq.symm

variable {D : Central.Data} {p : Model} {g : Action.Grad} {pot : Wave}
    (v : CommonSurface.Verified D p g pot) (ha : p.α≠0) (hl : 0<p.l)

include v ha hl
theorem single {X : ℝ → Mom} {s : ℝ → Vec} (m : GeneralB.Path D X s) :
    Fourth D p (frame X s) := by
  let Z := frame X s
  have w := v.single X s m
  have a := v.layered.orders.general.paths
  obtain ⟨_,_,h,bg,_⟩ := a.built.tree.background
  obtain ⟨_,hp⟩ := External.produce p hl
  have d : ∀ᶠ q in pos0, Loss (realB D p (Z q) q) (fourth D p (Z q) q) (offsetB D p Z q) := by
    filter_upwards [opened m,self_mem_nhdsWithin] with q l hq
    have t := combine4 h hp ha hq l.1 l.2.1 l.2.2 (D.x/total D) (D.y/total D) (D.z/total D)
    rw [bg] at t
    exact t
  have f : ∀ᶠ q in pos0, Joint (fourth D p (Z q) q) (rayFourth D p (Z q) q)
      (valB D p Z q - offsetB D p Z q) := by
    filter_upwards [opened m,self_mem_nhdsWithin,d,w.original.joined] with q l hq c b
    exact of_rel (curveB h hp ha hq l.1 l.2.1 l.2.2 _ _ _) (c.use b.real)
  refine ⟨w,wickB a ha hl m,d,f,fun K k => (w.target K k).congr' ?_⟩
  filter_upwards [f] with q b
  unfold signalB singleBD
  rw [coincide b]

theorem third {i j s : ℝ → Vec} {R : ℝ} (hr : 0<R) (c : Moving R i j s) :
    Third p R i j s := by
  have w := v.squeezed R i j s hr c
  obtain ⟨_,_,h,bg,_⟩ := v.layered.orders.general.paths.built.tree.background
  obtain ⟨_,hp⟩ := External.produce p hl
  have t := wickC h hp ha hr c
  rw [bg] at t
  have l := c.scale.eventually (lt_mem_nhds hr)
  have r := c.swap.scale.eventually (lt_mem_nhds hr)
  have d : ∀ᶠ q in pos0, Loss (Orders.C.totalAt p p.BG i j s q) (atC p i j s q) (offsetC p i j q) := by
    filter_upwards [self_mem_nhdsWithin,l,r] with q hq hi hj
    have y := combine3 h hp ha c hq hi hj
    rw [bg] at y
    exact y
  have jn : ∀ᶠ q in pos0, Joint (atC p i j s q) (rayC p i j s q)
      (valC p p.BG i j s q - offsetC p i j q) := by
    filter_upwards [self_mem_nhdsWithin,l,r,d,w.original.joined] with q hq hi hj k u
    exact of_rel (curveC h hp ha c hq hi hj) (k.use u.real)
  refine ⟨w,t,d,jn,w.target.congr' ?_⟩
  filter_upwards [jn] with q b
  unfold signalC thirdBD
  rw [coincide b]

end MWZ.CommonEnd
