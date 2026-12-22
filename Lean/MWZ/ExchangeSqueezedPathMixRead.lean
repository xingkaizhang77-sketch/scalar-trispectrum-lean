module
public import MWZ.ExchangeSqueezedPathMix
public import MWZ.ExchangeCarrierPhysical
public import MWZ.ExchangeAbelReconstruct
public import MWZ.ExchangeArmPair

/-! Abel limits of both hard-leg placements and both SK branches
at fixed soft momentum, followed by the two frequency samples. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
open MWZ.ExchangeAbel MWZ.ExchangeArm
open MWZ.ExchangeCarrier

def partU (p : Model) (B : ℂ) (i j s : ℝ → Vec) (a : Bool) (q e : ℝ) :=
  ∫ t in Iio (0:ℝ), surfaceU p B i j s a q e t

def integratedU (p : Model) (B : ℂ) (i j s : ℝ → Vec) (q e : ℝ) :=
  partU p B i j s false q e + partU p B i j s true q e +
  (partU p B j i s false q e + partU p B j i s true q e)

def mixValue (p : Model) (R v : ℝ) :=
  (Clock.M (Attach.d p) (ix p.l) (Δ v) + Clock.N (Attach.d p) (ix p.l) (Δ v) (Attach.bg p)) *
    directValue p R v

def fixedSum (p : Model) (P : Bool → Wave) (R v e : ℝ) :=
  let k (a : Bool) := coefficient p (origin (fixedU p P R a)) v 0 e
  k false + k true + (k false + k true)

variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {i j s : ℝ → Vec} {R v : ℝ}
  (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R)
  (c : Moving R i j s) (hv : v^2=p.m^2)

include hp ha hR c in
lemma mixed_result (a : Bool) :
    ExchangeCarrier.Result p P a (actualU p P i j a) (fixedU p P R a) := by
  apply ExchangeCarrier.actual hp ha a hR c.scale c.swap.scale
  have d := continuous_ofReal.continuousAt.tendsto.comp c.scale
  have y := continuous_ofReal.continuousAt.tendsto.comp c.swap.scale
  have m := ((hasDerivAt_id' (R:ℂ)).cpow_const (c := -3+ix p.l)
    (ofReal_mem_slitPlane.mpr hR)).continuousAt.tendsto.comp y
  exact (((d.pow 2).const_mul _).mul (ExchangeLate.normMoves hR c.scale)).mul
    (continuous_conj.continuousAt.tendsto.comp m)

include h hp ha hR c hv in
lemma partU_verified (a : Bool) :
    ∃ A, Tendsto (coefficient p (origin (fixedU p P R a)) v 0) pos0 (𝓝 A) ∧
      Terminal (partU p (f 0) i j s a) v A := by
  obtain ⟨A,t,u,w⟩ := (mixed_result hp ha hR c a).terminal v hv
  have l : ∀ᶠ q in pos0, unexpanded p a (actualU p P i j a) q = partU p (f 0) i j s a q := by
    filter_upwards [self_mem_nhdsWithin,c.scale.eventually (lt_mem_nhds hR),
      c.swap.scale.eventually (lt_mem_nhds hR)] with q hq hi hj
    funext e
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    exact (surface_eq h hp ha c a hq e hx hi hj).symm
  refine ⟨A,t,(l.and u).mono (fun _ k => by rw [← k.1]; exact k.2),w.congr' ?_⟩
  filter_upwards [l,(shrink (show 0<dilation v from Real.exp_pos _)).eventually l] with q r s
  rw [Triad.sample,Triad.sample,r,s]

include h hp ha hR c hv in
theorem pair_reduction :
    ∃ A : ℂ, Tendsto (fixedSum p P R v) pos0 (𝓝 A) ∧ Terminal (integratedU p (f 0) i j s) v A := by
  obtain ⟨_,l,r⟩ := partU_verified h hp ha hR c hv false
  obtain ⟨_,m,s⟩ := partU_verified h hp ha hR c hv true
  obtain ⟨_,n,t⟩ := partU_verified h hp ha hR c.swap hv false
  obtain ⟨_,o,u⟩ := partU_verified h hp ha hR c.swap hv true
  exact ⟨_,(l.add m).add (n.add o),(r.add s).add (t.add u)⟩

end MWZ.ExchangeSqueezed
