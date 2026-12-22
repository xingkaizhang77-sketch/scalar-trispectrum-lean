module
public import MWZ.GeneralUniform
public import MWZ.GeneralPrescription
public import MWZ.GeneralOrderMoving
public import MWZ.GeneralFourth
public import MWZ.GeneralPhysical
public import MWZ.GeneralBRegular
public import MWZ.GeneralRotationWick
public import MWZ.GeneralPairSelection
public import MWZ.GeneralThird
public import MWZ.GeneralCUniform
public import MWZ.GeneralBEndpoints

/-! Finite parameters first, then joint scaling. The input path for A
contains only the conservation law, its soft coordinate, and the two
positive limiting hard pair energies. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Moving (Block)

variable (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)

structure Verified : Prop where
  paths : Inputs D p g pot
  projected : ∀ X, Path D.k D.t X → PairSelection X ∧
    ∀ᶠ s in pos0, Recovery p (X s) s
  protocol : ∀ X, Path D.k D.t X → ∀ᶠ s in pos0, Protocol.Same p (X s) s
  allHardBands : Uniform p
  orderedLimit : ∀ X, Path D.k D.t X → GeneralOrder.Reference p X (Probe.Geometry.quad D.k D.t 0)
  movingReference : ∀ X, Path D.k D.t X → GeneralOrder.MovingReference p X (Probe.Geometry.quad D.k D.t 0)
  units : (ExchangeSingle.prefactor D p:ℂ) * SK.Triangle.norm (D.x/ExchangeSingle.total D)
    (D.y/ExchangeSingle.total D) (D.z/ExchangeSingle.total D) * Attach.norm p / External.pref p =
      2 / (ExchangeSingle.total D:ℂ)^9 ∧
    ExchangeGradient.amplitude p * ((p.Λ:ℂ)^2/(I*p.α)) / External.pref p = 1
  physicalB : ∀ X, GeneralB.Dimensional D X → GeneralB.PhysicalResult D p X
  cyclic : ∀ X s, GeneralB.Path D X s → ∀ᶠ q in pos0, ∀ w : Cutoffs,
    orders (Selection.selected Selection.fourth Link.full) w p p.BG
      (withSoft (GeneralB.keep X q) (s q)) =
      Window.integrals GeneralB.cyclicLedger w p (Attach.route (GeneralB.frame X s q) q)
  single : ∀ X s, GeneralB.Path D X s → GeneralB.Fourth X s ∧
    (∀ᶠ q in pos0, WickEquivalent (Attach.route (GeneralB.frame X s q) q)
      (withSoft (GeneralB.keep X q) (s q))) ∧ GeneralB.Signal D p (GeneralB.frame X s) ∧
    ∀ K, Central.route D K → Tendsto
      (fun q => ExchangeSingle.observable D p p.BG (GeneralB.frame X s) q -
        q^(3/2:ℝ) * (Central.B (setR D (ExchangeSingle.total D*q)) p K).re) pos0 (𝓝 0)
  endsB : ∀ X s, GeneralB.Path D X s → ∀ᶠ q in pos0, GeneralB.EndsAt p (GeneralB.frame X s q) q
  hardBandC : GeneralC.Uniform p
  squeezed : ∀ (R : ℝ) (i j s : ℝ → Vec), 0<R → ExchangeSqueezed.Moving R i j s →
    Third i j s ∧ ExchangeGradient.Combined p p.BG i j s
      (ExchangeSqueezed.integratedU p p.BG i j s) R ∧
    Tendsto (fun q => ExchangeGradient.sumC p p.BG i j s (ExchangeSqueezed.integratedU p p.BG i j s) q -
      ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag (i q)) (mag (j q)) q))
      pos0 (𝓝 0)

theorem verify (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) : Verified D p g pot := by
  have t := bridge D p g pot hg ha hl
  obtain ⟨_,_,h0,hbg,_⟩ := t.built.tree.background
  refine ⟨t,fun X u => ⟨u.pair_selection,recovery D.hk D.ht u (t.anyCollapsed X u)⟩,
    fun X u => Protocol.path D.hk D.ht u (t.anyCollapsed X u),
    uniform h0 hbg ha hl,fun _ h => GeneralOrder.reference p D.hk D.ht h,
    fun _ h => GeneralOrder.moving p D.hk D.ht h,
    ⟨GeneralScale.B_norm D p ha,GeneralScale.C_norm p ha⟩,fun _ h => GeneralB.measured t h,?_,?_,
    fun _ _ h => GeneralB.endpoints t ha hl h,GeneralC.uniform t,
    fun R i j s h v =>
      let c := t.built.squeezedRead R i j s h v
      ⟨third_path h v,c,GeneralC.varying h v c⟩⟩
  · intro X s h
    filter_upwards [h.cyclic h0,h.soft,self_mem_nhdsWithin] with q a b c w
    have z := h.frames.wick (mem_Ioi.mp c)
    rw [GeneralB.axis,ite_eq_left b] at z
    rw [← hbg]
    exact (a w).trans (z.integrals _ _ _).symm
  intro X s h
  have u := GeneralB.signal t h
  refine ⟨h.fourth_path,?_,u,?_⟩
  · filter_upwards [h.soft,self_mem_nhdsWithin] with q a b
    have z := h.frames.wick (mem_Ioi.mp b)
    rw [GeneralB.axis,ite_eq_left a] at z
    exact z
  · intro K k
    apply u.finite.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    have pos : 0<ExchangeSingle.total D*q :=
      mul_pos (add_pos (add_pos D.hx D.hy) D.hz) (mem_Ioi.mp hq)
    let T := setR D (ExchangeSingle.total D*q)
    have k' : Central.route T K := by simpa only [T,setR,dite_eq_left pos,Central.route] using k
    rw [((Exchange.verify T p g pot hg ha hl).tree.finite K k' 0).2.1,ofReal_re]
    simp only [Central.EqB,T,setR,dite_eq_left pos,ExchangeSingle.target]

/-- A single parameter family supplies all three asymptotic expansions.
Each of its path comparisons is with Central.A/B/C itself. -/
theorem main (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l) :
    Verified D p g pot ∧
    (∀ n : ℝ, 0<n → Verified D (Central.scale p n) g pot) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  have t (n : ℝ) (hn : 0<n) : Verified D (Central.scale p n) g pot := by
    apply verify D _ g pot hg
    · simpa only [Central.scale,dite_eq_left hn] using ha
    · simpa only [Central.scale,dite_eq_left hn] using mul_pos hn hl
  exact ⟨verify D p g pot hg ha hl,t,fun h K k j =>
    Central.asymptotic D p ha h K j (fun n hn => (t n hn).paths.built.tree.finite K k j)⟩

end MWZ.General
