module
public import MWZ.ExchangeCarrierFeed
public import MWZ.ExchangeChargedResidue
/-! The actual hard mixing solved at fixed momentum acts as a source
for the remaining internal line of the twice-mixed graph. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCharged
open Clock.Bulk.SoftRetarded (dilation rescale)

variable {p : Model} {P : Bool → Wave} {a b : Bool} {r y : ℝ → ℝ} {N : Wave}
  {U V : ℝ → Wave} {k w f : Wave} {D : ℂ} {C : ℝ} {i : ℝ → Vec}

lemma sourceStable (hp : Physical p P) (ha : p.α≠0) (a : Bool)
    (g : Ready U V k D C) (h : Phase f) (d : Phase w)
    (hn : ∀ q, k q ^ 2 + w q ^ 2 ≠ 0) (hs : f 0 + w 0 ≠ 0) :
    Stable (ExchangeCharged.Source p P a U V f) w where
  add s t := s.plus t
  change s H := s.equal H
  rest s := ExchangeCharged.Source.of_residue hp a g h s
  basis hz hN n := (ExchangeCharged.Source.of_mono hp ha a g h d hz hn hs n).scale hN

lemma phase_twist (a : Bool) (dr : Tendsto r pos0 (𝓝 (r 0))) (dy : Tendsto y pos0 (𝓝 (y 0))) :
    Phase (twist a r y) := by
  refine ⟨fun q => ?_,(continuous_ofReal.continuousAt.tendsto.comp (dr.add dy)).const_mul _⟩
  cases a <;> simp [twist,speed,Dyson.branchSign]

lemma end_norm (dr : Tendsto r pos0 (𝓝 (r 0))) (hr : 0<r 0) :
    Tendsto (fun q => extNorm (r q)) pos0 (𝓝 (extNorm (r 0))) := by
  have j : Tendsto (fun q => (r q:ℂ)) pos0 (𝓝 (r 0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp dr
  exact tendsto_const_nhds.div ((j.pow 3).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')))

def scaleMix (p : Model) (y : ℝ) := conj (pref p * dilation y p.l)

lemma scale_mix (p : Model) (h : Tendsto y pos0 (𝓝 (y 0))) (hy : 0<y 0) :
    Tendsto (fun q => scaleMix p (y q)) pos0 (𝓝 (scaleMix p (y 0))) := by
  have j : Tendsto (fun q => (y q:ℂ)) pos0 (𝓝 (y 0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp h
  have m : Tendsto (fun q => dilation (y q) p.l) pos0 (𝓝 (dilation (y 0) p.l)) :=
    ((hasDerivAt_id' (y 0:ℂ)).cpow_const (c := -3+ix p.l) (ofReal_mem_slitPlane.mpr hy)).continuousAt.tendsto.comp j
  exact continuous_star.continuousAt.tendsto.comp (m.const_mul (pref p))

lemma raw_eq (hp : Physical p P) {i : Vec} (hi : 0<mag i) (b : Bool) {x : ℝ} (hx : x<0) :
    ExchangeBox.rawLimit p i b x = scaleMix p (mag i) * conj (P (!b) (mag i*x)) := by
  rw [(ExchangeBox.line_limit hp hi b hx).2,rescale,← mul_assoc,map_mul,scaleMix]

def inputC (p : Model) (r : ℝ → ℝ) (i : ℝ → Vec) (b : Bool) (q t : ℝ) :=
  vel (Dyson.leg (r q) b).v t * ExchangeBox.rawLimit p (i q) b t

theorem sourceC (hp : Physical p P) (ha : p.α≠0) (a b : Bool)
    (g : Ready U V k D C) (h : Phase f) (dr : Tendsto r pos0 (𝓝 (r 0))) (hr : 0<r 0)
    (hy : Scales (fun q => mag (i q)) (fun _ => 1))
    (hn : ∀ q, k q ^ 2 + twist b r (fun q => mag (i q)) q ^ 2 ≠ 0)
    (hs : f 0 + twist b r (fun q => mag (i q)) 0 ≠ 0) :
    ExchangeCharged.Source p P a U V f (inputC p r i b) := by
  let M : Wave := fun q => -(r q:ℂ)^2 * extNorm (r q) * scaleMix p (mag (i q))
  have j : Tendsto (fun q => (r q:ℂ)) pos0 (𝓝 (r 0:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp dr
  have m : Tendsto M pos0 (𝓝 (M 0)) :=
    (((j.pow 2).neg).mul (end_norm dr hr)).mul (scale_mix p hy.limits.1 (hy.pos 0))
  have s := sourceStable hp ha a g h (phase_twist b dr hy.limits.1) hn hs
  have z := s.profile hy dr hp ha (j:=2) le_rfl
  apply (z.scale m).equal
  intro q t ht
  rw [inputC,raw_eq hp (hy.pos q) b ht]
  have e : -I * r q * Dyson.branchSign b = speed b * r q := by unfold speed; ring
  simp only [M,feed,vel,Dyson.leg,Bulk.external,light,plane,e]
  ring

end MWZ.ExchangeCarrier
