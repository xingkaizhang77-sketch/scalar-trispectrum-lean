module
public import MWZ.ExchangeSurfaceReading
public import MWZ.ExchangeCarrierE

/-! Appendix B(e). Normalize the exterior hard density with the actual
charged response. This is the fixed-shape reference of the moving
calculation, including each derivative and spatial-gradient Wick term. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open MWZ.Window MWZ.External MWZ.ExchangeCarrier MWZ.ExchangeBox MWZ.Attach MWZ.Spectrum
variable {p : Model} {P : Bool → Wave} {K : Mom} {r t u v : ℝ}
  (hp : Physical p P) (ha : p.α ≠ 0) (sh : Shape K r t u) (a : Bool)

def planeE (p : Model) (P : Bool → Wave) (v r t u : ℝ) (a : Bool) (x : ℝ) :=
  (-1/(x:ℂ))^4 * pairE p v r t u a x * conj (SoftRetarded.rescale r p.l (P (!a)) x)

lemma plane_weight (p : Model) (v r t u : ℝ) (a : Bool) :
    Bulk.Reg (fun x => (-1/(x:ℂ))^4 * pairE p v r t u a x) := by
  have m : Bulk.Reg (Attach.wave p v) := continuousOn_const.mul
    (show Bulk.Reg (Bulk.power (Δ v)) from fun x hx =>
      (power_deriv _ x hx).continuousAt.continuousWithinAt)
  exact (Triad.metric 4).mul ((continuousOn_const.mul (ccross _ _ _)).mul m)

include hp in
lemma plane_reg (hr : 0<r) : Bulk.Reg (planeE p P v r t u a) := by
  have n : Bulk.Reg (SoftRetarded.rescale r p.l (P (!a))) := continuousOn_const.mul
    ((hp.growth (!a)).1.comp (continuous_const.mul continuous_id).continuousOn
      (show MapsTo (fun x => r*x) (Iio 0) (Iio 0) from fun _ hx => mul_neg_of_pos_of_neg hr hx))
  exact (plane_weight p v r t u a).mul n.star

include sh ha in
lemma raw_weight (v : ℝ) {x : ℝ} (hx : x<0) :
    Attach.norm p * ((∑ s : Bool, pairBase p K s a x) * pref p) * Attach.wave p v x =
      pairE p v r t u a x := by
  have n := ofReal_ne_zero.mpr ha
  have m := ofReal_ne_zero.mpr p.scale_pos.ne'
  have w (s : Bool) : pairBase p K s a x =
      2 * (I*MWZ.sign a) * ((1-(p.c:ℂ))/(p.Λ:ℂ)^2) *
      (fac s (K 0) (K 1) x * Window.external (K 0) (!s) a x * Window.external (K 1) (!s) a x) := by
    simp only [pairBase,ins,Window.factor]
    ring
  simp only [Fintype.sum_bool,w,Attach.derivative sh _ a hx,pairE,Attach.norm,pref,ite_true,
    Bool.false_eq_true,ite_false,d,ofReal_sub,ofReal_one,Bulk.quartic,Bulk.cross,InIn.contraction]
  field_simp
  ring

include sh hp ha
lemma weighted_E (v e : ℝ) {x : ℝ} (hx : x<0) :
    InIn.damping e (-x) * planeE p P v r t u a x =
      Attach.norm p * (eWeight p P a K e x * Attach.wave p v x) := by
  have h₀ : 0<mag (K 0) := sh.T.symm ▸ sh.pt
  have h₁ : 0<mag (K 1) := sh.U.symm ▸ sh.pu
  have h₂ : 0<mag (K 2) := sh.R.symm ▸ sh.pr
  have cp : conj (pref p) = pref p := by simp [pref]
  rw [planeE,← raw_weight ha sh a v hx,ExchangeCarrier.density hp a h₀ h₁ h₂ e hx,
    (line_limit hp h₂ a hx).2,sh.R,map_mul,cp]
  ring

lemma reference_E {X : ℝ → Mom} (m : PhysicalPath X K) {A : ℂ}
    (tend : Tendsto (coefficient p (origin (eWeight p P a K)) v 0) pos0 (𝓝 A)) :
    SK.Reads (fun w => ∫ x in w.a..w.b, planeE p P v r t u a x) (Attach.norm p * A) := by
  have e (s : ℝ) : (fun x => InIn.damping s (-x) * planeE p P v r t u a x)
      =ᵐ[volume.restrict (Iio (0:ℝ))] (fun x => Attach.norm p * (eWeight p P a K s x * Attach.wave p v x)) :=
    (ae_restrict_mem measurableSet_Iio).mono (fun _ h => weighted_E hp ha sh a v s h)
  apply ordinary (plane_reg hp a sh.pr)
  · intro d hd
    exact (((physicalE hp ha a sh m).ref d hd).2.1 v |>.const_mul _).congr (e d).symm
  apply (tend.const_mul (Attach.norm p)).congr
  intro d
  rw [integral_congr_ae (e d),integral_const_mul]
  rfl

end MWZ.ExchangeSurface
