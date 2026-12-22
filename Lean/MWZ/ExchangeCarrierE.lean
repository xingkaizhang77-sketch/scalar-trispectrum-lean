module
public import MWZ.ExchangeCarrierPath
/-! In graph (e) neither the time nor the space derivative is
discarded.  Their sum contains three polynomial weights on the same
physical mixed response. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCarrier
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeBox

variable {p : Model} {P : Bool → Wave} {K : Mom} {X : ℝ → Mom} {r t u : ℝ}

def commonE (p : Model) (a : Bool) (K : Mom) :=
  -2 * (I * MWZ.sign a) * ((1-(p.c:ℂ))/(p.Λ:ℂ)^2) *
    extNorm (mag (K 0)) * extNorm (mag (K 1)) * scaleMix p (mag (K 2))

def polyE (a : Bool) (K : Mom) : ℕ → ℂ
  | 0 => scalar (K 0) (K 1)
  | 1 => scalar (K 0) (K 1) * (I * (mag (K 0):ℂ) * Dyson.branchSign a +
                               I * (mag (K 1):ℂ) * Dyson.branchSign a)
  | _ => (mag (K 0):ℂ)^2 * (mag (K 1):ℂ)^2 +
    scalar (K 0) (K 1) * (I * (mag (K 0):ℂ) * Dyson.branchSign a) *
      (I * (mag (K 1):ℂ) * Dyson.branchSign a)

def pieceE (p : Model) (P : Bool → Wave) (a : Bool) (K : Mom) (j : ℕ) : Wave :=
  feed (fun _ => mag (K 0)+mag (K 1)) (fun _ => mag (K 2))
    (fun _ => commonE p a K * polyE a K j) a j (fun t => conj (P (!a) t)) 0

def mixedE (p : Model) (P : Bool → Wave) (a : Bool) (K : Mom) : Wave :=
  pieceE p P a K 0 + pieceE p P a K 1 + pieceE p P a K 2

lemma common_moves (p : Model) (a : Bool) (h : Attach.Shape K r t u) :
    ContinuousAt (commonE p a) K := by
  have v (n : ℕ) : Continuous (fun K : Mom => mag (K n)) := vector_cont.comp (continuous_apply _)
  have z₀ : (mag (K 0):ℂ) ≠ 0 := ofReal_ne_zero.mpr (h.T.symm ▸ h.pt).ne'
  have z₁ : (mag (K 1):ℂ) ≠ 0 := ofReal_ne_zero.mpr (h.U.symm ▸ h.pu).ne'
  have g : Tendsto (fun J => (mag (J 2):ℂ)) (𝓝 K) (𝓝 ↑(mag (K 2))) :=
    (continuous_ofReal.comp (v 2)).continuousAt.tendsto
  have m := ((hasDerivAt_id' (mag (K 2):ℂ)).cpow_const (c := -3+ix p.l)
      (ofReal_mem_slitPlane.mpr (h.R.symm ▸ h.pr))).continuousAt.tendsto.comp g
  have s : ContinuousAt (fun J => scaleMix p (mag (J 2))) K :=
    continuous_star.continuousAt.tendsto.comp (m.const_mul (pref p))
  unfold commonE extNorm
  refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_) s
  · exact continuousAt_const.div (continuousAt_const.mul
      ((continuous_ofReal.comp (v 0)).continuousAt.pow 3))
      (mul_ne_zero (by norm_num) (pow_ne_zero _ z₀))
  exact continuousAt_const.div (continuousAt_const.mul
    ((continuous_ofReal.comp (v 1)).continuousAt.pow 3))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ z₁))

lemma poly_moves (a : Bool) (n : ℕ) : Continuous (fun K => polyE a K n) := by
  match n with
  | 0 | 1 | _+2 => simp only [polyE,mag,scalar]; fun_prop

theorem mixed_reaches (hp : Physical p P) (ha : p.α≠0) (a : Bool)
    (h : Attach.Shape K r t u) (m : PhysicalPath X K) :
    Reaches p P a (fun q => mixedE p P a (X q)) (mixedE p P a K) := by
  have v (n : ℕ) := vector_cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mp m.1 n)
  have l : 0 < mag (K 0) + mag (K 1) := by rw [h.T,h.U]; exact add_pos h.pt h.pu
  have j (n : ℕ) (hn : n≤2) :
      Reaches p P a (fun q => pieceE p P a (X q) n) (pieceE p P a K n) :=
    reaches hp ha a hn l (show 0<mag (K 2) by rw [h.R]; exact h.pr)
      (r:=fun q => mag (X q 0)+mag (X q 1)) (y:=fun q => mag (X q 2))
      (N:=fun q => commonE p a (X q) * polyE a (X q) n)
      ((v 0).add (v 1)) (v 2) (((common_moves p a h).mul (poly_moves a n).continuousAt).tendsto.comp m.1)
  exact ((j 0 (by decide)).sum (j 1 (by decide))).sum (j 2 le_rfl)

def eWeight (p : Model) (P : Bool → Wave) (a : Bool) (K : Mom) : ℝ → Wave :=
  fromCurrent (fun _ => mixedE p P a K) 0

set_option maxHeartbeats 1500000 in
lemma density (hp : Physical p P) (a : Bool) (ht : 0<mag (K 0)) (hu : 0<mag (K 1))
    (hr : 0<mag (K 2)) (e : ℝ) {x : ℝ} (hx : x<0) :
    eWeight p P a K e x = InIn.damping e (-x) * (∑ s : Bool, pairBase p K s a x) *
      rawLimit p (K 2) a x / (x:ℂ)^4 := by
  have z : exp (speed a*↑(mag (K 0)+mag (K 1))*x) =
      exp (-I*mag (K 0)*Dyson.branchSign a*x) * exp (-I*mag (K 1)*Dyson.branchSign a*x) := by
    rw [← exp_add,speed,ofReal_add];congr 1; ring
  rw [raw_eq hp hr a hx]
  simp only [eWeight,fromCurrent,mixedE,Pi.add_apply,pieceE,feed,z,polyE,commonE,
    Fintype.sum_bool,pairBase,ins,Window.factor,fac,Bool.not_false,Bool.not_true,
    ite_true,Bool.false_eq_true,ite_false,Attach.slope _ ht _ hx,Attach.slope _ hu _ hx,
    Attach.light _ ht,Attach.light _ hu,Dyson.leg,Bulk.external,Bulk.light,plane]
  have k := ofReal_ne_zero.mpr hx.ne
  field_simp
  ring

theorem physicalE (hp : Physical p P) (ha : p.α≠0) (a : Bool)
    (h : Attach.Shape K r t u) (m : PhysicalPath X K) :
    Result p P a (fun q => eWeight p P a (X q)) (eWeight p P a K) :=
  (mixed_reaches hp ha a h m).read hp ha

end MWZ.ExchangeCarrier
