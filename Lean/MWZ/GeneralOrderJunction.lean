module
public import MWZ.GeneralOrderEntry
/-! Continuous dependence of the closing value and its derivative on the
individual hard magnitude. Use both contour terms at junction. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving
open MWZ.Spectrum

variable (w : Cutoffs) (p : Model) (q y : Bool) (v : ℝ)

def sourceMode (b : Bool) (r : ℝ) : Wave :=
  if b then fun x => I * conj (mode p r x) else mode p r

def endpointInt (b : Bool) (r : ℝ) :=
  ∫ x in w.a..w.b, InIn.density (sourceMode p b r) (Split.source p r q y b) x

def turnVal (r : ℝ) (U : ℂ) :=
  U * endpointInt w p q y true r - (I*conj U) * endpointInt w p q y false r

def traceAt (r : ℝ) :=
  let U := (Dyson.leg r false)
  let G := turnVal w p q y r (mode p r w.b)
  let V := turnVal w p q y r (BD.Schlafli.dmode r p.m w.b)
  (G*(Δ v*1/(w.b:ℂ)*U.f w.b+1*U.v w.b)-V*1*U.f w.b)/(w.b:ℂ)^2 +
    if y then srcCoef p q y / 2 * ((-1/(w.b:ℂ))^3 *
        Bulk.power (ix (freq p q)) w.b * (U.f w.b*U.f w.b)) else 0

lemma trace_value {j : Vec} (hj : 0<mag j) :
    trace w p j q y v = traceAt w p q y v (mag j) := by
  have h := Bulk.glue (w.window 0 p.m) (vacuumAt p hj).kernel _ _
    (regular p (mag j) q y true) (regular p (mag j) q y false)
  have f : (hard w p hj q y false).f w.b =
      turnVal w p q y (mag j) (mode p (mag j) w.b) := h.2.1.trans h.1
  have d : (hard w p hj q y false).v w.b =
      turnVal w p q y (mag j) (BD.Schlafli.dmode (mag j) p.m w.b) := h.2.2.2.trans h.2.2.1
  simp only [trace,traceAt,Clock.flux,dite_eq_left hj,Pi.mul_apply,f,d]

lemma source_reg (b : Bool) :
    ContinuousOn (fun z : ℝ × ℝ => Split.source p z.1 q y b z.2) (Ioi 0 ×ˢ Iio 0) := by
  have r : ContinuousOn (fun z : ℝ × ℝ => Bulk.power (ix (freq p q)) z.2)
      (Ioi 0 ×ˢ Iio 0) :=
    (show ContinuousOn (Bulk.power (ix (freq p q))) (Iio 0) from
      fun _ h => (power_deriv _ _ h).continuousAt.continuousWithinAt).comp
        continuous_snd.continuousOn fun _ h => h.2
  have t : Continuous (fun z : ℝ × ℝ => -(z.2:ℂ)) :=
    (continuous_ofReal.comp continuous_snd).neg
  unfold Split.source
  cases y
  · exact (r.mul (leg_reg false b)).const_smul _
  · exact (r.mul (t.continuousOn.mul (leg_reg true b))).const_smul _

lemma integrand_reg (b : Bool) :
    ContinuousOn (fun z : ℝ × ℝ => InIn.density (sourceMode p b z.1)
      (Split.source p z.1 q y b) z.2) (Ioi 0 ×ˢ Icc w.a w.b) := by
  have m : ContinuousOn (fun z : ℝ × ℝ => sourceMode p b z.1 z.2) (Ioi 0 ×ˢ Iio 0) := by
    cases b
    · exact mode_reg p
    · exact continuousOn_const.mul (mode_reg p).star
  apply ContinuousOn.mono (s := Ioi 0 ×ˢ Iio 0)
  · exact (m.mul (source_reg p q y b)).div ((continuous_ofReal.comp continuous_snd).pow 4).continuousOn
      fun _ hz => pow_ne_zero _ (ofReal_ne_zero.mpr (show _ < (0:ℝ) from hz.2).ne)
  · exact fun _ hz => ⟨hz.1,hz.2.2.trans_lt w.hb⟩

variable {r : ℝ → ℝ} {R : ℝ} (hR : 0<R) (dr : Tendsto r pos0 (𝓝 R))
include hR dr

lemma junction_int (hw : w.a ≤ w.b) (b : Bool) :
    Tendsto (fun s => endpointInt w p q y b (r s)) pos0
      (𝓝 (endpointInt w p q y b R)) :=
  (Vary.compact isCompact_Icc hR dr
    (fun r => InIn.density (sourceMode p b r) (Split.source p r q y b))
    (integrand_reg w p q y b)).int (w:=w) hw

lemma dmode_limit :
    Tendsto (fun s => BD.Schlafli.dmode (r s) p.m w.b) pos0
      (𝓝 (BD.Schlafli.dmode R p.m w.b)) := by
  obtain ⟨a,b⟩ := BD.Schlafli.edge_equation p.m (Action.mu_pos p.principal).ne'
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) w.hb)
  have t := dr.neg.mul_const w.b
  exact ((((a.continuousAt.tendsto.comp t).const_mul ((3:ℂ)/2)).div_const _).add
    ((b.continuousAt.tendsto.comp t).mul
      ((continuous_ofReal.continuousAt.tendsto.comp dr).neg.const_mul _))).const_mul _

lemma eval_at (f : ℝ → Wave)
    (hf : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) (Ioi 0 ×ˢ Iio 0)) :
    Tendsto (fun s => f (r s) w.b) pos0 (𝓝 (f R w.b)) := by
  refine (hf (R,w.b) ⟨hR,w.hb⟩).tendsto.comp
    (show Tendsto (fun s => (r s,w.b)) pos0 _ from ?_)
  exact tendsto_nhdsWithin_iff.mpr ⟨dr.prodMk_nhds tendsto_const_nhds,
    (dr.eventually (lt_mem_nhds hR)).mono fun _ e => ⟨e,w.hb⟩⟩

lemma turn_limit (hw : w.a ≤ w.b) {F : ℝ → ℂ} {A : ℂ} (u : Tendsto F pos0 (𝓝 A)) :
    Tendsto (fun s => turnVal w p q y (r s) (F s)) pos0 (𝓝 (turnVal w p q y R A)) :=
  (u.mul (junction_int w p q y hR dr hw true)).sub
    (((u.star).const_mul I).mul (junction_int w p q y hR dr hw false))

lemma trace_limit (hw : w.a ≤ w.b) :
    Tendsto (fun s => traceAt w p q y v (r s)) pos0 (𝓝 (traceAt w p q y v R)) := by
  have F := eval_at w hR dr (leg false false) (leg_reg false false)
  have G := eval_at w hR dr (leg true false) (leg_reg true false)
  have T := turn_limit w p q y hR dr hw (eval_at w hR dr _ (mode_reg p))
  have V := turn_limit w p q y hR dr hw (dmode_limit w p hR dr)
  have h := (((T.mul ((F.const_mul (Δ v*1/(w.b:ℂ))).add (G.const_mul 1))).sub
    ((V.mul_const 1).mul F)).div_const ((w.b:ℂ)^2))
  cases y
  · exact h.add_const 0
  · exact h.add (((F.mul F).const_mul ((-1/(w.b:ℂ))^3 *
      Bulk.power (ix (freq p q)) w.b)).const_mul (srcCoef p q true / 2))

end MWZ.GeneralOrder
