module
public import MWZ.MoveData
import all Clock.Reading
/-! The exact scalar product correction is integrable at late time.
Keep the momentum square outside the reading. -/
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Moving
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed

def momentValue (t z : ℂ) := z^(-t)*Gamma t
def momentCut (t z : ℂ) (w : Cutoffs) :=
  ∫ x in -w.b..-w.a, InIn.M t z x

theorem moment_read {t z : ℂ} (ht : 0 < t.re) (hr : z.re=0) (hi : z.im ≠ 0) :
    Reads (momentCut t z) (momentValue t z) := by
  have d : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have h1 : 0 < (t+1).re := by rw [add_re,one_re]; linarith
  have m := (abelTerm_eval ht hr hi).add ((abelTerm_eval h1 hr hi).scalar d)
  rw [zero_mul,add_zero] at m
  refine ⟨primitive_regular _ _ (fun _ => rfl) (Mcont _ _),m.congr ?_⟩
  intro e a ha hs
  symm
  trans InIn.average e a (fun b => ∫ x in a..b, InIn.M t z x)
  · apply average_ext e a ha hs
    intro b hb
    rw [sampleAt,dite_eq_left ⟨ha,hb⟩,momentCut]
    simp only [neg_neg]
  have im (y : ℂ) : IntervalIntegrable (InIn.M y (tilt z e)) volume a a⁻¹ :=
    ((Mcont y _).mono (fun _ hx => pos ha hs hx)).intervalIntegrable
  rw [average_integral _ _ _ ha hs (Mcont _ _),abelTerm,abelTerm,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (im _) ((im _).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [succM _ _ _ (pos ha hs hx)]
  simp only [damping,InIn.M,tilt,
    show -(((e:ℂ)+z)*x) = -(e:ℂ)*x+ -(z*x) by ring,Complex.exp_add]
  ring

def higher (w : ℝ) (z : ℂ) :=
  momentValue (s w+2) z + z*momentValue (s w+2+1) z +
  (z^2/4)*momentValue (s w+2+1+1) z

def extra (w : ℝ) (z : ℂ) (c : Cutoffs) :=
  ∫ x in -c.b..-c.a, InIn.vertex w leg z x * (x:ℂ)^2

theorem extra_read (w : ℝ) {z : ℂ} (hr : z.re=0) (hi : z.im ≠ 0) :
    Reads (extra w z) (higher w z) := by
  have m := ((moment_read (t := s w+2) (by norm_num [s,ix]) hr hi).add
    ((moment_read (t := s w+2+1) (by norm_num [s,ix]) hr hi).scale z)).add
    ((moment_read (t := s w+2+1+1) (by norm_num [s,ix]) hr hi).scale (z^2/4))
  apply reads_window m
  intro c _
  have xp {t : ℝ} (h : t ∈ uIcc (-c.b) (-c.a)) : 0 < t :=
    (lt_min (neg_pos.mpr c.hb) (neg_pos.mpr c.ha)).trans_le h.1
  have i (y : ℂ) : IntervalIntegrable (InIn.M y z) volume (-c.b) (-c.a) :=
    ((Mcont _ _).mono fun _ h => xp h).intervalIntegrable
  simp only [extra,Pi.add_apply,Pi.smul_apply,smul_eq_mul,momentCut]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i _) ((i _).const_mul _),
    ← intervalIntegral.integral_add ((i _).add ((i _).const_mul _)) ((i _).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [show s w+2=s w+1+1 by ring,succM _ _ _ (xp hx),InIn.vertex,leg]
  ring

variable (p : Model) (i j : Vec) (q a : Bool) (v : ℝ)
def spatialValue (k : ℝ) (q a : Bool) (v : ℝ) :=
  let E := Split.endpoint p q v
  phase a * E.v/2 * extNorm k^2 * higher E.w (phase a*(2*(k:ℂ)))

theorem read_spatial (hj : 0 < mag j) :
    Reads (restore p i j q a v) ((mag (i+j):ℂ)^2 * spatialValue p (mag j) q a v) := by
  let k := mag j
  let E := Split.endpoint p q v
  obtain ⟨_,_,_,re,im⟩ := Ray.direction (iphase a) 0
  have z := (extra_read E.w (z := phase a*(2*(k:ℂ))) (by simp [re]) (by simp [im,k,hj.ne'])).scale
    ((mag (i+j):ℂ)^2 * (phase a * E.v/2 * extNorm k^2))
  unfold spatialValue
  rw [← mul_assoc]
  apply reads_window z
  intro c _
  simp only [restore,Pi.smul_apply,smul_eq_mul,extra]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  conv_lhs => rw [← neg_neg c.a, ← neg_neg c.b, ← intervalIntegral.integral_comp_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  have xp : 0 < x := lt_of_lt_of_le (lt_min (neg_pos.mpr c.hb) (neg_pos.mpr c.ha)) hx.1
  have hx' := Ray.power_eq (freq p q) v (neg_neg_of_pos xp)
  rw [neg_neg] at hx'
  have e : exp (-(phase a * (2*(k:ℂ)) * x)) =
      exp (-I*k*Dyson.branchSign a*↑(-x:ℝ))^2 := by
    rw [sq,← Complex.exp_add]
    congr 1
    cases a <;> simp [phase,MWZ.sign,Dyson.branchSign] <;> ring
  have h : Dyson.branchSign a = - MWZ.sign a := by cases a <;> simp [Dyson.branchSign,MWZ.sign]
  simp only [Split.correction,InIn.vertex,InIn.M,leg,Dyson.leg,Bulk.external,light,plane]
  rw [hx',e]
  simp only [h,phase,k,E,Split.endpoint,ofReal_neg]
  ring
end MWZ.Moving
