module
public import MWZ.BDOrderANative
/-! Sector estimates for the actual Wick densities, their equal-length
Green reduction and the mixed moving placements with their own lengths. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderA.Native
open MWZ.LogPlane MWZ.Window MWZ.Window.Split MWZ.BDOrderBC MWZ.Spectrum
set_option maxHeartbeats 800000
variable (p : Model) {k r : ℝ} {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
  (q a : Bool) (v : ℝ)

def polynomial (k r : ℝ) (l u t : ℂ) (x : ℝ) :=
  let U := Dyson.leg k a
  let V := Dyson.leg r a
  (-1/(x:ℂ))^4 * Bulk.power (ix (Split.freq p q)) x * Bulk.power (Δ v) x *
    (Moving.phase a * (l * U.f x * V.f x + u * Bulk.cross U V t x))

lemma poly (hk : 0<k) (hr : 0<r) (l u t : ℂ) :
    Admits a (-k + -r) (polynomial p q a v k r l u t) := by
  have f := (light_f a hk).mul (light_f a hr)
  have z := (light_v a hk).mul (light_v a hr)
  have x := ((z.add (f.scale t)).tmul.tmul).scale (-u)
  have m := ((f.scale l).add x).scale (Moving.phase a)
  have b := ((clock a (ix (Split.freq p q))).lmul ((clock a (Δ v)).lmul m)).div_time 4
  apply b.congr
  intro w _
  simp only [polynomial,Bulk.cross,InIn.contraction]
  ring

include hi hj in
theorem direct_grade : Admits a (-mag i + -mag j) (directFn p i j q a v) := by
  apply (poly p q a v hi hj (plainCoef p) (gradCoef p q) (scalar i j)).congr
  intro t ht
  have h := Dyson.external_eq (fun _ => mag i) (i := 0) hi a t
  have d := Dyson.slope_eq (fun _ => mag i) (i := 0) hi a ht
  have h' := Dyson.external_eq (fun _ => mag j) (i := 0) hj a t
  have d' := Dyson.slope_eq (fun _ => mag j) (i := 0) hj a ht
  have cw : Window.charge q (-↑p.α/(2*(p.Λ:ℂ)^2)) = -↑p.α/(2*(p.Λ:ℂ)^2) := by
    cases q <;> simp [Window.charge,map_ofNat]
  simp only [polynomial,directFn,General.directFn,Split.mono,Split.direct,Matrix.cons_val_zero,
    ins,Window.factor,mul_phase p _ _ ht,cw,Window.external,show timeFlag none = false by rfl,
    show timeFlag (some false) = true by rfl,show timeFlag (some true) = false by rfl,
    Bool.false_eq_true,ite_false,ite_true,h,d,h',d',plainCoef,gradCoef,fac,
    Bulk.cross,InIn.contraction,Moving.phase]
  ring

include hj in
theorem flat_grade : Admits a (-mag j + -mag j)
    (fun t => Moving.phase a * Split.scaled p (mag j) q a v t) := by
  let E := Split.endpoint p q v
  apply (poly p q a v hj hj E.u E.v (-↑(mag j)^2)).congr
  intro t ht
  dsimp only [Split.scaled]
  rw [← Ray.physical_density E (Split.freq p q) v rfl hj ht a]
  simp only [polynomial,Ray.current,ofReal_neg,ofReal_pow]
  ring

variable {p} {P : Bool → Wave} (hp : External.Physical p P) (ha : p.α ≠ 0)

include hp hj in
lemma has_line {t : ℝ} (ht : t<0) :
    Tendsto (fun w => External.lineAt w p j q a t) SoftRetarded.endFilter
      (𝓝 (lineFn p j q a t)) := by
  have := SoftRetarded.path_limit.neBot
  cases q
  · rw [lineFn,(hp.actual j hj a t ht).limUnder_eq]
    exact hp.actual j hj a t ht
  · rw [lineFn,(ExchangeBox.line_limit hp hj a ht).1.limUnder_eq]
    exact (ExchangeBox.line_limit hp hj a ht).1

include hp ha hj in
lemma line_grade : Admits a 0 (lineFn p j q a) := by
  have := SoftRetarded.path_limit.neBot
  cases q
  · apply (soft_solved hp ha hj a).admits.congr
    intro t ht
    exact (hp.actual j hj a t ht).limUnder_eq.symm
  · apply (hard_admits hp ha hj a).congr
    intro t ht
    exact (ExchangeBox.line_limit hp hj a ht).1.limUnder_eq.symm

include hi in
lemma outside_grade : Admits a (-mag i) (Split.outside p i a v) := by
  have t := ((light_v a hi).tneg.rmul (clock a (Δ v))).scale (Moving.phase a * Split.multiplier p)
  apply t.congr
  intro x hx
  have d := Dyson.slope_eq (fun _ => mag i) (i := 0) hi a hx
  simp only [Split.outside,Window.ins,Window.factor,Moving.phase,Split.multiplier,vel,
    Window.external,ite_true,d]
  ring

include hp ha hi hj in
lemma mix_grade : Admits a (-mag i) (mixedFn p i j q a v) := by
  apply (((outside_grade (p:=p) hi a v).rmul (line_grade hj q a hp ha)).div_time 4).congr
  intro t _
  rw [mixedFn]
  ring

include hp hj in
lemma inner_agrees (i : Vec) (e : ℝ) {x : ℝ} (hx : x<0) :
    General.innerDone p i j q a v e x = damping e (-x) * mixedFn p i j q a v x := by
  have := SoftRetarded.path_limit.neBot
  have h := (has_line hj q a hp hx).const_mul (Split.outside p i a v x)
  simp only [General.innerDone,General.piece,h.limUnder_eq,mixedFn,mul_assoc]

end MWZ.BDOrderA.Native
