module
public import MWZ.MeanMode
/-! True hard weights under the dilation of the last pair. -/
open Complex Set Filter Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split
variable (p : Model) {i j : Vec} {t h : ℝ} (hh : 0 < h) (hi : 0 < mag i) (hj : 0 < mag j)
    (q : Bool)

include hh
lemma charged (c : ℂ) (ht : t < 0) :
    charge q (c * Modes.osc p.l (-(h*t))) =
      (h:ℂ)^(ix (Split.freq p q)) * charge q (c * Modes.osc p.l (-t)) := by
  have g (d z : ℂ) : charge q (d*z) = charge q d * charge q z := by cases q <;> simp [Window.charge]
  rw [g,g c,osc_signed p q (mul_neg_of_pos_of_neg hh ht),osc_signed p q ht,expand _ hh ht]
  ring

include hi hj in
lemma direct (x : Option Bool) (a : Signs 1) (y : Times 1) (hy : y 0 < 0) :
    Split.direct p (up h i) (up h j) q x a (stretch h y) =
      (h:ℂ)^6 * (h:ℂ)^(ix (Split.freq p q)) * Split.direct p i j q x a y := by
  have g := ofReal_ne_zero.mpr hh.ne'
  simp only [Split.direct,stretch,scaled_leg hh hi _ _ hy,scaled_leg hh hj _ _ hy]
  rcases x with _|(_|_)
  · simp only [ins,Window.factor,charged p hh q _ hy,timeFlag]; simp; ring
  · simp only [ins,Window.factor,charged p hh q _ hy,timeFlag,fac,ofReal_mul]
    simp;ring
  · simp only [ins,Window.factor,charged p hh q _ hy,timeFlag,fac,dot,ofReal_div,ofReal_pow,ofReal_mul]
    simp
    field_simp

include hi hj in
lemma mixed (u : Bool) (a : Signs 2) (y : Times 2) (hx : y 0 < 0) (hy : y 1 < 0) :
    Split.mixed p (up h i) (up h j) q u a (stretch h y) =
      (h:ℂ)^9 * (h:ℂ)^(ix (Split.freq p q)) * Split.mixed p i j q u a y := by
  simp only [Split.mixed,prop_scale p hh j a y 0 1 hx hy,stretch,
    scaled_leg hh hi _ _ hx,scaled_leg hh hj _ _ hy]
  cases u <;> simp only [ins,Window.factor,charged p hh q _ hy,ofReal_mul,
    Bool.false_eq_true,ite_true,ite_false] <;> ring
end MWZ.Mean
