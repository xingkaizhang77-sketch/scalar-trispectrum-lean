module
public import MWZ.CutIBP
/-! Direct hard pair on each branch, including both derivatives. -/
open Complex MeasureTheory Set Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Split
variable (w : Cutoffs) (p : Model) {i j : Vec} {v : ℝ}
def plainCoef := -(p.α:ℂ)/(p.Λ:ℂ)^2
def gradCoef (q : Bool) :=
  2 * Window.charge q ((1-(p.c:ℂ))*conj p.BG/(p.Λ:ℂ)^2)

def triplet (i j : Vec) (q a : Bool) (v : ℝ) :=
  let get := fun z => moment w (direct p i j q z) 0 v ![a]
  get none + (get (some false) + get (some true))

def gradient (i j : Vec) (q a : Bool) (v : ℝ) :=
  let U := Dyson.leg (mag j) a
  (w.window (freq p q) v).avg (cross U U (scalar i j))

def mono (i j : Vec) (q a : Bool) (v : ℝ) (z : Option Bool) (x : ℝ) :=
  direct p i j q z ![a] ![x]*Bulk.power (Δ v) x

lemma mono_eq (i j : Vec) (q a : Bool) (v : ℝ) (z : Option Bool) :
    moment w (direct p i j q z) 0 v ![a] = ∫ x, mono p i j q a v z x ∂window w :=
  one w (mono p i j q a v z)

lemma mono_int (i j : Vec) (q a : Bool) (v : ℝ) (z : Option Bool) :
    Integrable (mono p i j q a v z) (window w) := by
  have h := measurePreserving_piUnique (X := fun _ : Fin 1 => ℝ) (fun _ => window w)
  exact (h.integrable_comp_emb (MeasurableEquiv.piUnique _).measurableEmbedding).mp
    (on_box ((direct_reg w p i j q z ![a]).mul (power_reg w v 0)))

lemma mul_phase (q : Bool) (z : ℂ) {x : ℝ} (hx : x < 0) :
    Window.charge q (z * Modes.osc p.l (-x)) =
      Window.charge q z * Bulk.power (ix (freq p q)) x := by
  rw [← osc_signed p q hx]
  cases q <;> simp [Window.charge]

set_option maxHeartbeats 1000000 in
theorem direct_three (hw : w.a ≤ w.b) (hj : 0 < mag j) (eq : mag i = mag j)
    (q a : Bool) (v : ℝ) :
    triplet w p i j q a v = I * MWZ.sign a *
      (plainCoef p * contact w p (mag j) q a v + gradCoef p q * gradient w p i j q a v) := by
  unfold triplet
  dsimp only
  rw [mono_eq,mono_eq,mono_eq,← integral_add (mono_int w p _ _ _ _ _ _) (mono_int w p _ _ _ _ _ _),
    ← integral_add (mono_int w p _ _ _ _ _ _) (show Integrable (fun x => mono p i j q a v (some false) x + mono p i j q a v (some true) x) (window w) from (mono_int w p _ _ _ _ _ _).add (mono_int w p _ _ _ _ _ _))]
  let W := w.window (freq p q) v
  let U := Dyson.leg (mag j) a
  have h1 := (W.int (U.cf.mul U.cf)).const_mul (plainCoef p)
  have h2 := (W.int (ccross U U (scalar i j))).const_mul (gradCoef p q)
  rw [show window w = (Dyson.conformal w).measure by rfl,Dyson.Chart.integral _
    (show (Dyson.conformal w).lo ≤ (Dyson.conformal w).hi from hw)]
  unfold contact gradient
  dsimp only [Bulk.Window.avg]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h1 h2,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  have hn : x < 0 := mem_Iio.mp (W.neg hx)
  have h := Dyson.external_eq (fun _ => mag j) (i := 0) hj a x
  have d := Dyson.slope_eq (fun _ => mag j) (i := 0) hj a hn
  have cw : Window.charge q (-↑p.α/(2*(p.Λ:ℂ)^2)) = -↑p.α/(2*(p.Λ:ℂ)^2) := by
    cases q <;> simp [Window.charge,map_ofNat]
  dsimp only [mono,direct,Matrix.cons_val_zero]
  simp only [ins,factor,mul_phase p _ _ hn,cw,Window.external,
    show timeFlag none = false by rfl,show timeFlag (some false) = true by rfl,
    show timeFlag (some true) = false by rfl,Bool.false_eq_true,ite_false,ite_true,
    eq,h,d,plainCoef,gradCoef,fac,rhs,Bulk.cross,InIn.contraction,W,U,Cutoffs.window,Pi.mul_apply,
    Dyson.conformal,id_eq]
  ring
end MWZ.Window.Split
