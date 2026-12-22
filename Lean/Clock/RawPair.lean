module
public import Clock.Physical

/-! Equal hard pair. Integrate the ordered hard line against the original
two sources before removing the source window. -/
open Complex Filter MeasureTheory Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SK.PairFlux
open InIn
variable {r m : ℝ}

def rawBare (l : ℝ) (V : Vacuum r m) (c : Cutoffs) :=
  let w := c.window l m;
  -(4*(r:ℂ)^6) * Triangle.outerValue c V
    (charge w (external r (-1) (by norm_num)))
    (charge w (external r 1 (by norm_num)))

def rawDerivative (l : ℝ) (V : Vacuum r m) (d h : ℂ) (c : Cutoffs) :=
  let w := c.window l m;
  -(4*(r:ℂ)^6) * Triangle.outerValue c V
    (neutral w (external r (-1) (by norm_num)) d l h)
    (neutral w (external r 1 (by norm_num)) d l h)

private lemma charge_mass (c : Cutoffs) (l m : ℝ) (U : Leg) :
    (c.window 0 m).mass (U.f * charge (c.window l m) U) =
      (-I) * (c.window l m).avg (U.f * U.f) := by
  unfold Window.mass Window.avg
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [rhs,charge,Cutoffs.window,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

private lemma derivative_mass (c : Cutoffs) (l m : ℝ) (U : Leg) (d h : ℂ) :
    (c.window 0 m).mass (U.f * neutral (c.window l m) U d l h) =
      (-d*l*h) * (c.window l m).avg (vel (dp U U)) := by
  unfold Window.mass Window.avg
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [rhs,neutral,dp,dprod,vel,Cutoffs.window,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

theorem rawBare_eq (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0)
    (c : Cutoffs) (hab : c.a ≤ c.b) :
    rawBare l V c = pinch (Δ m) (-I * stripped l V.kernel direct c) := by
  unfold rawBare
  dsimp only
  rw [Triangle.outerValue_eq _ _ _ _ hab (ccharge _ _) (ccharge _ _) hm]
  simp only [OuterCut.source,charge_mass,pinch,stripped,pair,direct,Sample.U,minus,plus,
    external,Pi.smul_apply,smul_eq_mul]
  ring

theorem rawDerivative_eq (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0)
    (d h : ℂ) (c : Cutoffs) (hab : c.a ≤ c.b) :
    rawDerivative l V d h c =
      pinch (Δ m) ((-d*l*h) * stripped l V.kernel insertion c) := by
  unfold rawDerivative
  dsimp only
  rw [Triangle.outerValue_eq _ _ _ _ hab (cneutral _ _ _ _ _) (cneutral _ _ _ _ _) hm]
  simp only [OuterCut.source,derivative_mass,pinch,stripped,pair,insertion,Sample.U,minus,plus,
    external,Pi.smul_apply,smul_eq_mul]
  ring

theorem read_raw_M (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (d : ℂ) :
    Reads (fun c => -Bulk.cubic d l * (rawBare l V c + rawBare l V c))
      (Clock.M d (ix l) (Δ m) * contact (l+m) r) := by
  have eq : Clock.M d (ix l) (Δ m) = -Bulk.cubic d l *
      (pinch (Δ m) (-I) + pinch (Δ m) (-I)) := by
    unfold Clock.M Bulk.cubic ix pinch
    ring
  rw [eq]
  apply reads_window ((read_direct l V).scale _)
  intro c hc
  rw [rawBare_eq l V hm c hc]
  simp only [Pi.smul_apply,smul_eq_mul,pinch]
  ring

theorem read_raw_N (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (d h : ℂ) :
    Reads (fun c => -Bulk.cubic d l * (rawDerivative l V d h c + rawDerivative l V d h c))
      (Clock.N d (ix l) (Δ m) h * contact (l+m) r) := by
  have eq : Clock.N d (ix l) (Δ m) h * contact (l+m) r = -Bulk.cubic d l *
      (pinch (Δ m) (-d*l*h) + pinch (Δ m) (-d*l*h)) *
        move (Δ m) (ix l) (contact (l+m) r) := by
    unfold Clock.N Bulk.cubic ix pinch move
    rw [mul_pow,I_sq]
    ring
  rw [eq]
  apply reads_window ((read_insertion l V).scale _)
  intro c hc
  rw [rawDerivative_eq l V hm d h c hc]
  simp only [Pi.smul_apply,smul_eq_mul,pinch]
  ring

/-- Both sequential prescriptions give the same integrated charged and
derivative contributions. This is an equality of limiting values. -/
theorem agrees_with_shift (l : ℝ) (V : Vacuum r m) (hm : m ≠ 0) (d h : ℂ)
    (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1) :
    abel (observation (fun c => -Bulk.cubic d l * (rawBare l V c + rawBare l V c))) =
      abel (observation (fun c => -Bulk.cubic d l *
        (stripped l V.kernel mixed c + stripped l V.kernel mixed c))) ∧
    abel (observation (fun c => -Bulk.cubic d l *
      (rawDerivative l V d h c + rawDerivative l V d h c))) =
      abel (observation (fun c => -Bulk.cubic d l *
        (stripped l V.kernel (extraMix d h hh) c + stripped l V.kernel (extraMix d h hh) c))) := by
  rw [abel_eq (read_raw_M l V hm d).2,abel_eq (read_M l V hm d).2,
    abel_eq (read_raw_N l V hm d h).2,abel_eq (read_N l V hm d h hh).2]
  exact ⟨rfl,rfl⟩

end Clock.Bulk.SK.PairFlux

