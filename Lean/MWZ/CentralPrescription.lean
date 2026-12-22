module
public import MWZ.CentralSeparation
/-! All subtractions are on the integrands. At fixed h and positive
damping, the entire physical integration region is used. The same
damping is used for the two charges, frequencies and SK branches. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed

def factor (h : ℝ) : ℂ := ↑(h ^ ((3:ℝ)/2))
lemma factor_ne {h : ℝ} (hh : 0 < h) : factor h ≠ 0 :=
  ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hh _).ne'

variable (p : Model) (n : ℕ) (u : Bool)

def polynomial (z : ℂ) (h v y : ℝ) :=
  let E := endAt p u
  ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, Ordered.mulCoeff E z i j *
    ∑ d ∈ Finset.range (n+4-i+1), (h:ℂ)^(i+d) *
      (Ordered.weight E.w v y * ((v:ℂ)*y)^i * (y:ℂ)^j *
        (-z*v*y)^d / d.factorial * exp (-z*y))

lemma jet (z : ℂ) (h v y : ℝ) :
    Ordered.jetSum (endAt p u) n z h v y = polynomial p n u z h v y := by
  simp only [Ordered.jetSum,Ordered.jet_eq,polynomial]

def removed (h e x y : ℝ) :=
  ((right p u:ℂ) - left p u) *
    (polynomial p n u (tilt (-I) e) h (x/(h*y)) y -
     polynomial p n u (tilt I e) h (x/(h*y)) y) / ↑(h*y)

def finiteKernel (h e x y : ℝ) :=
  factor h * branchKernel p h u e x y - removed p n u h e x y

lemma jet_degree {i d : ℕ} (hi : i ∈ Finset.range 5) (hd : d ∈ Finset.range (n+4-i+1)) :
    i+d ≤ n+4 := by
  rw [Finset.mem_range] at hi hd
  omega

theorem exact_subtraction (h e x y : ℝ) :
    finiteKernel p n u h e x y =
      Ordered.subtracted (endAt p u) n (left p u) (right p u) e h x y := by
  simp only [finiteKernel,branchKernel,removed,Ordered.subtracted,factor,jet,mul_assoc]

def integrated (h e : ℝ) :=
  ∫ y in Ioi (0:ℝ), ∫ x in (0:ℝ)..h*y, finiteKernel p n u h e x y

def regularValue (h : ℝ) :=
  Ordered.result (endAt p u) n (left p u) (right p u) 0 h

lemma calculated {h e : ℝ} (hh : 0 < h) (he : 0 < e) :
    integrated p n u h e = Ordered.result (endAt p u) n (left p u) (right p u) e h := by
  simp only [integrated,exact_subtraction]
  exact Ordered.physical_eval _ _ _ _ he hh

def RatioRead (h : ℝ) (z : ℂ) : Prop :=
  Tendsto (integrated p n u h) (𝓝[>] 0) (𝓝 z) ∧
  HasSum (Series.combine (left p u) (right p u)
    (fun t i j => Series.chart (endAt p u) n t i j h)) z ∧
  (h < 1 → HasSum (fun d => Series.combine (left p u) (right p u)
    (Series.block (endAt p u) n) d * (h:ℂ)^(n+5+d)) z)

theorem exact_ratio {h : ℝ} (hh : 0 < h) : RatioRead p n u h (regularValue p n u h) := by
  have a := Series.inclusive (endAt p u) n (left p u) (right p u) hh.le
  have b := Series.strict (endAt p u) n (left p u) (right p u) hh.le
  refine ⟨?_,a,b⟩
  apply Tendsto.congr' _ (Series.remove_damping (endAt p u) n (left p u) (right p u) hh)
  filter_upwards with e
  simp only [integrated,exact_subtraction,Ordered.physical]

def plusConjugate (f : Bool → ℂ) := ∑ u, (f u + conj (f u))
def orderedFP (h e : ℝ) := plusConjugate (fun u => integrated p n u h e) / factor h
def regularTerm (h : ℝ) := plusConjugate (fun u => regularValue p n u h) / factor h

theorem kernel_decomposition {h : ℝ} (hh : 0 < h) (e x y : ℝ) :
    sumKernel p h e x y =
    plusConjugate (fun u => finiteKernel p n u h e x y + removed p n u h e x y) / factor h := by
  rw [eq_div_iff (factor_ne hh)]
  simp only [sumKernel,plusConjugate,finiteKernel,sub_add_cancel,map_mul,
    show conj (factor h) = factor h by simp [factor],Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem limit {h : ℝ} (hh : 0 < h) :
    Tendsto (orderedFP p n h) (𝓝[>] 0) (𝓝 (regularTerm p n h)) := by
  unfold orderedFP regularTerm plusConjugate
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro v _
  have f := (exact_ratio p n v hh).1
  exact f.add (continuous_star.continuousAt.tendsto.comp f)
end MWZ.Central
