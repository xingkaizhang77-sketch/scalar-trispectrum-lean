module
public import MWZ.PhaseResult
/-! Test the intact SK line at two opposite log phases. Do not
choose a Wightman ordering or drop either late power. -/
open Complex Clock Clock.Bulk Clock.BD.Schlafli MeasureTheory Set QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed
abbrev Field := Bool → ℝ → ℂ
def expansion (m : ℝ) (c : Bool → ℂ) (x : ℝ) :=
  ∑ u : Bool, c u * Bulk.power (Δ (index m u)) x

def kernel (s m : ℝ) (a : Bool) (x : ℝ) (b : Bool) (y : ℝ) :=
  MWZ.line x y a b (heavy (approxMode s m x) (approxMode s m y))
def displacement (s m : ℝ) (a : Bool) (x : ℝ) : Field := fun b y =>
  (kernel s m a x b y - kernel (shift m s) m a x b y)/2
def amplitude (s m : ℝ) (u : Bool) := amp s m true u * amp s m false u

lemma shape {s m : ℝ} (hs : 0<s) (hm : 0<m) (a b : Bool) {x y : ℝ}
    (hx : x < 0) (hy : y < 0) :
    displacement s m a x b y = expansion m
      (fun u => amplitude s m u * Bulk.power (Δ (index m u)) x) y := by
  have step (b : Bool) {t : ℝ} (ht : t<0) :
      (psi s m b t * psi s m (!b) y - psi (shift m s) m b t * psi (shift m s) m (!b) y)/2 =
        expansion m (fun u => amplitude s m u * Bulk.power (Δ (index m u)) t) y := by
    rw [power_decompose hs ht,power_decompose hs hy,power_decompose (shift_pos m hs) ht,
      power_decompose (shift_pos m hs) hy]
    cases b <;> simp only [expansion,amplitude,Fintype.sum_bool,step_amp hm hs,ite_true,
      Bool.not_true,Bool.false_eq_true,ite_false,Bool.not_false]
    all_goals ring_nf
    all_goals rw [I_sq];ring
  have l := step true hx
  have r := step false hx
  simp only [psi,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false] at l r
  unfold displacement kernel
  rw [heavy_eq,heavy_eq]
  cases a <;> cases b <;> cases h : decide (y < x) <;> first | exact l | exact r

variable (w : Cutoffs) (p : Model)
def termAt {n : ℕ} (F : Weight n) (a : Signs n) (i : Fin n) (z : Field) :=
  ∫ t, F a t * z (a i) (t i) ∂base (window w) n

lemma integrate {n : ℕ} (F : Weight n) (a : Signs n) (i : Fin n)
    (hf : ContinuousOn (F a) (box w n)) {m : ℝ} {z : Field} {c : Bool → ℂ}
    (h : ∀ b t, t<0 → z b t = expansion m c t) :
    termAt w F a i z = ∑ u : Bool, c u * Split.moment w F i (index m u) a := by
  unfold termAt Split.moment
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  case hf => exact fun u _ => (on_box (hf.mul (power_reg w (index m u) i))).const_mul _
  apply integral_congr_ae
  filter_upwards [box_mem w] with t ht
  rw [h _ (t i) ((Dyson.conformal w).negative _ (ht i (mem_univ _))),expansion,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
end MWZ.Probe
