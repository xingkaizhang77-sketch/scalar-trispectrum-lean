module
public import MWZ.LateMeasure
import all Clock.BDModeWindow
/-! Connect the signed kernel directly to the difference of the two
Dyson integrals. Only the difference is taken to the endpoint. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L x y s m D d : ℝ}

variable {n : ℕ} {C : ℝ} {F : Signs n → Times n → ℂ} {i j : Fin n} {p : Model}
def Regular (F : Signs n → Times n → ℂ) :=
  ∀ w : Cutoffs, ∀ a : Signs n, ContinuousOn (F a) (box w n)

theorem finite (hs : 0 < s) (hm : m ≠ 0) (reg : Regular F) (w : Cutoffs) :
    Integrable (delta m s F i j) (base (window w) n) ∧
    segment w F i j (mode s m) - segment w F i j (approxMode s m) =
      ∫ t, delta m s F i j t ∂base (window w) n := by
  have f : Reg (mode s m) :=
    fun _ ht => ((free hs hm).d _ ht).continuousAt.continuousWithinAt
  have g := approx_cont m hs
  have u (a : Signs n) : Integrable (fun t => F a t * Dline (mode s m) a t i j) (base (window w) n) :=
    on_box ((reg w a).mul (line_reg f a i j))
  have v (a : Signs n) : Integrable (fun t => F a t * Dline (approxMode s m) a t i j) (base (window w) n) :=
    on_box ((reg w a).mul (line_reg g a i j))
  have h (a : Signs n) :
      Integrable (fun t => F a t * err m s (t i) (t j) (a i) (a j)) (base (window w) n) := by
    simp only [err,mul_sub]
    exact (u a).sub (v a)
  unfold segment sk delta
  refine ⟨integrable_finsetSum _ (fun a _ => h a),?_⟩
  rw [integral_finsetSum _ (fun a _ => h a),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_sub (u a) (v a)]
  simp only [err,mul_sub];rfl

def difference (l : 0 < L) (p : Model) (s : ℝ) (T : Layout n) (data : Spec n)
    (F : Signs n → Times n → ℂ) (i j : Fin n) (b : ℝ) : ℂ :=
  if hb : b < 0 then
    dyson (window (cut l hb)) T (input p p.BG data) -
      segment (cut l hb) F i j (approxMode s p.m)
  else 0

structure ControlledError (l : 0 < L) (p : Model) (s C : ℝ) (T : Layout n) (data : Spec n)
    (F : Signs n → Times n → ℂ) (i j : Fin n) : Prop where
  at_cut : ∀ b, ∀ _hb : b < 0, difference l p s T data F i j b =
    ∫ t in clip L b n, delta p.m s F i j t ∂base (entire L) n
  abs_int : Integrable (delta p.m s F i j) (base (entire L) n)
  bound : ∀ b < 0, ‖difference l p s T data F i j b‖ ≤ C*s^2
  common : Tendsto (difference l p s T data F i j) future
    (𝓝 (∫ t, delta p.m s F i j t ∂base (entire L) n))
  at_zero : ‖∫ t, delta p.m s F i j t ∂base (entire L) n‖ ≤ C*s^2

theorem control {T : Layout n} {data : Spec n} (l : 0 < L) (hs : 0 < s) (reg : Regular F)
    (h : Major L p.m s C F i j)
    (dy : ∀ w, dyson (window w) T (input p p.BG data) = segment w F i j (mode s p.m)) :
    ControlledError l p s (normCost L C n) T data F i j := by
  have u := finite (m := p.m) (i := i) (j := j) hs (Action.mu_pos p.principal).ne' reg
  have a := uniform (C := C) (s := s) l (G := delta p.m s F i j)
    (fun _ hb => (u (cut l hb)).1) h
  have eq (b : ℝ) (hb : b < 0) : difference l p s T data F i j b =
      ∫ t in clip L b n, delta p.m s F i j t ∂base (entire L) n := by
    rw [difference,dite_eq_left hb,dy,(u _).2,restrict l hb]
  refine ⟨eq,a.integrable, fun b hb => (eq b hb).symm ▸ a.bound b, a.limit.congr' ?_,a.final_bound⟩
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (eq b hb).symm
end MWZ.Window.Late
