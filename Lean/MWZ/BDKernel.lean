module
public import MWZ.BDLink
public import MWZ.FiniteCollapsed
import all MWZ.FiniteCollapsed
import all Clock.BDModeWindow
/-! Use the same signed entries as FiniteCollapsed on the actual
two-power kernel. The contour ordering is not dropped. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Split
open Modes FiniteCollapsed
variable {s m K L x y : ℝ} {n : ℕ}

def signed (m s K L x y : ℝ) (g : Bool) :=
  let D := FiniteCollapsed.entry m (osc m (s/K)) (osc m (s/L))
  let amp := if g then Bulk.power (3/2) x * conj (Bulk.power (3/2) y) else
    conj (Bulk.power (3/2) x) * Bulk.power (3/2) y
  amp * ∑ u : Bool, ∑ v : Bool, (if g then (D u v).greater else (D u v).lesser) *
    (osc (index m u) (K*(-x)) * conj (osc (index m v) (L*(-y))))

lemma expanded (hs : 0 < s) (hK : 0 < K) (hL : 0 < L) (hx : x < 0) (hy : y < 0) :
    signed m s K L x y true = approxMode s m x * conj (approxMode s m y) ∧
    signed m s K L x y false = conj (approxMode s m x) * approxMode s m y := by
  have ax := mul_pos hK (neg_pos.mpr hx)
  have ay := mul_pos hL (neg_pos.mpr hy)
  have h := physical m hK hL hs ax ay
  have z {t : ℝ} (ht : t < 0) : leading m (-s*t) =
      Modes.mode (BD.late m) (BD.late (-m)) (osc m (s*(-t))) () := by
    have f : osc (-m) (s*(-t)) = conj (osc m (s*(-t))) := by simp [osc,ix,← exp_conj]
    have hst := mul_pos hs (neg_pos.mpr ht)
    rw [leading,neg_mul,← mul_neg,← phase_power m hst,← phase_power (-m) hst,f]
    rfl
  simp only [mul_div_cancel_left₀ _ hK.ne',mul_div_cancel_left₀ _ hL.ne'] at h
  simp only [signed,ite_true,Bool.false_eq_true,ite_false,h.1,h.2,approxMode,z hx,z hy,
    QFT.Wightman.modeSum,Fintype.sum_unique,map_mul]
  constructor <;> ring

def jump (m s x y : ℝ) :=
  let f := approxMode s m
  f x * conj (f y) - conj (f x) * f y

theorem jump_independent (hs : 0 < s) (hx : x < 0) (hy : y < 0) :
    jump m s x y = jump m 1 x y := by
  have h (s : ℝ) (h : 0 < s) := expanded (m := m) h one_pos one_pos hx hy
  have d (s : ℝ) := entries m (osc m (s/1)) (osc m (s/1))
  have unit (s : ℝ) : conj (osc m s)*osc m s = 1 := by
    rw [osc,← exp_conj,← Complex.exp_add]
    simp [ix,mul_neg]
  rw [jump,jump,← (h s hs).1,← (h s hs).2,← (h 1 one_pos).1,← (h 1 one_pos).2]
  have realAmp (t : ℝ) (ht : t < 0) : conj (Bulk.power (3/2) t) = Bulk.power (3/2) t := by
    have e : Bulk.power (3/2) t = (↑((-t)^((3:ℝ)/2)):ℂ) := by
      rw [Bulk.power,ofReal_cpow (neg_pos.mpr ht).le];push_cast;rfl
    rw [e,conj_ofReal]
  have a := d s
  have b := d 1
  simp only [signed,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    a.1,a.2.1,a.2.2.1,a.2.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,FiniteCollapsed.scale,
    realAmp x hx, realAmp y hy,unit,mul_comm (osc m _) (conj _)]
  ring

def projected (m s K L : ℝ) (flip : Bool) (a : Signs n) (t : Times n) (i j : Fin n) :=
  propagator flip (a i) (a j) (signed m s K L (t i) (t j) true)
    (signed m s K L (t i) (t j) false)

def ordered (m : ℝ) (flip : Bool) (a : Signs n) (t : Times n) (i j : Fin n) : ℂ :=
  if a i = a j then
    ((if t j < t i then 1 else 0) - (if flip then 1 else 0)) * MWZ.sign (a i) * jump m 1 (t i) (t j)
  else 0

lemma line (hs : 0 < s) (hK : 0 < K) (hL : 0 < L)
    (flip : Bool) (a : Signs n) (t : Times n) (i j : Fin n) (hx : t i < 0) (hy : t j < 0) :
    Dline (approxMode s m) a t i j = projected m s K L flip a t i j + ordered m flip a t i j := by
  have h := expanded (m := m) hs hK hL hx hy
  rw [Dline,heavy_eq,projected,h.1,h.2,ordered,← jump_independent hs hx hy,jump]
  cases flip <;> cases a i <;> cases a j <;> by_cases u : t j < t i <;>
    simp [propagator,MWZ.sign,u]
end MWZ.Window.Split
