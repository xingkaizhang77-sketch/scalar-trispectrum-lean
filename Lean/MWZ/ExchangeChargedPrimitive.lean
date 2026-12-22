module
public import MWZ.ExchangeAbelGeneral
/-! Interior primitive at a fixed negative outer vertex, on the side
of the matching point where |x|≥1. The actual real switching factor
contains both exp(εt) and the linear correction −εt exp(εt). -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel
variable {k D z w : ℂ} {U V : Wave} {x C : ℝ}

def past (n : ℕ) (z w : ℂ) (U : Wave) (x : ℝ) :=
  ∫ y in Iic x, entry n z w U y

lemma diff_past (n : ℕ) (g : Growth U (3/2) C) (hw : 0<w.re) (hx : x≤ -1) :
    moment n z w U - past n z w U x = ∫ t in x..(-1:ℝ), entry n z w U t := by
  have e := g.integrable n z hw
  have f := intervalIntegral.integral_Iic_sub_Iic (e.mono_set (Iic_subset_Iic.mpr hx)) e
  exact f

lemma hom {k D : ℂ} (h : Free k D U V) : Equation k D U V (fun _ => 0) :=
  ⟨h.d,by simpa only [zero_add] using h.dd⟩

lemma recurrence (n : ℕ) (g : Growth U (3/2) C) (h : Free k D U V)
    (hw : 0<w.re) (hx : x≤ -1) :
    -low n z D * past n z w U x - mid n z w * past (n+1) z w U x -
      (k^2+w^2) * past (n+2) z w U x = flux n z w U V x := by
  have ze : entry n z w (fun _ => 0) = 0 := by ext x; simp [entry]
  have i : IntegrableOn (entry n z w (fun _ => 0)) (Iic (-1)) := by rw [ze];exact integrableOn_zero
  have m := green (hom h) g hw i
  have eq : moment n z w (fun _ => 0) = 0 := by simp [ExchangeAbel.moment,ze]
  rw [eq] at m
  have ii (f : Wave) (h : IntegrableOn f (Iic (-1))) : IntervalIntegrable f volume x (-1) :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hx |>.mpr (h.mono_set Ioc_subset_Iic_self)
  have p := ii _ i
  have a := (ii _ (g.integrable n z hw)).const_mul (low n z D)
  have b := (ii _ (g.integrable (n+1) z hw)).const_mul (mid n z w)
  have c := (ii _ (g.integrable (n+2) z hw)).const_mul (k^2+w^2)
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=flux n z w U V) (a:=x) (b:=(-1:ℝ))
    (fun t ht => flux_diff (hom h) (negInterval (neg hx) neg_one_lt_zero ht) n z w)
    (show IntervalIntegrable (source n z w k D U (fun _ => 0)) volume x (-1)
      from ((p.sub a).sub b).sub c)
  simp only [ExchangeAbel.source] at j
  rw [intervalIntegral.integral_sub ((p.sub a).sub b) c,intervalIntegral.integral_sub (p.sub a) b,
    intervalIntegral.integral_sub p a,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    ← diff_past n g hw hx,← diff_past (n+1) g hw hx,← diff_past (n+2) g hw hx,
    show (∫ t in x..(-1:ℝ), entry n z w (fun _ => 0) t) = 0 by simp [ze]] at j
  linear_combination m - j

def value (k D z w : ℂ) (U V : Wave) (x : ℝ) : ℕ → ℂ
| 0 => past 0 z w U x
| 1 => past 1 z w U x
| n+2 => (-flux n z w U V x - low n z D * value k D z w U V x n -
    mid n z w * value k D z w U V x (n+1))/(k^2+w^2)

end MWZ.ExchangeCharged
