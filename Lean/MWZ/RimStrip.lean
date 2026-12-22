module
public import MWZ.RimUniform
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

variable {n : ℕ} {x t : ℝ}

def coat (t : ℝ) := Tilt.cap t + Moment.shade t
def wrap (t : Times n) : ℝ := ∏ i, coat (t i)
def size (n : ℕ) := ∫ t : Times n, ‖wrap t‖ ∂base Tilt.allTime n
lemma size_pos (n : ℕ) : 0 ≤ size n := integral_nonneg fun _ => norm_nonneg _
lemma int_wrap : Integrable (@wrap n) (base Tilt.allTime n) :=
  Integrable.fintype_prod (μ := fun _ : Fin n => Tilt.allTime)
    (f := fun _ => coat) (fun _ => Tilt.cap_int.add Moment.shade_int)

lemma shade_pos (_ht : t<0) : 0≤Moment.shade t := by
  unfold Moment.shade
  apply indicator_nonneg
  exact fun _ h => Real.rpow_nonneg (neg_pos.mpr h.2).le _

lemma gain (hx : x≤1) (ht : t<0) (l : -x≤t) :
    Tilt.cap t ≤ x^((1:ℝ)/8)*coat t := by
  have m : t ∈ Ico (-1:ℝ) 0 := ⟨(neg_le_neg hx).trans l,ht⟩
  have u := neg_pos.mpr ht
  have X := neg_le.mp l
  have j : r 1 t^13 = (-t)^((1:ℝ)/8) * Moment.shade t := by
    rw [r,div_one,Moment.shade,indicator_of_mem m,← Real.rpow_mul_natCast u.le,
      ← Real.rpow_add u]
    norm_num
  apply (min_le_right _ _).trans
  rw [j]
  exact mul_le_mul (Real.rpow_le_rpow u.le X (by norm_num)) (le_add_of_nonneg_left
    (Tilt.cap_pos t ht)) (shade_pos ht) (Real.rpow_nonneg (u.le.trans X) _)

lemma boundary {t : Times n} (hx : x≤1) (ht : Tilt.neg t) (j : Fin n) (l : -x≤t j) :
    Tilt.env t ≤ x^((1:ℝ)/8) * ‖wrap t‖ := by
  let u := fun i => if i=j then x^((1:ℝ)/8) else (1:ℝ)
  have a (i : Fin n) : Tilt.cap (t i) ≤ u i * coat (t i) := by
    by_cases e : i=j
    · subst i
      simpa only [u,ite_true] using gain hx (ht j) l
    rw [show u i = 1 from ite_eq_right e,one_mul]
    exact le_add_of_nonneg_right (shade_pos (ht i))
  apply (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => Tilt.cap_pos _ (ht i)) (fun i _ => a i)).trans
  have v : 0≤x := by linarith [ht j]
  rw [Finset.prod_mul_distrib,show ∏ i, u i = x^((1:ℝ)/8) by simp [u]]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end MWZ.Rim
