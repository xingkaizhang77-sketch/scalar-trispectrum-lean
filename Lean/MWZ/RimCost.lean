module
public import MWZ.RimGraph
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

open MWZ.Tilt (Degree)
variable {p : Model} {n : ℕ}

theorem degrees (R : Profile p) (d D : ℝ) :
    Degree 31 (fun L => ca R d (D*L) L) ∧
    Degree 31 (fun L => cb R d (D*L) L) ∧
    Degree 31 (fun L => cc R d (D*L) L) := by
  let z := Degree.const
  have x := Degree.var
  have w := ((z D).mul x).pow 2
  have a : Degree 4 (fun L => legCost d (D*L) R.a R.b L) :=
    (((z 2).mul (((z (1/(2*d^3)*(R.a+R.b))).mul w).mul (x.pow 2))).add
      ((w.mul x).mul (z (1/(2*d^3))))).add (z (1/(2*d^3)))
  have b : Degree 12 (fun L => R.leftCost d (D*L) L) :=
    ((z _).mul ((z 2).mul (a.pow 2))).add ((z 2).mul
      ((((z _).mul (x.pow 2)).mul (w.add (z 1))).mul (a.pow 2)))
  have c : Degree 13 (fun L => R.armCost d (D*L) L) :=
    (((z 4).mul (((z _).mul x).mul a)).mul
      (((z _).mul a).add ((z 2).mul (((z _).mul x).mul a)))).mul ((x.pow 3).mul (z _))
  have v := (x.pow 3).mul (z (R.v^2))
  exact ⟨((x.pow 2).mul (((z 8).mul (b.pow 2)).mul v)).lift (by decide),
    ((x.pow 2).mul ((((z 4).mul b).mul c).mul v)).lift (by decide),
    (x.pow 2).mul (((z 2).mul (c.pow 2)).mul v)⟩

def Global (m s h A : ℝ) (G : Split.Weight n) (i j : Fin n) :=
  ∀ e : ℝ, 0<e → e≤1 → ∀ t, Tilt.neg t →
    ‖Tilt.switch e t‖ * (‖t‖^2 * ‖raw m s G i j t‖) ≤
      A / e^31 / h^31 * Tilt.env t

lemma globalBd {m s h A : ℝ} {C : ℝ → ℝ} {G : Split.Weight n} {i j : Fin n}
    (hh : 0<h) (hu : h≤1) (ha : 0≤A)
    (f : ∀ e : ℝ, 0<e → e≤1 → ∀ t : Times n,
      ‖Tilt.switch e t‖ * (C (Span.rad t) * h^31) ≤ A / e^31)
    (g : ∀ L, 1≤L → Major (L/h) m s (C L) G i j) : Global m s h A G i j := by
  intro e he he' t ht
  have l := Span.pos t
  have L := div_pos l hh
  have r' : Span.rad t ≤ Span.rad t / h := (le_div_iff₀ hh).mpr (mul_le_of_le_one_right l.le hu)
  have y (i : Fin n) : t i ∈ Ico (-(Span.rad t/h)) 0 :=
    ⟨neg_le.mp ((neg_le_abs _).trans ((Span.size t i).trans r')), ht i⟩
  have a : majorant (Span.rad t/h) t ≤ Tilt.env t := by
    apply le_trans _ (Tilt.cap_bound t ht)
    apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (rp L (ht i)).le _)
    intro i _
    exact pow_le_pow_left₀ (rp L (ht i)).le (Real.rpow_le_rpow
      (div_nonneg (neg_nonneg.mpr (ht i).le) L.le)
      (div_le_div_of_nonneg_left (neg_nonneg.mpr (ht i).le) l r') (by norm_num)) 13
  have b : ‖Tilt.switch e t‖ * C (Span.rad t) ≤ A/e^31/h^31 := by
    rw [le_div_iff₀ (by positivity),mul_assoc]
    exact f e he he' t
  apply (mul_le_mul_of_nonneg_left (g _ (Span.big t) t y) (norm_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul b a (Finset.prod_nonneg fun i _ => pow_nonneg (rp L (ht i)).le _) (by positivity)

end MWZ.Rim
