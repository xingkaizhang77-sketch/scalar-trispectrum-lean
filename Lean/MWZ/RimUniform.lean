module
public import MWZ.RimCost
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

variable {n : ℕ}

lemma priced {C : ℝ → ℝ} (g : Tilt.Degree 31 C) :
    ∃ A : ℝ, 0≤A ∧ ∀ {h : ℝ}, 0<h → h≤1 → ∀ e : ℝ, 0<e → e≤1 →
    ∀ n : ℕ, ∀ t : Times n, ‖Tilt.switch e t‖ * (C (Span.rad t/h) * h^31) ≤ A/e^31 := by
  obtain ⟨B,b,c⟩ := g
  have y : Tilt.Degree 31 (fun z => B*z^31) :=
    (Tilt.Degree.const B).mul (Tilt.Degree.var.pow 31)
  obtain ⟨A,a,f⟩ := Tilt.degree_bound y
  refine ⟨A,a,fun {h} hh hu e he he' n t => ?_⟩
  apply le_trans _ (f e he he' n t)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have u := c (Span.rad t/h) (one_le_div hh |>.mpr (hu.trans (Span.big t)))
  apply (mul_le_mul_of_nonneg_right ((le_abs_self _).trans u) (by positivity : 0≤h^31)).trans
  exact le_of_eq (by rw [mul_assoc,← mul_pow,div_mul_cancel₀ _ hh.ne'])

lemma Global.mono {m s h A B : ℝ} {G : Split.Weight n} {i j : Fin n}
    (a : Global m s h A G i j) (hh : 0<h) (b : A≤B) :
    Global m s h B G i j := by
  intro e he hu t ht
  have y : 0≤Tilt.env t := Finset.prod_nonneg (fun i _ => Tilt.cap_pos _ (ht i))
  exact (a e he hu t ht).trans (by gcongr)

theorem uniform (p : Model) {d D : ℝ} (hd : 0<d) (hD : 0<D) :
    ∃ A : ℝ, 0≤A ∧ ∀ {s h : ℝ} {k : Mom}, 0<s → 0<h → h≤1 → HardBand d (D/h) k → ∀ q,
      (∀ e f, Global p.m s h A (weightA p k q e f) 0 1) ∧
      (∀ e f, Global p.m s h A (weightB p k q e f) 0 1) ∧
      (∀ e f, Global p.m s h A (weightC p k q e f) 0 1) := by
  obtain ⟨R⟩ := available p
  obtain ⟨a,b,c⟩ := degrees R d D
  obtain ⟨A,ha,ma⟩ := priced a
  obtain ⟨B,hb,mb⟩ := priced b
  obtain ⟨Z,hz,mz⟩ := priced c
  refine ⟨A+B+Z,by positivity,?_⟩
  intro s h k hs hh hu j q
  have v (L : ℝ) (l : 1≤L) : HardBand d (D*(L/h)) k := by
    intro i hi
    refine ⟨(j i hi).1,(j i hi).2.trans ?_⟩
    rw [← mul_div_assoc]
    gcongr
    exact le_mul_of_one_le_right hD.le l
  have t (L : ℝ) (l : 1≤L) := graphs R (div_pos (one_pos.trans_le l) hh) hd
    (mul_pos hD (div_pos (one_pos.trans_le l) hh)) hs (v L l) q
  exact ⟨fun e f => (globalBd (C:=fun L => ca R d (D*(L/h)) (L/h)) hh hu ha
    (fun x y z => ma hh hu x y z _) (fun L l => (t L l).1 e f)).mono hh (by linarith),
    fun e f => (globalBd (C:=fun L => cb R d (D*(L/h)) (L/h)) hh hu hb
      (fun x y z => mb hh hu x y z _) (fun L l => (t L l).2.1 e f)).mono hh (by linarith),
    fun e f => (globalBd (C:=fun L => cc R d (D*(L/h)) (L/h)) hh hu hz
      (fun x y z => mz hh hu x y z _) (fun L l => (t L l).2.2 e f)).mono hh (by linarith)⟩

end MWZ.Rim
