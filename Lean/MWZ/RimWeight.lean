module
public import MWZ.RimStrip
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

variable {n u v : ℕ} {d a h : ℝ} (σ : Fin u ⊕ Fin v ≃ Fin n) (b : Bool)

lemma range (j : Fin u → Fin n) (hu : u≤4) (t : Times n) :
    Tilt.length (t ∘ j) ≤ 4 * ‖t‖ := by
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (f:=fun i => ‖(t ∘ j) i‖) (g:=fun _ => ‖t‖) (fun i _ => norm_le_pi_norm t (j i))).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (norm_nonneg _)

lemma suppress (hh : 0<h) (ha : 0≤a) (hd : 0≤d) (hu : d≤1)
    (z : Times u) (t : Times n) (m : Tilt.length z ≤ 4*‖t‖) :
    ‖Moment.diff d (fun e => Tilt.switch (e/h) z) 2 a‖ ≤ (16/h^2) * ‖t‖^2 := by
  let y := Tilt.length z
  have hy : 0≤y := (norm_nonneg _).trans (Tilt.above z)
  let c := Real.exp (-(a/h*y))
  let f := Real.exp (-(d/h*y))
  have l : 0≤1-f := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))
  have p : 1-f ≤ 4*‖t‖/h := by
    have v := Real.add_one_le_exp (-(d/h*y))
    have u' : d*y ≤ 4*‖t‖ := (mul_le_of_le_one_left hy hu).trans m
    have w : d/h*y ≤ 4*‖t‖/h := by rw [div_mul_eq_mul_div];gcongr
    unfold f;linarith
  have A : Moment.diff d (fun e => Tilt.switch (e/h) z) 2 a = ((c*(1-f)^2:ℝ):ℂ) := by
    simp only [Moment.diff,Tilt.switch,c,f,y,add_div,add_mul,neg_add,Real.exp_add,ofReal_mul,
      ofReal_pow,ofReal_sub,ofReal_one]
    ring
  rw [A,norm_real,Real.norm_of_nonneg (by unfold c;positivity)]
  apply (mul_le_of_le_one_left (sq_nonneg _)
    (show c ≤ 1 from Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
  exact (pow_le_pow_left₀ l p 2).trans (le_of_eq (by ring))

lemma second (hu : u≤4) (hv : v≤4) (hh : 0<h) (ha : 0≤a) (hd : 0≤d) (h1 : d≤1)
    (t : Times n) :
    ‖Moment.diff d (fun e => Sample.extra (e/h) σ b t) 2 a‖ ≤ (16/h^2) * ‖t‖^2 := by
  cases b
  · exact suppress hh ha hd h1 _ _ (range (Split.snd σ) hv t)
  · exact suppress hh ha hd h1 _ _ (range (Split.fst σ) hu t)

end MWZ.Rim
