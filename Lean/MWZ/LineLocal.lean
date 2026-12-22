module
public import MWZ.LineEntry
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed MWZ.Spectrum MWZ.Span MWZ.Order
variable {n : ℕ} {p : Model} {P : Bool → Wave} (hp : Physical p P)
  {G : Weight n} (r : Fin n) (f : ∀ w, acceptable w G) (u : ∀ a, Uniform (G a))
  (a : Signs n) {e x k : ℝ} (he : 0<e) (hx : 0<x)

def pedestal (p : Model) (G : Weight n) (r : Fin n) (e x : ℝ) :=
  ∑ a, Spectrum.full (fun y => G a y * particular p 1 (y r)) e x
def integralLine (p : Model) (P : Bool → Wave) (G : Weight n) (r : Fin n) (e x k : ℝ) :=
  ∑ a, Spectrum.full (fun y => G a y * removed p P (a r) k (y r)) e x

lemma analytic (p : Model) (hk : 0<k) (t : ℝ) :
    (k:ℂ)^3 * particular p k t = particular p 1 t := by
  simp only [particular,localTerm,SoftRetarded.weight,extNorm,ofReal_one]
  have z := ofReal_ne_zero.mpr hk.ne'
  field_simp

lemma scale (p : Model) (hk : 0<k) : (k:ℂ)^3 * softScale p k =
    (↑(k^(3/2:ℝ)):ℂ) * (k:ℂ)^ix p.l := by
  have z := ofReal_ne_zero.mpr hk.ne'
  rw [softScale,ofReal_cpow hk.le,← cpow_ofNat,← cpow_add _ _ z,← cpow_add _ _ z]
  congr 1
  push_cast
  ring

include f u he hx in
lemma pedestal_int (p : Model) :
    Integrable (Spectrum.weighted e (fun y => G a y * particular p 1 (y r))) (Window.base (past (-x)) n) := by
  apply Spectrum.integrable _ _ he hx
  · intro w
    have v : Bulk.Reg (Bulk.power (ix (-p.l))) :=
      fun t ht => (power_deriv _ t ht).continuousAt.continuousWithinAt
    have y : ContinuousOn (fun t : Times n => Bulk.power (ix (-p.l)) (t r)) (box w n) :=
      v.comp (continuous_apply r).continuousOn
        (fun _ ht => (Dyson.conformal w).negative _ (ht r (mem_univ r)))
    exact (f w a).mul (continuousOn_const.mul (y.mul_const _))
  · have v : Uniform (fun t : Times n => Bulk.power (ix (-p.l)) (t r)) := by
      refine ⟨1,0,one_pos.le,fun y b hb hy => ?_⟩
      change ‖Bulk.power (ix (-p.l)) (y r)‖ ≤ _
      rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (inside hb hy r).2)]
      simp [ix]
    exact (u a).mul ((Uniform.const (pref p)).mul (v.mul (Uniform.const _)))

include hp f u he hx
lemma measured_int (hk : 0<k) :
    Integrable (Spectrum.weighted e (fun y => G a y * measured p P (a r) k (y r)))
      (Window.base (past (-x)) n) := by
  let F := fun (b : Bool) (y : Times n) => channel p k (index p.m b) *
      Spectrum.weighted e (Spectrum.raw G r (index p.m b) a) y
  have j (b : Bool) : Integrable (F b) (Window.base (past (-x)) n) :=
    (Spectrum.integrable (moment_reg (index p.m b) r f a)
      ((u a).mul (Spectrum.power r _)) he hx).const_mul _
  apply ((integrable_finsetSum Finset.univ (fun b _ => j b)).add
    ((err_vanish hp r f u a he hx).2 k hk)).congr
  filter_upwards [supp _ (neg_lt_zero.mpr hx)] with y hy
  have z := (mem_Iic.mp (hy r (mem_univ _))).trans_lt (neg_lt_zero.mpr hx)
  simp only [Pi.add_apply,err,F,Spectrum.weighted,Spectrum.raw,expand p P _ hk z,Fintype.sum_bool,
    show Δ 0 = 3/2 by simp [Δ,ix]]
  ring

end MWZ.External
