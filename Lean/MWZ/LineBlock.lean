module
public import MWZ.LineError
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed MWZ.Spectrum MWZ.Span MWZ.Order
variable {n : ℕ} {p : Model} {P : Bool → Wave} (hp : Physical p P)
  {G : Weight n} (r : Fin n) (f : ∀ w, acceptable w G) (u : ∀ a, Uniform (G a))
  (a : Signs n) {e x k : ℝ} (he : 0<e) (hx : 0<x)

def arm (p : Model) (P : Bool → Wave) (G : Weight n) (r : Fin n) (e x k : ℝ) :=
  ∑ a, Spectrum.full (fun y => G a y * measured p P (a r) k (y r)) e x

include hp f u he hx
lemma branch_arm (hk : 0<k) :
    Spectrum.full (fun y => G a y * measured p P (a r) k (y r)) e x =
      (∑ u : Bool, channel p k (index p.m u) * Spectrum.full (Spectrum.raw G r (index p.m u) a) e x) +
      ∫ y, err p P G r a e k y ∂Window.base (past (-x)) n := by
  let F := fun (b : Bool) (y : Times n) => channel p k (index p.m b) *
      Spectrum.weighted e (Spectrum.raw G r (index p.m b) a) y
  have j (b : Bool) : Integrable (F b) (Window.base (past (-x)) n) :=
    (Spectrum.integrable (moment_reg (index p.m b) r f a)
      ((u a).mul (Spectrum.power r _)) he hx).const_mul _
  unfold Spectrum.full
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun b _ => j b),
    ← integral_add (integrable_finsetSum _ (fun b _ => j b)) ((err_vanish hp r f u a he hx).2 k hk)]
  refine integral_congr_ae ?_
  filter_upwards [supp _ (neg_lt_zero.mpr hx)] with y hy
  have z := (mem_Iic.mp (hy r (mem_univ _))).trans_lt (neg_lt_zero.mpr hx)
  simp only [err,F,Spectrum.weighted,Spectrum.raw,expand p P _ hk z,Fintype.sum_bool,
    show Δ 0 = 3/2 by simp [Δ,ix]]
  ring

theorem soft_arm :
    Tendsto (fun k => arm p P G r e x k -
      ∑ b : Bool, channel p k (index p.m b) * openEnd G r (index p.m b) e x) pos0 (𝓝 0) := by
  have t := tendsto_finsetSum Finset.univ fun a _ => (err_vanish hp r f u a he hx).1
  simp only [Finset.sum_const_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  unfold arm openEnd
  simp_rw [branch_arm hp r f u _ he hx (mem_Ioi.mp hk),Finset.mul_sum]
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := (Finset.univ : Finset (Signs n)))]
  abel
end MWZ.External
