module
public import MWZ.SpanMeasure
/-! Polynomial bounds for individual, unaveraged SK weights, with the
actual massive propagator. The radius is the largest lookback time. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.Window MWZ.Window.Split MWZ.Window.Late
variable {n : ℕ} {F G : Times n → ℂ} {y : Times n} {b : ℝ}

def rad (y : Times n) : ℝ := 1 + ‖y‖
lemma pos (y : Times n) : 0 < rad y := by unfold rad; positivity
lemma big (y : Times n) : 1 ≤ rad y := le_add_of_nonneg_right (norm_nonneg _)
lemma size (y : Times n) (i : Fin n) : ‖y i‖ ≤ rad y :=
  (norm_le_pi_norm y i).trans (le_add_of_nonneg_left one_pos.le)
lemma inside (hb : b < 0) (hy : y ∈ region b n) (i : Fin n) : y i ∈ Ico (-rad y) 0 :=
  ⟨neg_le.mp ((neg_le_abs (y i)).trans (size y i)),(hy i (mem_univ i) : y i ≤ b).trans_lt hb⟩

def Growth (b : ℝ) (F : Times n → ℂ) :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ y ∈ region b n, ‖F y‖ ≤ C * rad y ^ d

lemma Growth.const (z : ℂ) : Growth b (fun _ : Times n => z) :=
  ⟨‖z‖,0,norm_nonneg _,by simp⟩

lemma Growth.mul (f : Growth b F) (g : Growth b G) : Growth b (fun y => F y * G y) := by
  obtain ⟨C,d,c,u⟩ := f
  obtain ⟨B,k,a,v⟩ := g
  refine ⟨C*B,d+k,by positivity,fun t ht => ?_⟩
  have := pos t
  rw [norm_mul]
  exact (mul_le_mul (u t ht) (v t ht) (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add];ring)

variable {j : Vec} (p : Model) (hj : 0 < mag j)
include hj in
lemma propagator (hb : b < 0) (a : Signs 2) :
    Growth b (fun y => Window.prop p j a y 0 1) := by
  obtain ⟨P⟩ := available p
  refine ⟨P.v^2,3,by positivity,fun y hy => ?_⟩
  have l := pos y
  have i := inside hb hy 0
  have k := inside hb hy 1
  apply (all_hard P.h P.hv l _ hj _ i _ k (a 0) (a 1)).trans
  rw [mul_comm (P.v^2)]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (rp l k.2).le (ru l k))).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (rp l i.2).le (ru l i)))

include hj in
lemma light_leg (hb : b < 0) (r : Fin n) (f a : Bool) :
    Growth b (fun y => Window.external j f a (y r)) := by
  obtain ⟨A,ha,u⟩ := all_unit true
  obtain ⟨B,hk,v⟩ := all_unit false
  let k := mag j
  have z : 0 < k := hj
  refine ⟨legCost k k A B 1,2,(all_legs ha u hk v one_pos z z).pos,fun y hy => ?_⟩
  apply ((all_legs ha u hk v (pos y) z z).size _ ⟨le_rfl,le_rfl⟩ _ (inside hb hy r) f a).trans
  let C := 1/(2*k^3)
  have hc : 0 < C := by unfold C;positivity
  have e := big y
  have x : rad y ≤ rad y ^ 2 := by nlinarith
  unfold legCost
  change 2*(C*(A+B)*k^2*rad y^2)+k^2*rad y*C+C ≤ _
  calc _ ≤ 2*(C*(A+B)*k^2*rad y^2)+k^2*rad y^2*C+C*rad y^2 := by
             have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x
               (sq_nonneg k)) hc.le
             exact add_le_add (add_le_add le_rfl m) (le_mul_of_one_le_right hc.le (e.trans x))
       _ = _ := by unfold C;ring
end MWZ.Span
