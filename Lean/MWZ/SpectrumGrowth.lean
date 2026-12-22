module
public import MWZ.SpectrumMass
/-! Control the weights uniformly as the late surface moves. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Spectrum
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Span
variable {n : ℕ} {F G : Times n → ℂ}

def Uniform (F : Times n → ℂ) :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ t, ∀ b : ℝ, b < 0 → t ∈ region b n → ‖F t‖ ≤ C * rad t ^ d

lemma Uniform.const (z : ℂ) : Uniform (fun _ : Times n => z) :=
  ⟨‖z‖,0,norm_nonneg _,by simp⟩

lemma Uniform.growth (u : Uniform F) {b : ℝ} (hb : b < 0) : Growth b F := by
  obtain ⟨C,d,c,t⟩ := u
  exact ⟨C,d,c,fun y => t y b hb⟩

lemma Uniform.mul (f : Uniform F) (g : Uniform G) : Uniform (fun y => F y * G y) := by
  obtain ⟨C,d,c,u⟩ := f
  obtain ⟨B,k,a,v⟩ := g
  refine ⟨C*B,d+k,by positivity,fun t b hb ht => ?_⟩
  have := pos t
  rw [norm_mul]
  exact (mul_le_mul (u t b hb ht) (v t b hb ht) (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add];ring)

variable {j : Vec} (p : Model) (hj : 0 < mag j)
include hj in
lemma hard_prop (a : Signs 2) :
    Uniform (fun y => Window.prop p j a y 0 1) := by
  obtain ⟨P⟩ := available p
  refine ⟨P.v^2,3,by positivity,fun y b hb hy => ?_⟩
  have l := pos y
  have i := inside hb hy 0
  have k := inside hb hy 1
  apply (all_hard P.h P.hv l _ hj _ i _ k (a 0) (a 1)).trans
  rw [mul_comm (P.v^2)]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (rp l k.2).le (ru l k))).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (rp l i.2).le (ru l i)))

include hj in
lemma ext_leg (r : Fin n) (f a : Bool) :
    Uniform (fun y => Window.external j f a (y r)) := by
  obtain ⟨A,ha,u⟩ := all_unit true
  obtain ⟨B,hk,v⟩ := all_unit false
  let k := mag j
  have z : 0 < k := hj
  refine ⟨legCost k k A B 1,2,(all_legs ha u hk v one_pos z z).pos,fun y b hb hy => ?_⟩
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


lemma inserted (v : Source) (a : Bool) (r : Fin n) :
    Uniform (fun y => ins p v a (y r)) := by
  obtain ⟨C,d,c,t⟩ := Span.vertex (b := 0) p v a r
  refine ⟨C,d,c,fun y b hb h => t y ?_⟩
  exact fun i _ => (show y i ≤ b from h i (mem_univ _)).trans hb.le

lemma power (r : Fin n) (v : ℝ) : Uniform (fun t => Bulk.power (Δ v) (t r)) := by
  refine ⟨1,2,one_pos.le,fun y b hb h => ?_⟩
  have u := (inside hb h r).2
  have g := Span.env y r u
  change ‖Bulk.power (Δ v) (y r)‖ ≤ 1 * rad y ^ 2
  rw [one_mul,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr u)]
  rw [Trace.envelope,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr u)] at g
  simpa only [Δ,ix,add_re,mul_re,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using g

variable {i : Vec} (hi : 0 < mag i) (q : Bool)
include hi hj

lemma direct_growth (x : Option Bool) (a : Signs 1) :
    Uniform (Split.direct p i j q x a) :=
  (((Uniform.const 2).mul (inserted p (.charged q x i j) (a 0) 0)).mul
    (ext_leg hi 0 (timeFlag x) (a 0))).mul (ext_leg hj 0 (timeFlag x) (a 0))

lemma mixed_growth (x : Bool) (a : Signs 2) :
    Uniform (Split.mixed p i j q x a) :=
  ((((inserted p .current (a 0) 0).mul (inserted p (.mixing q x) (a 1) 1)).mul
    (ext_leg hi 0 true (a 0))).mul (ext_leg hj 1 x (a 1))).mul (hard_prop p hj a)
end MWZ.Spectrum
