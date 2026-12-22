module
public import MWZ.TiltTotal
/-! Control the actual coefficient of each sign of the soft massive mode.
The sum over SK signs must be inside the absolute value. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Late
variable {n : ℕ} {p : Model} {d D L : ℝ} (R : Profile p)
  (hd : 0<d) (hD : 0<D) {i j : Vec} (hi : Band d D i) (hj : Band d D j)
  (q : Bool) (v : ℝ)

def signedEnd (v : ℝ) (G : Split.Weight n) (b : Fin n) (t : Times n) :=
  ∑ a, G a t * Bulk.power (Δ v) (t b)

lemma power_norm (l : 1 ≤ L) {x : ℝ} (h : x < 0) :
    ‖Bulk.power (Δ v) x‖ ≤ L^2*r L x^6 := by
  have t : 0<L := by linarith
  have y : ‖Bulk.power (Δ v) x‖ = ‖Bulk.power (3/2) x‖ := by
    rw [Bulk.power,Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr h),norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr h)];simp [Δ,ix]
  rw [y,mode_weight t h,← Real.rpow_natCast L 2]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le l (by norm_num))
    (by have := rp t h;positivity)

def armA (d D L : ℝ) := 2*R.leftCost d D L*L^2
def armB (d D L : ℝ) := R.armCost d D L*L^2

lemma arm_degrees (d D : ℝ) : Degree 8 (armA R d D) ∧ Degree 11 (armB R d D) := by
  let z := Degree.const
  have x := Degree.var
  have a : Degree 2 (legCost d D R.a R.b) :=
    (((z 2).mul ((z (1/(2*d^3)*(R.a+R.b)*D^2)).mul (x.pow 2))).add
      (((z (D^2)).mul x).mul (z (1/(2*d^3))))).add (z (1/(2*d^3)))
  have b : Degree 6 (R.leftCost d D) :=
    ((z _).mul ((z 2).mul (a.pow 2))).add ((z 2).mul
      ((((z _).mul (x.pow 2)).mul (z (D^2+1))).mul (a.pow 2)))
  have c : Degree 9 (R.armCost d D) :=
    (((z 4).mul (((z _).mul x).mul a)).mul
      (((z _).mul a).add ((z 2).mul (((z _).mul x).mul a)))).mul ((x.pow 3).mul (z _))
  exact ⟨((z 2).mul b).mul (x.pow 2),c.mul (x.pow 2)⟩

include hd hD hi hj in
lemma single (x : Option Bool) (l : 1≤L) (t : Times 1) (ht : ∀ u, t u ∈ Ico (-L) 0) :
    ‖signedEnd v (Split.direct p i j q x) 0 t‖ ≤ armA R d D L * majorant L t := by
  have lt : 0<L := by linarith
  have u := all_legs R.ha R.j R.hb R.k lt hd hD
  have b := (direct_ok lt hd u hi hj (ht 0) p q x).endpt (rp lt (ht 0).2).le (ru lt (ht 0))
  have s : signedEnd v (Split.direct p i j q x) 0 t =
      2*(∑ a, Window.Late.direct p q x i j (t 0) a)*Bulk.power (Δ v) (t 0) := by
    unfold signedEnd
    rw [splitSigns]
    simp only [emptySigns,Split.direct,Fin.cons_zero,Window.Late.direct,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [s,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left b.cancel (by norm_num))
    (power_norm v l (ht 0).2) (norm_nonneg _) (by have := b.pos; have := rp lt (ht 0).2;positivity)).trans
  simp only [armA,Profile.leftCost,majorant,Fin.prod_univ_one]
  exact le_of_eq (by ring)

include hd hD hi hj in
lemma double (x : Bool) (l : 1≤L) (t : Times 2) (ht : ∀ u, t u ∈ Ico (-L) 0) :
    ‖signedEnd v (Split.mixed p i j q x) 0 t‖ ≤ armB R d D L * majorant L t := by
  have lt : 0<L := by linarith
  have u := all_legs R.ha R.j R.hb R.k lt hd hD
  have c := u.pos
  have h := all_hard R.h R.hv lt
  have b := half_bound lt h (by positivity) (hd.trans_le hj.1) (ht 0) (ht 1)
    (by unfold costV;positivity) (mid_ok lt u hi (ht 0) p) (mix_ok lt u hj (ht 1) p q x)
  have s : signedEnd v (Split.mixed p i j q x) 0 t =
      (∑ a, Window.Late.half p.m (mag j) (t 0) (t 1) (mid p i (t 0)) (Window.Late.mix p q x j (t 1)) a) *
        Bulk.power (Δ v) (t 0) := by
    unfold signedEnd
    rw [split2,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Window.Late.half,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ins _ _ a _ * ins _ _ b _ * external _ _ a _ * external _ _ b _ *
        rline _ (t 0) (t 1) a b * _ = _
    unfold mid Window.Late.mix
    ring
  rw [s,norm_mul]
  apply (mul_le_mul b.cancel (power_norm v l (ht 0).2) (norm_nonneg _)
    ((norm_nonneg _).trans b.cancel)).trans
  simp only [armB,Profile.armCost,majorant,Fin.prod_univ_two]
  exact le_of_eq (by ring)
end MWZ.Tilt
