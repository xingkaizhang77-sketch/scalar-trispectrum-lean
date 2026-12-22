module
public import MWZ.ExchangeDiffTransfer
/-! Recover the undamped value at two comparable closing surfaces.
Only positive rates enter the real-axis bound. The high order on the
ray compensates for the possible cost of the conformal volume. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Window

def costBound (M : ℕ) (A B : ℝ) :=
  2^M * (A * (M:ℝ)^23) + (B+B)*(2^M * (2:ℝ)^12)

lemma cost_nonneg (M : ℕ) {A B : ℝ} (a : 0≤A) (b : 0≤B) :
    0≤costBound M A B := by unfold costBound; positivity

variable {x y s e t A B : ℝ} {M : ℕ}
lemma ray_factor (hM : M=192*12+1)
    (ht : 0<t) (h : t^192=x) (hx : 0<x) (hxy : x≤2*y) (he : 0<e) (hu : e≤t) :
    (2*e)^M/y^12 ≤ 2^M * (2:ℝ)^12*t := by
  have hy : 0<y := by linarith
  rw [div_le_iff₀ (by positivity),mul_pow]
  have b : e^M≤(2*y)^12*t := calc
    e^M ≤ t^M := pow_le_pow_left₀ he.le hu M
    _ = x^12*t := by rw [hM,pow_succ,pow_mul,h]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hxy 12) ht.le
  apply (mul_le_mul_of_nonneg_left b (show 0≤(2:ℝ)^M by positivity)).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

lemma axis_factor (h : t^24=x^((1:ℝ)/8)) (ht : 0<t) (hs : 0<s) (hs' : s≤1)
    (hM : 0<(M:ℝ)) (he : t/M ≤ e) :
    Tilt.rate s e * x^((1:ℝ)/8) ≤ (M:ℝ)^23*t := by
  have hy : 0<t/M := by positivity
  have b : s^2 ≤ 1 := pow_le_one₀ hs.le hs'
  rw [Tilt.rate,← h]
  apply (mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (pow_le_pow_left₀ hy.le he 23)).trans
      (div_le_div_of_nonneg_right b (by positivity)))
    (show 0≤t^24 by positivity)).trans
  rw [div_pow,one_div,inv_div,pow_succ t 23]
  field_simp
  exact le_rfl

theorem two_surface (hM : M=192*12+1) (ha : 0≤A) (hb : 0≤B)
    (hs : 0<s) (hs' : s≤1) (hy : 0<y) (hyx : y≤x) (hxy : x≤2*y) (hx : x≤1)
    (F G : ℝ → ℂ)
    (u : ∀ e : ℝ, 0<e → e≤1 → ‖F e - G e‖ ≤ A*Tilt.rate s e*x^((1:ℝ)/8))
    (f : ∀ e : ℝ, 0≤e → M*e≤1 → ‖diff e F M 0‖ ≤ B*((2*e)^M/x^12))
    (g : ∀ e : ℝ, 0≤e → M*e≤1 → ‖diff e G M 0‖ ≤ B*((2*e)^M/y^12)) :
    ‖F 0-G 0‖ ≤ costBound M A B*x^((1:ℝ)/192) := by
  have hx' := hy.trans_le hyx
  have hm : 1≤(M:ℝ) := by exact_mod_cast (by omega : 1≤M)
  have m := zero_lt_one.trans_le hm
  let t := x^((1:ℝ)/192)
  have z : 0<t := Real.rpow_pos_of_pos hx' _
  have l : t≤1 := Real.rpow_le_one hx'.le hx (by norm_num)
  have h : t^192=x := by
    unfold t
    rw [← Real.rpow_mul_natCast hx'.le,show 1/(192:ℝ)*↑(192:ℕ) = 1 by norm_num,Real.rpow_one]
  have j : t^24=x^((1:ℝ)/8) := by
    unfold t
    rw [← Real.rpow_mul_natCast hx'.le]
    norm_num
  let e := t/M
  have a : 0<e := by unfold e;positivity
  have b : e≤t := div_le_self z.le hm
  have c : (M:ℝ)*e≤1 := by unfold e; rwa [mul_div_cancel₀ _ m.ne']
  have axis : ∀ d : ℝ, e≤d → d≤1 → ‖F d-G d‖ ≤ A*((M:ℝ)^23*t) := by
    intro d hd hd'
    rw [← mul_assoc]
    apply (u d (a.trans_le hd) hd').trans
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (axis_factor j z hs hs' m hd) ha
  have close := extrapolate (fun r => F r-G r) a.le c (by positivity) axis
  rw [diff_sub] at close
  have q := (f e a.le c).trans (mul_le_mul_of_nonneg_left
    (ray_factor hM z h hx' (show x≤2*x by linarith) a b) hb)
  have r := (g e a.le c).trans (mul_le_mul_of_nonneg_left (ray_factor hM z h hx' hxy a b) hb)
  have v := (norm_sub_le _ _).trans (add_le_add q r)
  apply (norm_le_norm_sub_add (F 0-G 0) (diff e F M 0-diff e G M 0)).trans
  apply (add_le_add close v).trans
  change _ ≤ costBound M A B*t
  unfold costBound
  exact le_of_eq (by ring)
end MWZ.ExchangeDiff
