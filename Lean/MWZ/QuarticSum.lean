module
public import MWZ.QuarticControl
/-! Integrate the exact split before passing to the hierarchy limit. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}


def total (e B : ℝ) (F : Bool → Wave) := val e B (F true) + val e B (F false)
def whole (p : Model) (e B k : ℝ) := total e B (fun a => kernel p a k)
def background (p : Model) (e B : ℝ) := total e B (base p)
def coeff (p : Model) (e B v : ℝ) := total e B (fun a => env p a v)
def remainder (p : Model) (P : Bool → Wave) (e B k : ℝ) := total e B (fun a => err p P a k)
def center (p : Model) (e B k : ℝ) :=
  (whole p e B k - limUnder pos0 (whole p e B)) / R p k

lemma integrate_split {F U V W Z : Wave} (r x y : ℂ)
    (u : IntegrableOn (fun t => damp e t * U t) (Iic B))
    (v : IntegrableOn (fun t => damp e t * V t) (Iic B))
    (w : IntegrableOn (fun t => damp e t * W t) (Iic B))
    (z : IntegrableOn (fun t => damp e t * Z t) (Iic B))
    (h : ∀ t≤B, F t = U t + r * (x * V t + y * W t + Z t)) :
    val e B F = val e B U + r * (x * val e B V + y * val e B W + val e B Z) := by
  have m := ((v.const_mul x).add (w.const_mul y)).add z
  unfold val
  erw [← integral_const_mul,← integral_const_mul,← integral_add (v.const_mul x) (w.const_mul y),
    ← integral_add ((v.const_mul x).add (w.const_mul y)) z,← integral_const_mul,
    ← integral_add u (m.const_mul r)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  simp only [Pi.add_apply,h t ht]
  ring

variable (hp : External.Physical p P) (he : 0<e) (hb : B<0)
include hp he hb

lemma sum_split (hk : k∈small) :
    whole p e B k = background p e B + R p k *
      (tone p.m k * coeff p e B p.m + tone (-p.m) k * coeff p e B (-p.m) +
        remainder p P e B k) := by
  have l (a : Bool) := integrate_split (F:=kernel p a k) (R p k) (tone p.m k) (tone (-p.m) k)
    ((base_family a hp).integrable he hb hk) ((env_family a p p.m).integrable he hb hk)
    ((env_family a p (-p.m)).integrable he hb hk) ((err_family a hp).integrable he hb hk)
    (fun _ h => split a hp hk.1 (h.trans_lt hb))
  unfold whole background coeff remainder total
  rw [l true,l false]
  ring

lemma sum_error : Tendsto (remainder p P e B) pos0 (𝓝 0) := by
  have z := (past_error true hp he hb).add (past_error false hp he hb)
  rw [zero_add] at z
  exact z

lemma whole_zero : Tendsto (whole p e B) pos0 (𝓝 (background p e B)) := by
  have m (v : ℝ) := (External.vanishes v External.vanish_power).mul_const (coeff p e B v)
  have r := (((m p.m).add (m (-p.m))).add (External.vanish_power.mul
    (sum_error hp he hb)))
  simp only [zero_mul,zero_add] at r
  have u := (External.vanishes p.l r).const_add (background p e B)
  rw [add_zero] at u
  apply u.congr'
  filter_upwards [eventually_small] with k hk
  rw [sum_split hp he hb hk,R,External.scale p hk.1,tone,tone]
  ring

theorem expansion :
    Tendsto (fun k => center p e B k -
      (tone p.m k * coeff p e B p.m + tone (-p.m) k * coeff p e B (-p.m))) pos0 (𝓝 0) := by
  apply (sum_error hp he hb).congr'
  filter_upwards [eventually_small] with k hk
  rw [center,(whole_zero hp he hb).limUnder_eq,sum_split hp he hb hk,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (R_ne p hk.1),add_sub_cancel_left]
end MWZ.Quartic
