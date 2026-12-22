module
public import MWZ.MeanWindow
/-! Dilate the physical right momenta, the full massive mode and all light legs. -/
open Complex Set Filter Clock Clock.Bulk QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split
variable (p : Model) {i j : Vec} {t h : ℝ} (hh : 0 < h)
def up (h : ℝ) (v : Vec) : Vec := fun i => v i/h
def stretch {n : ℕ} (h : ℝ) (t : Times n) : Times n := fun i => h*t i

lemma dot (i j : Vec) (h : ℝ) : scalar (up h i) (up h j) = scalar i j / h^2 := by
  simp only [scalar,up,sq,div_mul_div_comm,Finset.sum_div]

include hh
lemma size (i : Vec) : mag (up h i) = mag i / h := by
  unfold mag
  rw [dot,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hh.le]

lemma pos {i : Vec} (hi : 0 < mag i) : 0 < mag (up h i) := by
  rw [size hh]
  exact div_pos hi hh

lemma scaled_leg (hi : 0 < mag i) (b y : Bool) (ht : t < 0) :
    Window.external (up h i) y b (h*t) =
      (h:ℂ)^(if y then 2 else 3 : ℕ) * Window.external i y b t := by
  have z := ofReal_ne_zero.mpr hh.ne'
  have s := ofReal_ne_zero.mpr hi.ne'
  have l := mul_neg_of_pos_of_neg hh ht
  have e : -I*((mag i:ℂ)/h)*Dyson.branchSign b*(h*t) =
      -I*mag i*Dyson.branchSign b*t := by field_simp
  cases y
  · simp only [Window.external,Bool.false_eq_true,ite_false,
      Dyson.external_eq (fun _ => mag (up h i)) (i := 0) (pos hh hi),
      Dyson.external_eq (fun _ => mag i) (i := 0) hi]
    simp only [size hh,Dyson.leg,Bulk.external,
      light,plane,extNorm,ofReal_mul,ofReal_div,e]
    field_simp
  · simp only [Window.external,ite_true,
      Dyson.slope_eq (fun _ => mag (up h i)) (i := 0) (pos hh hi) b l,
      Dyson.slope_eq (fun _ => mag i) (i := 0) hi b ht]
    simp only [size hh,Dyson.leg,Bulk.external,
      light,plane,extNorm,ofReal_mul,ofReal_div,e]
    field_simp

lemma mode (m : ℝ) (k : ℝ) (ht : t < 0) :
    BD.Schlafli.mode (k/h) m (h*t) = (h:ℂ)^(3/2:ℂ)*BD.Schlafli.mode k m t := by
  unfold BD.Schlafli.mode
  rw [expand _ hh ht,show -(k/h)*(h*t) = -k*t by field_simp,mul_assoc]

lemma mode_pair {x y : ℂ} :
    ((h:ℂ)^(3/2:ℂ)*x)*conj ((h:ℂ)^(3/2:ℂ)*y) = (h:ℂ)^3*(x*conj y) := by
  have f : (h:ℂ)^(3/2:ℂ) = ↑(h^((3:ℝ)/2)) := by rw [ofReal_cpow hh.le];push_cast;rfl
  have g : (h:ℂ)^(3/2:ℂ) * (h:ℂ)^(3/2:ℂ) = (h:ℂ)^3 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hh.ne'),show (3:ℂ)/2+3/2 = ↑(3:ℕ) by norm_num,cpow_natCast]
  rw [map_mul,show conj ((h:ℂ)^(3/2:ℂ)) = (h:ℂ)^(3/2:ℂ) by rw [f,conj_ofReal],← g]
  ring

lemma prop_scale (i : Vec) {n : ℕ} (a : Signs n) (y : Times n) (r s : Fin n)
    (hr : y r < 0) (hs : y s < 0) :
    prop p (up h i) a (stretch h y) r s = (h:ℂ)^3 * prop p i a y r s := by
  simp only [prop,Dline,heavy_eq,size hh,stretch,mode hh _ _ hr,mode hh _ _ hs,
    mul_lt_mul_iff_right₀ hh,mode_pair hh]
  rw [mul_comm (conj _) (_ * _),mode_pair hh,mul_comm (BD.Schlafli.mode _ _ _)]
  cases decide (y s < y r) <;> cases a r <;> cases a s <;> simp [propagator,mul_comm]
end MWZ.Mean
