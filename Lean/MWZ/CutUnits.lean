module
public import MWZ.CutScale
open Complex MeasureTheory Filter Set Clock Clock.Bulk Clock.InIn
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace MWZ.Window.Split
open MWZ.Ray
variable (w : Cutoffs) (p : Model) {i j : Vec} (q a : Bool) (v : ℝ)

def correction (i j : Vec) (q a : Bool) (v t : ℝ) :=
  let r := mag j
  (-1/(t:ℂ))^4 * Bulk.power (ix (freq p q)) t * Bulk.power (Δ v) t *
    ((mag (i+j):ℂ)^2/2 * (endpoint p q v).v * (t:ℂ)^2 * ((Dyson.leg r a).f t)^2)

def scaled (r : ℝ) (q a : Bool) (v t : ℝ) :=
  let E := endpoint p q v
  2*(r:ℂ) * extNorm r ^ 2 * (2*(r:ℂ))^(-s E.w) *
    Ray.density E (I*MWZ.sign a) (2*(r:ℂ)*(-t))

def physicalPart (i j : Vec) (q a : Bool) (v : ℝ) :=
  I * MWZ.sign a * ∫ t in w.a..w.b,
    scaled p (mag j) q a v t - correction p i j q a v t

theorem physical_eq (hj : 0 < mag j) (eq : mag i = mag j) :
    volumePart w p i j q a v = physicalPart w p i j q a v := by
  let W := w.window (freq p q) v
  let U := Dyson.leg (mag j) a
  let E := endpoint p q v
  have h1 := (W.int (U.cf.mul U.cf)).const_mul E.u
  have h2 := (W.int (ccross U U (scalar i j))).const_mul E.v
  unfold volumePart contact gradient physicalPart
  dsimp only [Bulk.Window.avg]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h1 h2]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have hn : t < 0 := mem_Iio.mp (W.neg ht)
  have l := physical_density E (freq p q) v rfl hj hn a
  dsimp only [scaled,correction]
  rw [← l]
  have d := spatial eq E a t
  simp only [rhs,W,Cutoffs.window,Pi.mul_apply]
  rw [show current E (mag j) (-(mag j)^2) a t =
      current E (mag j) (scalar i j) a t +
      (mag (i+j):ℂ)^2/2 * E.v * (t:ℂ)^2 * ((Dyson.leg (mag j) a).f t)^2 from
      (eq_sub_iff_add_eq.mp d).symm]
  simp only [Ray.current,E]
  ring

def physicalHalf (s : ℝ) (i j : Vec) (q : Bool) :=
  weighted s p.m (physicalPart w p i j q) + weighted s p.m (edgePart w p i j q)

theorem physical_all (hw : w.a ≤ w.b) {k : Mom} {s : ℝ} (hs : 0 < s)
    (hj : 0 < mag (k 1)) (hl : 0 < mag (k 3)) (h : mag (k 0) = mag (k 1))
    (g : mag (k 2) = mag (k 3)) :
    halves w p s k = sew (physicalHalf w p s) k (flipAt k) +
      if mag (k 0)+mag (k 1) = mag (k 2)+mag (k 3) then tie w p s k else 0 := by
  rw [reduce_all w p hw hs hj hl h g]
  have e {u v : Vec} (hv : 0 < mag v) (f : mag u = mag v) (c : Bool) :
      evaluated w p s u v c = physicalHalf w p s u v c := by
    have z : volumePart w p u v c = physicalPart w p u v c :=
      funext fun b => funext fun x => physical_eq w p c b x hv f
    rw [evaluated,z,physicalHalf]
  simp only [sew,e hj h,e hl g]
end MWZ.Window.Split
