module
public import MWZ.InclineEdge
import all Clock.BDModeArcs
import all Clock.SoftRetardedContour
import all Clock.SoftRetardedMatch
/-! Both Wightman moments, continued along mirror rays ending at the same finite real time. The upper Wronskian is subtracted once. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Incline
open Clock.BD Clock.BD.Schlafli Clock.Bulk.SoftRetarded

open MWZ.Window MWZ.Window.Split
variable (p : Model) {k : ℝ} (H : Vacuum k p.m) (q y : Bool)

lemma flip_src {t : ℝ} (ht : t < 0) :
    conj (Split.source p k (!q) y false t) = Split.source p k q y true t := by
  have h : conj (Bulk.power (ix (Split.freq p (!q))) t) = Bulk.power (ix (Split.freq p q)) t := by
    have z : ix (Split.freq p q) = conj (ix (Split.freq p (!q))) := by
      cases q <;> simp [Split.freq,ix]
    rw [Bulk.power,Bulk.power,z,cpow_conj _ _
      (by rw [arg_ofReal_of_nonneg (neg_nonneg.mpr ht.le)];exact Real.pi_ne_zero.symm),conj_ofReal]
  have e : conj (srcCoef p (!q) y) = srcCoef p q y := by cases q <;> simp [srcCoef,Window.charge]
  simp only [Split.source,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,map_mul,e,h]
  cases y <;> simp [vel,Dyson.leg,Dyson.branchSign,Bulk.external,Bulk.light,plane,extNorm,←exp_conj,map_ofNat]

lemma reverse_edge (a b : ℝ) :
    (∫ t in timeAt k b..timeAt k a, density H.v (Split.source p k q y true) t) =
    I * conj (∫ t in timeAt k b..timeAt k a, density H.u (Split.source p k (!q) y false) t) := by
  have cj (f : Wave) (u v : ℝ) : conj (∫ t in u..v, f t) = ∫ t in u..v, conj (f t) := by
    simp only [intervalIntegral,map_sub,integral_conj]
  rw [cj,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have n : t < 0 := negInterval (time_lt H.pos b) (time_lt H.pos a) ht
  simp only [density,map_div₀,map_mul,map_pow,conj_ofReal,Vacuum.v,flip_src p q y n]
  ring

def upper (p : Model) (k : ℝ) (q y : Bool) (θ a b : ℝ) :=
  normal p k q y * path (Flux.chem p q) p.m y θ a b
def main (s : Bool) (θ a b : ℝ) :=
  if s then I * conj (upper p k (!q) y θ a b) -
               bracket (Flux.field p q y k) H.v H.dv (timeAt k a)
  else upper p k q y θ a b - bracket (Flux.field p q y k) H.u H.du (timeAt k a)
def corner (p : Model) (k : ℝ) (q y : Bool) (θ b : ℝ) :=
  normal p k q y * arcPart (Flux.chem p q) p.m y b θ

lemma separate {θ : ℝ} (hθ : θ ∈ angles) (a b : ℝ) :
    upper p k q y θ a b =
      (∫ t in timeAt k b..timeAt k a, density H.u (Split.source p k q y false) t) +
      corner p k q y θ b := by
  rw [real_edge p H,upper,straighten _ p.m (Action.mu_pos p.principal).ne' y hθ,mul_add,corner]

lemma both (s : Bool) {θ : ℝ} (hθ : θ ∈ angles) (a b : ℝ) :
    main p H q y s θ a b =
    ((∫ t in timeAt k b..timeAt k a, density (if s then H.v else H.u) (Split.source p k q y s) t) -
      bracket (Flux.field p q y k) (if s then H.v else H.u) (if s then H.dv else H.du) (timeAt k a)) +
    (if s then I * conj (corner p k (!q) y θ b) else corner p k q y θ b) := by
  cases s <;> simp only [main,ite_true,Bool.false_eq_true,ite_false,separate p H _ _ hθ]
  · ring
  · rw [reverse_edge,map_add];ring
end MWZ.Incline
