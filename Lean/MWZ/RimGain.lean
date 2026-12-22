module
public import MWZ.MomentEffects
public import MWZ.ShorePaper
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

variable {L x y s m D d U V H : ℝ} {f g : EndPt}

def liftEnd (L t : ℝ) (f : EndPt) : EndPt := fun b => (r L t:ℂ)^8 * f b
def Boost (L x t U : ℝ) (f : EndPt) := Endpoint (r L x) (U * r L x^7) (liftEnd L t f)

lemma center (l : 0<L) (hx : x ∈ Ico (-L) 0) (a : Endpoint (r L x) U f) :
    Boost L x x U f := by
  have z := (rp l hx.2).le
  have u := a.pos
  have e : r L x^8 ≤ r L x^7 := pow_le_pow_of_le_one z (ru l hx) (by decide)
  refine ⟨by positivity,fun i => ?_,?_⟩
  · rw [liftEnd,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg z,mul_comm U]
    exact mul_le_mul e (a.bound i) (norm_nonneg _) (by positivity)
  simp only [liftEnd,← Finset.mul_sum,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg z]
  exact (mul_le_mul e a.cancel (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

/-- A second difference on a mixing time pays for the two powers
required at the heavy endpoint, even when the two times are far apart. -/
lemma outer (l : 0<L) (h : Hard L m H) (hh : 0≤H) {k : ℝ} (hk : 0<k)
    (hx : x ∈ Ico (-L) 0) (hy : y ∈ Ico (-L) 0) (v : 0≤V)
    (j : ∀ a, ‖f a‖ ≤ V*r L x^8) (w : Leaf (r L y) U g) :
    Boost L x y (4*V*U*H*r L y^13) (half m k x y f g) := by
  have u := w.pos
  have px := (rp l hx.2).le
  have py := (rp l hy.2).le
  have z (a : Bool) : ‖liftEnd L y (half m k x y f g) a‖ ≤
      2*V*U*H*r L y^13*r L x^7*r L x^7 := by
    have k' (b : Bool) : ‖g b*rline (mode k m) x y a b‖ ≤ U*(H*r L x^6*r L y^6) := by
      rw [norm_mul]
      exact mul_le_mul (w.bound b) (h k hk x hx y hy a b) (norm_nonneg _) u
    simp only [liftEnd,half,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg py]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (j a) (boolnorm k') (norm_nonneg _)
      (by positivity)) (by positivity)).trans
    calc
      _ = 2*V*U*H*r L y^14*r L x^7*r L x^7 := by ring
      _ ≤ _ := by have cy : r L y^14 ≤ r L y^13 := pow_le_pow_of_le_one py (ru l hy) (by decide)
                  gcongr
  refine ⟨by positivity,fun a => (z a).trans ?_,(boolnorm z).trans (le_of_eq (by ring))⟩
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ px (ru l hx))).trans
    (by gcongr;norm_num)

end MWZ.Rim
