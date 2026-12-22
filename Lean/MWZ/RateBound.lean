module
public import MWZ.RateSplit
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Uniform control of the two switch prescriptions. Both vertices use the same future time. The current may be required to occur later than a separate remote time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rate
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Past
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)

def amount (k l : Vec) (d e : ℝ) :=
  mass p q y a₀ v k l true e + mass p q y a₀ v k l false e +
    ∫ t, capped p q y a₀ v k l d e t ∂space

lemma positive (k l : Vec) (d e : ℝ) : 0 ≤ amount p q y a₀ v k l d e :=
  add_nonneg (add_nonneg (mass_pos _ _ _ _ _ _ _ _ _) (mass_pos _ _ _ _ _ _ _ _ _))
    (integral_nonneg fun _ => by unfold capped cap; positivity)

include hl eq in
theorem amount_limit {d : ℝ} (hd : 0<d) :
    Tendsto (amount p q y a₀ v k l d) pos0 (𝓝 0) := by
  have h := ((mass_limit p hl eq q y a₀ v true).add
    (mass_limit p hl eq q y a₀ v false)).add (cap_limit p hl eq q y a₀ v hd)
  rw [zero_add,zero_add] at h
  exact h

include hl eq in
theorem bound {d e : ℝ} (hd : 0<d) (he : 0<e) (he' : e≤1) (b c : ℝ) (o : Bool) :
    weight d c o * ‖∫ t in domain b c o, Branch.mixedTest p k l q y a₀ v e t ∂space‖ ≤
      amount p q y a₀ v k l d e := by
  let F := (domain b c o).indicator (Branch.mixedTest p k l q y a₀ v e)
  have g : Integrable F space :=
    (Branch.mixed_diff p (eq.symm ▸ hl) hl q y a₀ he he').1.indicator (domain_ms _ _ _)
  have u := weights hd c o
  have a : ‖∫ t in free o, F t ∂space‖ ≤
      mass p q y a₀ v k l true e + mass p q y a₀ v k l false e := by
    have r := region_le p hl eq q y a₀ v b c o false (by simp) he he'
    cases o
    · have i : Disjoint (Past.wedge true) (Past.wedge false) := by
        rw [disjoint_left]
        simp only [Past.wedge,ite_true,Bool.false_eq_true,ite_false,mem_ofPred_eq,max_lt_iff]
        exact fun t x z => not_lt_of_ge x.1.le z.1
      rw [free,ite_eq_right Bool.false_ne_true,
        setIntegral_union i (wedge_meas false) g.integrableOn g.integrableOn]
      exact (norm_add_le _ _).trans (add_le_add
        (region_le p hl eq q y a₀ v b c false true (by simp) he he') r)
    exact r.trans (le_add_of_nonneg_left (mass_pos _ _ _ _ _ _ _ _ _))
  have m : weight d c o * ‖∫ t in (free o)ᶜ, F t ∂space‖ ≤
      ∫ t, capped p q y a₀ v k l d e t ∂space := by
    rw [← integral_indicator (free_ms o).compl]
    have r := norm_integral_le_integral_norm (μ:=space) (((free o)ᶜ).indicator F)
    apply (mul_le_mul_of_nonneg_left r u.1.le).trans
    rw [← integral_const_mul]
    refine integral_mono_ae ((g.indicator (free_ms o).compl).norm.const_mul _)
      (cap_int p hl eq q y a₀ v hd he he') ?_
    filter_upwards [Tilt.support 2] with t ht
    exact rest p q y a₀ v k l hd e b c o ht
  rw [← integral_indicator (domain_ms b c o)]
  change weight d c o * ‖∫ t, F t ∂space‖ ≤ _
  rw [← integral_add_compl (free_ms o) g]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) u.1.le).trans
  rw [mul_add]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) u.2).trans a) m
end MWZ.Rate
