module
public import MWZ.ShoreJump
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The mixing tail at a very early time costs two powers of the current time. The heavy powers are kept at both ends. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a : Bool) (v : ℝ)

open MWZ.Window.Late Clock.BD.Schlafli
include hl eq in
lemma sharp (d : Bool) :
    ∃ C : ℝ, 0≤C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      ‖Branch.selected p q k l y v a true d t‖ ≤ C*t := by
  obtain ⟨R⟩ := available p
  have g := all_legs R.ha R.j R.hb R.k one_pos hl hl
  have f : Band (mag l) (mag l) k := ⟨eq.ge,eq.le⟩
  let C := costV p 1 (legCost (mag l) (mag l) R.a R.b 1)
  have c : 0≤C := by unfold C costV;have := g.pos;positivity
  refine ⟨C*|R.v|,by positivity,fun t ht => ?_⟩
  have h := ht.1
  have n := neg_lt_zero.mpr h
  have j : ‖massive (!d) (mag l) p.m t‖ ≤ r 1 (-t)^6 * |R.v| := by
    have z := (R.h.2 _ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hl) n)).1
    have m : ‖BD.Schlafli.mode (mag l) p.m (-t)‖ ≤ r 1 (-t)^6 * |R.v| := by
      rw [BD.Schlafli.mode,norm_mul,mode_weight one_pos n,Real.one_rpow,one_mul]
      exact mul_le_mul_of_nonneg_left (z.trans (le_abs_self _)) (by positivity)
    cases d <;> simpa [massive] using m
  have f₁ : ‖mid p k (-t) a‖ ≤ C * r 1 (-t)^8 := mid_ok one_pos g f ⟨neg_le_neg ht.2,n⟩ p a
  have f₂ : ‖Bulk.power (Δ v) (-t)‖ ≤ r 1 (-t)^6 := by
    simpa using Tilt.power_norm v le_rfl n
  have h₁ : ∑ z, Branch.mask a z * Past.vertex p k l q y v true t z =
      mid p k (-t) a * Bulk.power (Δ v) (-t) := by
    cases a <;> simp [Branch.mask,Past.vertex]
  simp only [Branch.selected,ite_true,h₁,norm_mul,jac,norm_inv,norm_pow,norm_real,Real.norm_of_nonneg h.le]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul f₁ f₂ (norm_nonneg _) (by positivity))
    (by positivity : 0 ≤ (t^4)⁻¹)) j (norm_nonneg _) (by positivity)).trans
  have u : r 1 (-t)^4 = t := by simpa using (r4 one_pos n).symm
  have m : r 1 (-t)^8*r 1 (-t)^6*r 1 (-t)^6 = t^5 := by
    conv_rhs => rw [← u]
    ring
  field_simp
  exact le_of_eq (by linear_combination C * |R.v| * m)

variable {β : ℝ} {f g : Wave} (A : Early β f) {b c : ℝ}

include A in
lemma wing_norm {C : ℝ} (hp : 0≤C) (h : ∀ z ∈ Ioc (0:ℝ) 1, ‖g z‖ ≤ C*z)
    (hc : -1≤c) (ht : c<0) :
    ‖OpenEnd.endpoint A g true b c‖ ≤ ‖A.tailLimit 1‖ * C * c^2 := by
  rw [wing_none A g hc]
  let q := ‖A.tailLimit 1‖*C
  have k : 0≤q := by unfold q;positivity
  have j : IntegrableOn (fun _ : ℝ => q*(-c)) (Ioc (0:ℝ) (-c)) := by
    exact continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have u := j.integrable_indicator measurableSet_Ioc
  have r : IntegrableOn ((Ioc (0:ℝ) (-c)).indicator (fun _ => q*(-c))) (Ioc (0:ℝ) 1) :=
    u.integrableOn
  apply (norm_integral_le_of_norm_le r ?_).trans
  · rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr
        (Ioc_subset_Ioc le_rfl (show -c≤1 by linarith)),setIntegral_const,Real.volume_real_Ioc_of_le
        (neg_pos.mpr ht).le,smul_eq_mul]
    exact le_of_eq (by unfold q;ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  by_cases i : z ∈ OpenEnd.strip b c true
  · have m : z < -c := by simp [OpenEnd.strip,Rate.low] at i; linarith [i.2]
    rw [indicator_of_mem i,indicator_of_mem (show z ∈ Ioc (0:ℝ) (-c) from ⟨hz.1,m.le⟩),
        norm_mul,show q = ‖A.tailLimit 1‖*C from rfl,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h z hz).trans (mul_le_mul_of_nonneg_left m.le hp)) (norm_nonneg _)
  rw [indicator_of_notMem i,norm_zero]
  exact indicator_nonneg (fun _ _ => mul_nonneg k (neg_pos.mpr ht).le) _
end MWZ.Shore
