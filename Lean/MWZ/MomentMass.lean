module
public import MWZ.MomentAll
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

variable (W : Cutoffs) {h θ k r s : ℝ} (hh : 0<h) (hu : h≤1)
include hh in
lemma volume (n : ℕ) :
    mass (Span.phys W hh) n = h⁻¹^(3*n) * mass W n := by
  have t := Tie.scale hh W.hb (fun _ : Times n => (1:ℂ))
  have := Span.total W.hb
  have := Span.total (mul_neg_of_pos_of_neg hh W.hb)
  simp only [integral_const,real_smul,mul_one,← ofReal_inv,← ofReal_pow,← ofReal_mul,
    ofReal_inj] at t
  exact t
include hh hu in
lemma scaled_vol :
    volumeBound (Span.phys W hh) ≤ h⁻¹^12 * volumeBound W := by
  have g {n : ℕ} (j : n≤4) : mass (Span.phys W hh) n ≤ h⁻¹^12 * mass W n := by
    rw [volume]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_inv₀ hh |>.mpr hu) (by omega)) (mass_nn _ _)
  simp only [volumeBound,mul_add]
  exact add_le_add (add_le_add (g (by decide)) (g (by decide))) (g (by decide))

open MWZ.Probe MWZ.Moving
def limitSize (W : Cutoffs) (k r : ℝ) := max k r*(-W.b)
variable (hk : 0<k) (hr : 0<r)
include hk hr hh hu in
lemma scene (hs : 0<s) (hs' : s≤min k r/4) :
    Scene (min k r) (limitSize W k r) (Span.phys W hh) h (Geometry.quad k (r/h) s) := by
  have m := lt_min hk hr
  have t : r ≤ r/h := (le_div_iff₀ hh).mpr (mul_le_of_le_one_right hr.le hu)
  have l : s≤min k (r/h) := le_trans (by linarith : s≤min k r) (min_le_min_left k t)
  obtain ⟨a,b,c,d⟩ := Geometry.lengths hk (div_pos hr hh) (s:=s) ⟨hs.le,by linarith⟩
  change mag (Geometry.quad k (r/h) s 0) = k at a
  change mag (Geometry.quad k (r/h) s 2) = r/h at c
  have y := neg_pos.mpr W.hb
  have u : h*(r/h)=r := by field_simp
  refine ⟨m,hh,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (min_le_left _ _).trans_eq a.symm
  · exact ((min_le_right k r).trans t).trans_eq c.symm
  · exact b.trans a.symm
  · exact d.trans c.symm
  · rw [a,limitSize]
    change k * (-(h*W.b)) ≤ _
    rw [← mul_neg,mul_left_comm]
    exact (mul_le_of_le_one_left (by positivity) hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) y.le)
  · rw [c,limitSize]
    change r/h * (-(h*W.b)) ≤ _
    rw [← mul_neg,← mul_assoc,mul_comm (r/h),u]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) y.le
  · right;rw [c,u];exact min_le_right _ _

def Estimate (n : ℕ) (F : Cutoffs → ℝ → ℝ → ℝ → ℂ) :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ {h} (hh : 0<h), h≤1 → ∀ {d : ℝ}, 0≤d →
    ‖diff d (F (Span.phys W hh) h s) n 0‖ ≤ h⁻¹^12*((2*d)^n*C)

variable (ht : Allowed θ θ) (p : Model) (n : ℕ)
include hk hr ht in
lemma uniform :
    Estimate W n (fun X h t d => Sector.sum X θ p (Geometry.quad k (r/h) t) t 0 (d/h) collapsed) := by
  obtain ⟨C,c,u⟩ := channel (κ:=min k r) (L:=limitSize W k r) ht p n (S:=collapsed) (fun _ i => i)
  refine ⟨volumeBound W*C,mul_nonneg (volume_nn _) c,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hk hr) (by norm_num : (0:ℝ)<4))] with s hs
  intro h hh hu d hd
  apply (u .right (scene W hh hu hk hr hs.1 hs.2.le) hs.1 hs.2.le hd).trans
  apply (mul_le_mul_of_nonneg_right (scaled_vol W hh hu) (by positivity : 0≤(2*d)^n*C)).trans
  exact le_of_eq (by ring)

end MWZ.Moment

