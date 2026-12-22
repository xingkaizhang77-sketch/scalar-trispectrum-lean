module
public import MWZ.SectorFactors
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Real final surface, and a past endpoint that either returns to the real axis or remains tilted. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

variable (w : Cutoffs) (θ : ℝ) (a : Bool)
def ray : Path w where
  z i t := LogPlane.edge t + dir i θ * ↑(1-w.b/t)
  d i t := (t:ℂ)⁻¹ + dir i θ * ↑(w.b/t^2)
  der i t ht := by
    have h := ((hasDerivAt_const t w.b).div (hasDerivAt_id' t) (ht.2.trans_lt w.hb).ne).const_sub 1
    have u : HasDerivAt (fun x => 1-w.b/x) (w.b/t^2) t := by simpa [neg_div] using h
    exact (edge_der (ht.2.trans_lt w.hb)).add (u.ofReal_comp.const_mul _)
  cont i := by
    have c : ContinuousOn (fun t => w.b/t^2) (Icc w.a w.b) :=
      continuousOn_const.div (continuous_id.pow 2).continuousOn fun _ ht =>
        pow_ne_zero 2 (ht.2.trans_lt w.hb).ne
    exact ((straight w).cont i).add (continuousOn_const.mul (continuous_ofReal.comp_continuousOn c))

def path (d : Bool) := if d then bend w θ else ray w θ

lemma axis : ray w 0 = straight w := by
  simp [ray,dir,straight]

lemma position {t : ℝ} (ht : t ∈ Icc w.a w.b) (d : Bool) :
    let z := (path w θ d).z a t
    z.re = Real.log (-t) ∧ |z.im| ≤ |θ| := by
  have n := ht.2.trans_lt w.hb
  have u : 1-w.b/t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_iff_of_neg n).mpr (by simpa using ht.2)),
      sub_le_self _ (div_nonneg_of_nonpos w.hb.le n.le)⟩
  have h (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      (LogPlane.edge t + dir a θ * s).re = Real.log (-t) ∧ |(LogPlane.edge t + dir a θ * s).im| ≤ |θ| := by
    cases a <;> simp [LogPlane.edge,dir,abs_mul,abs_of_nonneg hs.1] <;>
      exact mul_le_of_le_one_right (abs_nonneg θ) hs.2
  cases d
  · exact h _ u
  · exact h _ (between w ht)

lemma jac_bound {t : ℝ} (ht : t ∈ Icc w.a w.b) (d : Bool) :
    ‖(path w θ d).jac a t‖ ≤ (1+|θ|) * ‖(eta ((path w θ d).z a t))^3‖ := by
  have n := ht.2.trans_lt w.hb
  have s : t*speed w t = w.b/t - t/w.a := by
    have m := w.ha.ne
    unfold speed; field_simp [n.ne]; ring
  have l : w.b/t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg_of_nonpos w.hb.le n.le,(div_le_iff_of_neg n).mpr (by simpa using ht.2)⟩
  have r : t/w.a ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg_of_nonpos n.le w.ha.le,(div_le_iff_of_neg w.ha).mpr (by simpa using ht.1)⟩
  have h (u : ℝ) (hu : |t*u| ≤ 1) :
      ‖(t:ℂ)^4*((t:ℂ)⁻¹ + dir a θ * u)‖ ≤ (1+|θ|)*|t|^3 := by
    have e := ofReal_ne_zero.mpr n.ne
    rw [show (t:ℂ)^4*((t:ℂ)⁻¹ + dir a θ * u) = (1+dir a θ * ↑(t*u)) * (t:ℂ)^3 by
      rw [ofReal_mul];field_simp, norm_mul,norm_pow,norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (norm_add_le _ _).trans
    have hd : ‖dir a θ‖ = |θ| := by cases a <;> simp [dir]
    rw [norm_one,norm_mul,hd,norm_real,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hu)
  rw [norm_pow,eta,norm_neg,norm_exp,(position w θ a ht d).1,Real.exp_log (neg_pos.mpr n),← abs_of_neg n]
  cases d
  · apply h (w.b/t^2)
    rw [show t*(w.b/t^2) = w.b/t by field_simp [n.ne],abs_of_nonneg l.1]
    exact l.2
  · apply h (speed w t)
    rw [s,abs_le]
    constructor <;> linarith [l.1,l.2,r.1,r.2]
end MWZ.Sector
