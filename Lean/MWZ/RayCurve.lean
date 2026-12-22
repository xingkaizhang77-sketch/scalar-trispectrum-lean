module
public import MWZ.RayMode
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Vary the angle at the initial endpoint, keeping the final endpoint on the real axis. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

structure Allowed (θ φ : ℝ) : Prop where
  pos : 0<θ
  small : θ≤1
  sector : θ<Real.pi
  lower : 5/6*θ ≤ φ
  upper : φ≤θ

variable (w : Cutoffs) (θ φ : ℝ)
def tilt (t : ℝ) := θ*(1-w.b/t) + (φ-θ)*((t-w.b)/w.a)
def derivY (t : ℝ) := θ*(w.b/t^2)+(φ-θ)/w.a
def curve : Path w where
  z a t := LogPlane.edge t + dir a (tilt w θ φ t)
  d a t := (t:ℂ)⁻¹ + dir a (derivY w θ φ t)
  der a t ht := by
    have h := (hasDerivAt_const t w.b).div (hasDerivAt_id' t) (ht.2.trans_lt w.hb).ne
    have j := (((hasDerivAt_id' t).sub_const w.b).div_const w.a).const_mul (φ-θ)
    have d : HasDerivAt (tilt w θ φ) (derivY w θ φ t) t := by
      apply (((h.const_sub 1).const_mul θ).add j).congr_deriv
      simp only [derivY,zero_mul,mul_one,zero_sub,neg_div,neg_neg]
      ring
    exact (edge_der (ht.2.trans_lt w.hb)).add (d.ofReal_comp.const_mul _)
  cont a := by
    have c : ContinuousOn (fun t => w.b/t^2) (Icc w.a w.b) :=
      continuousOn_const.div (continuous_id.pow 2).continuousOn fun _ ht =>
        pow_ne_zero 2 (ht.2.trans_lt w.hb).ne
    have p : ContinuousOn (derivY w θ φ) (Icc w.a w.b) :=
      (continuousOn_const.mul c).add continuousOn_const
    exact ((straight w).cont a).add (continuousOn_const.mul (continuous_ofReal.comp_continuousOn p))

lemma same : sameEnds (curve w θ φ) (ray w φ) := by
  intro a
  have ha := w.ha.ne
  have hb := w.hb.ne
  have i : tilt w θ φ w.a = φ*(1-w.b/w.a) := by unfold tilt;field_simp;ring
  have j : tilt w θ φ w.b = 0 := by simp [tilt,hb]
  simp [endpoints,curve,ray,i,j,hb,dir,mul_assoc]

lemma diag : curve w θ θ = ray w θ := by
  have a : (curve w θ θ).z = (ray w θ).z := by
    funext b t
    simp [curve,dir,tilt,ray,mul_assoc]
  have b : (curve w θ θ).d = (ray w θ).d := by
    funext i t
    simp [curve,dir,derivY,ray,mul_assoc]
  have ext : ∀ f g : Path w, f.z = g.z → f.d = g.d → f = g := by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h j
    cases h; cases j; rfl
  exact ext _ _ a b

lemma coordinates (a : Bool) (t : ℝ) :
    (curve w θ φ).z a t = Ray.onRay a (Real.log (-t)) (tilt w θ φ t) := by
  cases a <;> simp [curve,LogPlane.edge,dir,Ray.onRay,Ray.point,mul_comm I]

variable {θ φ} {t : ℝ} (h : Allowed θ φ)
include h
lemma range (ht : t∈Icc w.a w.b) :
    let y := tilt w θ φ t
    0 ≤ y ∧ y ≤ θ ∧ 5/6*θ*(w.b-t) ≤ -t*y ∧ -t*y ≤ θ*(w.b-t) := by
  have n := ht.2.trans_lt w.hb
  have j : 0≤t/w.a := div_nonneg_of_nonpos n.le w.ha.le
  have k : t/w.a≤1 := (div_le_iff_of_neg w.ha).mpr (by simpa using ht.1)
  have g : 0≤1-w.b/t := sub_nonneg.mpr ((div_le_iff_of_neg n).mpr (by simpa using ht.2))
  have l : 1-w.b/t≤1 := sub_le_self _ (div_nonneg_of_nonpos w.hb.le n.le)
  have c : tilt w θ φ t = (θ+(φ-θ)*(t/w.a))*(1-w.b/t) := by
    unfold tilt;field_simp [n.ne,w.ha.ne]
  have u := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.upper) j
  have v := mul_le_mul_of_nonpos_left k (sub_nonpos.mpr h.upper)
  have r : θ+(φ-θ)*(t/w.a) ≤ θ := by linarith
  have s : 5/6*θ ≤ θ+(φ-θ)*(t/w.a) := by linarith [h.lower]
  have p : 0 ≤ θ+(φ-θ)*(t/w.a) := by linarith [h.pos]
  have e : -t*tilt w θ φ t = (θ+(φ-θ)*(t/w.a))*(w.b-t) := by
    rw [c];field_simp [n.ne];ring
  refine ⟨c.symm ▸ mul_nonneg p g,?_,?_,?_⟩
  · rw [c];exact (mul_le_of_le_one_right p l).trans r
  · rw [e];exact mul_le_mul_of_nonneg_right s (sub_nonneg.mpr ht.2)
  · rw [e];exact mul_le_mul_of_nonneg_right r (sub_nonneg.mpr ht.2)
end MWZ.Pure
