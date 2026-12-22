module
public import MWZ.SectorPath
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Pay for every incident heavy mode at its own vertex, including the two heavy legs of each current insertion. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

variable {b e k m s : ℝ} {F : SourceFn} {H : ℂ → ℂ}
def Cost (b : ℝ) (F : SourceFn) (H : ℂ → ℂ) : Prop :=
  Bdd (Real.log (-b)) (fun z => (eta z)^3*F.f z*H z)

lemma cost (p : Model) (a : Bool) (S : Source) (he : 0<e)
    {L : ℂ → ℂ} (hl : Slow (Real.log (-b)) L) (hh : Slow (Real.log (-b)) H)
    (hf : ∀ z, F.f z = volumeTerm p a e S z * L z) : Cost b F H := by
  have h := ((((fixed (I*MWZ.sign a)).mul (coupling p S)).mul hl).mul hh) e he
  unfold Cost
  convert h using 2
  rename_i z
  have n : eta z ≠ 0 := neg_ne_zero.mpr (exp_ne_zero _)
  rw [hf,volumeTerm]
  field_simp

lemma pair_cost (p : Model) (a q : Bool) (i j : Vec) (x : Option Bool)
    (he : 0<e) (hs : 0<s) :
    Cost b (pair p a e q i j x) (amp s p.m) :=
  cost p a (.charged q x i j) he
    (((fixed 2).mul (light a i (timeFlag x))).mul (light a j (timeFlag x)))
    (heavy hs (Action.mu_pos p.principal).ne') (fun _ => rfl)

lemma mix_cost (p : Model) (a q : Bool) (i : Vec) (y : Bool)
    (he : 0<e) (hk : 0<k) :
    Cost b (LogPlane.mix p a e q i y) (amp k p.m) :=
  cost p a (.mixing q y) he (light a i y) (heavy hk (Action.mu_pos p.principal).ne') (fun _ => rfl)

lemma center_cost (p : Model) (a : Bool) (i : Vec)
    (he : 0<e) (hs : 0<s) (hk : 0<k) :
    Cost b (center p a e i) (fun z => amp s p.m z * amp k p.m z) := by
  have hm := (Action.mu_pos p.principal).ne'
  exact cost p a .current he (light a i true) ((heavy hs hm).mul (heavy hk hm)) (fun _ => rfl)

def charge {w : Cutoffs} (g : Path w) (a : Bool) (F : SourceFn) (H : ℂ → ℂ) (x : ℝ) :=
  ‖node g a F x‖ * ‖H (g.z a x)‖

lemma Cost.bound (hf : Cost b F H) (a : Bool) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Cutoffs, w.b = b →
      ∀ d : Bool, ∀ x ∈ Icc w.a w.b, charge (path w θ d) a F H x ≤ C := by
  unfold Cost at hf
  filter_upwards [hf] with θ h
  obtain ⟨C,c,hC⟩ := h
  refine ⟨(1+|θ|)*C,by positivity,fun w hw d x hx => ?_⟩
  let g := path w θ d
  have t := position w θ a hx d
  have l : Real.log (-b) ≤ (g.z a x).re := by
    rw [t.1,← hw]
    exact Real.log_le_log (neg_pos.mpr w.hb) (neg_le_neg hx.2)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hC _ l t.2) (by positivity : 0 ≤ 1+|θ|))
  simp only [charge,node,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (jac_bound w θ a hx d) (norm_nonneg _)) (norm_nonneg _)

lemma link {w : Cutoffs} (g : Path w) (a d : Bool) (s m x y : ℝ) :
    ‖bond g a d s m x y‖ ≤ ‖amp s m (g.z a x)‖ * ‖amp s m (g.z d y)‖ := by
  rw [amp_norm,amp_norm]
  unfold LogPlane.bond LogPlane.kernel LogPlane.envelope
  have u {r s t v : ℂ} : ‖r*t‖ ≤ max ‖r‖ ‖s‖ * max ‖v‖ ‖t‖ := by
    rw [norm_mul]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))
  cases a <;> cases d <;> cases decide (y<x) <;> first
    | exact u
    | rw [max_comm,max_comm ‖pos s m (g.z _ y)‖]; exact u
end MWZ.Sector
