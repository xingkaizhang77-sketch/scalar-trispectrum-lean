module
public import MWZ.MomentStep
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum

variable {κ L θ A : ℝ} (ht : Allowed θ θ) (na : 0≤A) (n : ℕ) (a : Bool)
def FitsRate (κ k : ℝ) (r : ℝ → ℝ) := ∃ u, 0≤u ∧ κ*u≤k ∧ 0≤r 0 ∧ ∀ d, r d=d*u+r 0
lemma FitsRate.pos {k : ℝ} {r : ℝ → ℝ} (t : FitsRate κ k r) (d : ℝ) (hd : 0≤d) : 0≤r d := by
  obtain ⟨u,y,_,h,s⟩ := t
  rw [s]; exact add_nonneg (mul_nonneg hd y) h

def unit (θ : ℝ) (n : ℕ) (a : Bool) (v : Point κ L) (F : SourceFn) :=
  bump v^n * ‖node (ray v.w θ) a F v.t‖

include ht
lemma seed_node (v : Point κ L) {r : ℝ → ℝ} (hr : FitsRate κ (mag v.i) r) (F : ℝ → SourceFn)
    (law : ∀ z d, (F d).f z = exp (d*eta z)*(F 0).f z) :
    Seed n (fun d => node (ray v.w θ) a (F (r d)) v.t) (unit θ n a v (F 0)) := by
  obtain ⟨u,y,i,o,s⟩ := hr
  let z := (ray v.w θ).z a v.t
  have b : z = (curve v.w θ θ).z a v.t := by rw [diag]
  have l : (eta z).re ≤ 0 := by
    obtain ⟨l,o,_,_⟩ := range v.w ht v.ht
    have c : 0≤Real.cos z.im := by
      rw [b,coordinates]
      cases a <;> simpa [Ray.onRay,Ray.point] using (trig l (o.trans ht.small)).2
    rw [eta,neg_re,exp_re]
    exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le c)
  refine ⟨u*eta z,by simpa using mul_nonpos_of_nonneg_of_nonpos y l,?_,?_⟩
  · intro d
    dsimp only
    rw [s d,node,node,law _ (d*u+r 0),law _ (r 0),ofReal_add,ofReal_mul,add_mul,exp_add]
    unfold z; ring_nf
  dsimp only
  rw [unit]
  apply mul_le_mul _ _ (norm_nonneg _) (pow_nonneg (bump_pos v).le _)
  rotate_left
  ·
    have j : ‖exp ((r 0:ℂ)*eta z)‖ ≤ 1 := by
      rw [norm_exp,Real.exp_le_one_iff,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos o l
    rw [node,node,law _ (r 0),norm_mul,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) j) (norm_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [bump,b,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg y,zNorm a v.ht,abs_of_neg v.neg,
    ← mul_assoc κ⁻¹]
  exact add_le_add_right (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ v.hk).mpr i)
    (neg_pos.mpr v.neg).le) _

variable (p : Model) (q : Bool) (v : Point κ L) {r : ℝ → ℝ} (hr : FitsRate κ (mag v.i) r)
include hr
lemma pair (x : Option Bool) :
    Seed n (fun d => node (ray v.w θ) a (LogPlane.pair p a (r d) q v.i v.j x) v.t)
      (unit θ n a v (LogPlane.pair p a 0 q v.i v.j x)) := by
  apply seed_node ht n a v hr (fun e => LogPlane.pair p a e q v.i v.j x)
  intro z d
  simp only [LogPlane.pair,volumeTerm,ofReal_zero,zero_mul,exp_zero]; ring_nf
lemma mid :
    Seed n (fun d => node (ray v.w θ) a (LogPlane.center p a (r d) v.i) v.t)
      (unit θ n a v (LogPlane.center p a 0 v.i)) := by
  apply seed_node ht n a v hr (fun e => LogPlane.center p a e v.i)
  intro z d
  simp only [LogPlane.center,volumeTerm,ofReal_zero,zero_mul,exp_zero]; ring_nf
lemma last (y : Bool) :
    Seed n (fun d => node (ray v.w θ) a (LogPlane.mix p a (r d) q v.i y) v.t)
      (unit θ n a v (LogPlane.mix p a 0 q v.i y)) := by
  apply seed_node ht n a v hr (fun e => LogPlane.mix p a e q v.i y)
  intro z d
  simp only [LogPlane.mix,volumeTerm,ofReal_zero,zero_mul,exp_zero]; ring_nf

end MWZ.Moment

