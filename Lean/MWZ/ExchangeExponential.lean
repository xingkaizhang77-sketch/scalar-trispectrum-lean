module
public import MWZ.ExchangeDifference
public import MWZ.ExchangeGradeCaps

/-! On the ray a vertex has a single exponential dependence on the common
switch. The sharp exponential decay and the late surface are kept separate. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure
variable (M : ℕ) {w : Cutoffs} {θ t : ℝ} (h : Allowed θ θ) (a : Bool) (ht : t≤w.b)

def cost (M : ℕ) (w : Cutoffs) (θ : ℝ) (a : Bool) (F : SourceFn) (t : ℝ) :=
  (1+|t|)^M * ‖node (ray w θ) a F t‖

include h ht
lemma exponential
    {F : ℝ → SourceFn} {G : SourceFn}
    (j : ∀ z x, (F x).f z = exp (x*eta z) * (F 0).f z)
    (k : ∀ z, ‖(F 0).f z‖ ≤ ‖G.f z‖) :
    Profile M (fun x => node (ray w θ) a (F x) t) (cost M w θ a G t) := by
  let v : Cutoffs := ⟨t,w.b,ht.trans_lt w.hb,w.hb⟩
  have r : t∈Icc v.a v.b := ⟨le_rfl,ht⟩
  let z := (ray w θ).z a t
  have eq : z = (curve v θ θ).z a t := by rw [diag];rfl
  have n : ‖eta z‖ = |t| := by rw [eq,zNorm a r,abs_of_neg (ht.trans_lt w.hb)]
  have y : (eta z).re ≤ 0 := by
    obtain ⟨l,o,_,_⟩ := range v h r
    have c : 0≤Real.cos z.im := by
      rw [eq,coordinates]
      cases a <;> simpa [Ray.onRay,Ray.point] using (trig l (o.trans h.small)).2
    rw [eta,neg_re,exp_re]
    exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le c)
  have bnd : ‖node (ray w θ) a (F 0) t‖ ≤ ‖node (ray w θ) a G t‖ := by
    rw [node,node,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (k _) (norm_nonneg _)
  refine ⟨eta z,y,fun x => ?_,?_⟩
  · dsimp only;rw [node,node,j _ x];unfold z;ring
  · rw [n]
    exact mul_le_mul_of_nonneg_left bnd (by positivity)

variable (p : Model) (q : Bool) {i j r : Vec}
lemma pairProfile (hi : mag i=mag r) (hj : mag j=mag r) (x : Option Bool) :
    Profile M (fun e => (node (ray w θ) a (LogPlane.pair p a e q i j x) t))
      (cost M w θ a (LogPlane.pair p a 0 q r r x) t) := by
  apply exponential M h a ht (F:=fun z => LogPlane.pair p a z q i j x)
  · intro z v
    simp only [LogPlane.pair,volumeTerm,ofReal_zero,zero_mul,exp_zero]; ring
  · intro z
    cases x with
    | none => simp only [LogPlane.pair,volumeTerm,interaction,LogPlane.lamp,hi,hj,le_refl]
    | some u =>
      have j' : ‖gg u i j z‖ ≤ ‖gg u r r z‖ := by
        cases u
        · simp [gg]
        · simp only [gg,ite_true,norm_mul];exact mul_le_mul_of_nonneg_left (mag_cross hi hj) (norm_nonneg _)
      simp only [LogPlane.pair,volumeTerm,interaction,LogPlane.lamp,hi,hj,norm_mul]
      gcongr

lemma midProfile (hi : mag i=mag r) :
    Profile M (fun e => (node (ray w θ) a (LogPlane.center p a e i) t))
      (cost M w θ a (LogPlane.center p a 0 r) t) := by
  apply exponential M h a ht (F:=fun z => LogPlane.center p a z i)
  · intro z v
    simp only [LogPlane.center,volumeTerm,ofReal_zero,zero_mul,exp_zero];ring
  · intro z
    simp only [LogPlane.center,LogPlane.lamp,hi,le_refl]

lemma endProfile (hi : mag i=mag r) (x : Bool) :
    Profile M (fun e => (node (ray w θ) a (LogPlane.mix p a e q i x) t))
      (cost M w θ a (LogPlane.mix p a 0 q r x) t) := by
  apply exponential M h a ht (F:=fun z => LogPlane.mix p a z q i x)
  · intro z v
    simp only [LogPlane.mix,volumeTerm,ofReal_zero,zero_mul,exp_zero];ring
  · intro z
    simp only [LogPlane.mix,LogPlane.lamp,hi,le_refl]
end MWZ.ExchangeDiff
