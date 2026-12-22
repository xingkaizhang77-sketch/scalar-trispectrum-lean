module
public import MWZ.RayCaps
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! At a pair vertex the Cauchy inequality controls the angular factor. The external frequencies are unchanged. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

variable {w : Cutoffs} {θ e d D t s σ m A u : ℝ} (h : Allowed θ θ)
    (a b : Bool) (ht : t≤w.b)

lemma mag_cross {i j r : Vec} (hi : mag i=mag r) (hj : mag j=mag r) :
    ‖(scalar i j:ℂ)‖ ≤ ‖(scalar r r:ℂ)‖ := by
  have l : scalar i j ^ 2 ≤ scalar i i * scalar j j := by
    simpa [scalar,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ i j
  rw [← mag_square i,← mag_square j,hi,hj,mag_square,← sq] at l
  simpa using (sq_le_sq.mp l)

include h ht
lemma damped (he : 0≤e) (hd : 0≤d) (hD : |e-d|≤D)
    {F : ℝ → SourceFn} {G : SourceFn}
    (j : ∀ z x, (F x).f z = exp (x*eta z) * (F 0).f z)
    (k : ∀ z, ‖(F 0).f z‖ ≤ ‖G.f z‖) :
    Near (node (ray w θ) a (F e) t) (node (ray w θ) a (F d) t) (2*D) (cap w θ a G t) := by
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
  have f := (switches y he hd hD).mul (Near.const bnd)
  have eq' (x : ℝ) : exp (x*eta z) * node (ray w θ) a (F 0) t =
      node (ray w θ) a (F x) t := by rw [node,node,j _ x]; unfold z;ring
  rwa [eq',eq',add_zero,n] at f

lemma bondCap (hu : u≤w.b) (hm : m≠0) (hA : 0≤A) (hs : 0<s) (P : Ray.profile s m A) (l : s≤σ) :
    let x := LogPlane.bond (ray w θ) a b s m t u
    Near x x 0 (budget w.b θ A σ t * budget w.b θ A σ u) := by
  let v : Cutoffs := ⟨min t u,w.b,(min_le_left _ _).trans_lt (ht.trans_lt w.hb),w.hb⟩
  have bnd := line_bound (w:=v) h hm hA hs P a b (t:=t) (u:=u)
    ⟨min_le_left _ _,ht⟩ ⟨min_le_right _ _,hu⟩
  rw [diag] at bnd
  have inc (x : ℝ) (hx : x≤w.b) : budget w.b θ A s x ≤ budget w.b θ A σ x := by
    apply mul_le_mul_of_nonneg_left _ (nn hA _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by gcongr) h.pos.le)
      (sub_nonneg.mpr hx)
  exact Near.const (bnd.trans (mul_le_mul (inc _ ht) (inc _ hu) (ok hA _ _ _ _) (ok hA _ _ _ _)))
end MWZ.Pure
