module
public import MWZ.AttachSoft
/-! Integrability of the two different attachments in class (c). -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External
variable {p : Model} {j : Vec} {k : Mom} {g : Action.Grad} {pot f v : Wave}

lemma fixed_cont {r m : ℝ} (H : Vacuum r m) {x : ℝ} (a b : Bool) :
    ContinuousOn (fun y => line x y a b (heavy (H.u x) (H.u y))) (Iio 0) := by
  have h : ContinuousOn H.u (Iio 0) := fun y hy =>
    (H.free.d y hy).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun y => H.u x * conj (H.u y)) (Iio 0) :=
    continuousOn_const.mul h.star
  have hl : ContinuousOn (fun y => conj (H.u x) * H.u y) (Iio 0) :=
    continuousOn_const.mul h
  have he (y : ℝ) (hy : y ∈ Iio 0 ∩ frontier {y : ℝ | y < x}) :
      H.u x * conj (H.u y) = conj (H.u x) * H.u y := by
    have e : y = x := frontier_lt_subset_eq continuous_id continuous_const hy.2
    rw [e,mul_comm]
  cases a <;> cases b <;> simp only [heavy_eq,QFT.InIn.propagator,decide_eq_true_eq]
  · exact ContinuousOn.if (fun p hp => (he p hp).symm) (hl.mono inter_subset_left)
      (hg.mono inter_subset_left)
  · exact hg
  · exact hl
  · exact ContinuousOn.if he (hg.mono inter_subset_left) (hl.mono inter_subset_left)
lemma line_int (w : Cutoffs) (p : Model) (hj : 0<mag j) (q a b : Bool) (t : ℝ) :
    Integrable (fun x => rawVertex p j q b x * prop p j ![a,b] ![t,x] 0 1) (window w) := by
  have f (d : Bool) : Bulk.Reg (fun x => ins p (.mixing q d) b x * Window.external j d b x) :=
    (continuousOn_const.mul (continuous_factor p _)).mul (leg_cont _ _ _).continuousOn
  have h : Bulk.Reg (fun x => rawVertex p j q b x * prop p j ![a,b] ![t,x] 0 1) :=
    ((f false).add (f true)).mul (fixed_cont (x := t) (Window.Split.vacuumAt p hj) a b)
  have u : (Dyson.conformal w).domain ⊆ Iio 0 := fun x hx => (Dyson.conformal w).negative x hx
  have l := (h.mono u).integrableOn_compact (μ := window w) isCompact_Icc
  unfold IntegrableOn at l
  erw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂window w, x ∈ (Dyson.conformal w).domain
    from (Dyson.conformal w).support)] at l
  exact l

def HC (p : Model) (k : Mom) (q d : Bool) (a : Signs 3) (t : Times 3) :=
  ins p .current (a 0) (t 0) * ins p .current (a 1) (t 1) *
    ins p (.mixing q d) (a 2) (t 2) *
    Window.external (k 0) true (a 0) (t 0) * Window.external (k 1) d (a 2) (t 2) *
    Window.external (k 2) true (a 1) (t 1)
def leftC (p : Model) (k : Mom) (q d : Bool) (a : Signs 3) (t : Times 3) :=
  HC p k q d a t * prop p (k 0+k 1) a t 0 1 * prop p (k 1) a t 0 2
def rightC (p : Model) (k : Mom) (q d : Bool) (a : Signs 3) (t : Times 3) :=
  HC p k q d a t * prop p (k 0+k 3) a t 0 1 * prop p (k 1) a t 1 2
def rawC (p : Model) (B₀ : ℂ) (k : Mom) (q d : Bool) (a : Signs 3) (t : Times 3) (w : Cutoffs) :=
  ∑ b : Bool, ∫ x, ∑ y : Bool, wickAt p B₀ C (specC k q d y true)
    ![a 0,a 1,a 2,b] ![t 0,t 1,t 2,x] ∂window w

set_option maxHeartbeats 700000 in
theorem reduceC (h : EOM p g pot f v) (hs : 0<mag (k 3)) (q d : Bool)
    (hk : 0<mag (k 0 + k 1)) (hj : 0<mag (k 1)) (hu : 0<mag (k 0+k 3))
    (a : Signs 3) (t : Times 3) (w : Cutoffs) :
    rawC p (f 0) k q d a t w =
      leftC p k q d a t * lineAt w p (k 3) (!q) (a 1) (t 1) +
      rightC p k q d a t * lineAt w p (k 3) (!q) (a 0) (t 0) := by
  have z (y b : Bool) (x : ℝ) : wickAt p (f 0) C (specC k q d y true)
      ![a 0,a 1,a 2,b] ![t 0,t 1,t 2,x] = rhsC p k q d y true ![a 0,a 1,a 2,b] ![t 0,t 1,t 2,x] :=
    (diagramC h w k q d y true ⟨hk,hj,hs,fun _ => hu⟩).each
      (Equiv.refl _) ![a 0,a 1,a 2,b] ![t 0,t 1,t 2,x]
  have e (b : Bool) (x : ℝ) :
      (∑ y : Bool, wickAt p (f 0) C (specC k q d y true) ![a 0,a 1,a 2,b] ![t 0,t 1,t 2,x]) =
      leftC p k q d a t * (rawVertex p (k 3) (!q) b x * prop p (k 3) ![a 1,b] ![t 1,x] 0 1) +
      rightC p k q d a t * (rawVertex p (k 3) (!q) b x * prop p (k 3) ![a 0,b] ![t 0,x] 0 1) := by
    rw [Fintype.sum_bool,z,z]
    simp [leftC,rightC,HC,rhsC,rawVertex,prop,Dline]
    ring
  simp_rw [rawC,e,Fintype.sum_bool]
  have s (b : Bool) := integral_add
    ((line_int w p hs (!q) (a 1) b (t 1)).const_mul (leftC p k q d a t))
    ((line_int w p hs (!q) (a 0) b (t 0)).const_mul (rightC p k q d a t))
  rw [s true,s false]
  simp only [integral_const_mul,lineAt,rawIntegral]
  ring
end MWZ.Attach
