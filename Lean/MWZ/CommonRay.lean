module
public import MWZ.CommonTransport
/-! Opposite BD rays with a real return arc to b, for a family of
kernels depending on that same upper observation surface. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonRay
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.BDOrderBC MWZ.LogPlane
open MWZ.CommonTransport (Kernel)
variable {U V : Kernel} {F G : Hol} {W : Wave} {r : ℝ}

def Has (a : Bool) (U : Kernel) : Prop :=
  ∃ F : ℝ → Hol,
    (∀ b<0, Differentiable ℂ (F b) ∧
      ∀ e>0, ∀ x≤b, U e b x = damping e (-x)*F b (LogPlane.edge x)) ∧
    Rel (CommonOuter.cut U) (fun θ w => contour a (F w.2) θ w.1 w.2)

lemma Has.atom (h : Admits a r W) (n : r<0) :
    Has a (fun e _ x => damping e (-x)*W x) := by
  refine ⟨fun _ => extend W,fun b hb => ⟨h.lift.grade.diff,?_⟩,h.lift.rel n⟩
  intro _ _ x hx
  dsimp only
  rw [h.lift.real x (hx.trans_lt hb)]

private lemma move {A B C D : Orders.Field} (m : Rel A B)
    (u : ∀ e : ℝ, 0<e → ∀ b : ℝ, b<0 → ∀ T≤b, A e (T,b)=C e (T,b))
    (v : ∀ θ b, b<0 → ∀ T : ℝ, B θ (T,b)=D θ (T,b)) : Rel C D := by
  filter_upwards [m] with θ m
  intro b hb
  obtain ⟨z,⟨M,h,l⟩,d⟩ := m b hb
  refine ⟨z,⟨M,h,?_⟩,d.congr (v θ b hb)⟩
  filter_upwards [l,self_mem_nhdsWithin] with e he hE
  apply he.congr'
  filter_upwards [eventually_le_atBot b] with T hT using u e hE b hb T hT

lemma Has.congr (h : Has a U)
    (m : ∀ e : ℝ, 0<e → ∀ b : ℝ, b<0 → ∀ x≤b, U e b x=V e b x) : Has a V := by
  obtain ⟨F,l,d⟩ := h
  refine ⟨F,fun b hb => ⟨(l b hb).1,fun e he x hx =>
    (m e he b hb x hx).symm.trans ((l b hb).2 e he x hx)⟩,move d ?_ (fun _ _ _ _ => rfl)⟩
  intro e he b hb T hT
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT]
  exact fun x h => m e he b hb x h.2

lemma mul_curve (df : Differentiable ℂ F) (a : Bool) (C : ℂ) (θ T b : ℝ) :
    contour a (fun z => C * F z) θ T b = C*contour a F θ T b := by
  have d : Differentiable ℂ (vol F) := (etaBound a).diff.mul df
  have v : vol (fun z => C * F z) = fun z => C * vol F z :=
    funext fun _ => mul_left_comm _ _ _
  have g : Differentiable ℂ (vol (fun z => C * F z)) := (etaBound a).diff.mul (df.const_mul C)
  rw [contour_eq g,
    contour_eq d,v,prim_multiple d,mul_sub]

lemma Has.scale (h : Has a U) (A : Wave) : Has a (fun e b x => A b * U e b x) := by
  obtain ⟨F,l,d⟩ := h
  refine ⟨fun b z => A b * F b z,fun b hb =>
    ⟨(l b hb).1.const_mul (A b),?_⟩,
    move ((BDOrderBC.constant A).bin d (f:=(·*·)) (by fun_prop)) ?_ ?_⟩
  · intro e he x hx
    dsimp only
    rw [(l b hb).2 e he x hx,mul_left_comm]
  · intro e _ b _ T _
    simp only [CommonOuter.cut,intervalIntegral.integral_const_mul]
  exact fun θ b hb T => (mul_curve (l b hb).1 a (A b) θ T b).symm

private lemma prim_add (d : Differentiable ℂ F) (k : Differentiable ℂ G) :
    prim (fun z => F z + G z) = fun z => prim F z + prim G z := by
  have b : Differentiable ℂ (fun z => prim F z + prim G z) :=
    fun z => ((primitive d z).add (primitive k z)).differentiableAt
  have u : deriv (fun z => prim F z + prim G z) = fun z => F z + G z :=
    funext fun z => ((primitive d z).add (primitive k z)).deriv
  funext z
  have h := primitive_affine b z
  rw [u,LogPlane.zero d,LogPlane.zero k,add_zero,add_zero] at h
  exact h.symm

lemma add_curve (df : Differentiable ℂ F) (dg : Differentiable ℂ G)
    (a : Bool) (θ T b : ℝ) :
    contour a (fun z => F z + G z) θ T b = contour a F θ T b + contour a G θ T b := by
  have d : Differentiable ℂ (vol F) := (etaBound a).diff.mul df
  have k : Differentiable ℂ (vol G) := (etaBound a).diff.mul dg
  have v : vol (fun z => F z + G z) = fun z => vol F z + vol G z :=
    funext fun _ => mul_add _ _ _
  have h : Differentiable ℂ (vol (fun z => F z + G z)) := (etaBound a).diff.mul (df.add dg)
  rw [contour_eq h,contour_eq d,contour_eq k,v,prim_add d k]
  ring

private lemma on_piece (df : Differentiable ℂ F) {e T b : ℝ} (hb : b<0) (ht : T≤b)
    (c : ∀ x≤b, W x = damping e (-x) * F (LogPlane.edge x)) :
    IntervalIntegrable W volume T b := by
  have r : ContinuousOn LogPlane.edge (uIcc T b) := by
    rw [uIcc_of_le ht]
    exact fun _ hx => (edge_der (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  have j : Continuous (fun x : ℝ => damping e (-x)) := by unfold damping;fun_prop
  apply ContinuousOn.intervalIntegrable
  apply (j.continuousOn.mul (df.continuous.comp_continuousOn r)).congr
  rw [uIcc_of_le ht]
  exact fun x hx => c x hx.2

lemma Has.add (h : Has a U) (j : Has a V) :
    Has a (fun e b x => U e b x + V e b x) := by
  obtain ⟨F,l,d⟩ := h
  obtain ⟨G,k,p⟩ := j
  refine ⟨fun b z => F b z + G b z,fun b hb =>
    ⟨(l b hb).1.add (k b hb).1,?_⟩,move (d.bin p (f:=(·+·)) (by fun_prop)) ?_ ?_⟩
  · intro e he x hx
    dsimp only
    rw [(l b hb).2 e he x hx,(k b hb).2 e he x hx,mul_add]
  · intro e he b hb T ht
    exact (intervalIntegral.integral_add
      (on_piece (l b hb).1 hb ht ((l b hb).2 e he))
      (on_piece (k b hb).1 hb ht ((k b hb).2 e he))).symm
  exact fun θ b hb T => (add_curve (l b hb).1 (k b hb).1 a θ T b).symm

lemma Has.sub (h : Has a U) (j : Has a V) :
    Has a (fun e b x => U e b x - V e b x) :=
  (h.add (j.scale (fun _ => -1))).congr (by intros; ring)

end MWZ.CommonRay
