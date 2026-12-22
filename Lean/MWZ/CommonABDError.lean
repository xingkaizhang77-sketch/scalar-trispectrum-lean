module
public import MWZ.CommonABDLine
/-! An extra homogeneous mode on the moving arm is absolutely integrable
at the late end. The contour bound need not be uniform in the angle. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC
open MWZ.BDOrderA.Native (mixedFn mix_grade lifting nested)
open MWZ.LogPlane
variable {p : Model} {P : Bool → Wave} {i j : Vec} {k v b x e : ℝ} {a q : Bool}
set_option maxHeartbeats 550000

lemma kernel_eq (p : Model) (i j : Vec) (a : Bool) (v e x : ℝ) :
    kernel p i j a v e x = damping e (-x) * extra p i j a v x := by
  rw [kernel,extra]
  ring

lemma local_extra (p : Model) (hi : 0<mag i) (hj : 0<mag j) (a : Bool) (v : ℝ) :
    IntervalIntegrable (extra p i j a v) volume (-1) 0 := by
  have d := (kernel_int p hi hj a v one_pos).mono_set
    (Ioo_subset_Iio_self (a:=(-1:ℝ)) (b:=0))
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_zero.le).mpr
  apply (d.norm.const_mul (Real.exp 1)).mono'
  · exact (((witness_kind p hi hj a v).reg).mono
      Ioo_subset_Iio_self).aestronglyMeasurable measurableSet_Ioo
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have g : 1 ≤ Real.exp 1 * ‖damping 1 (-t)‖ := by
    have f : damping 1 (-t) = (↑(Real.exp t * (1-t)) : ℂ) := by
      simp [damping,sub_eq_add_neg]
    have w : 0<1-t := by linarith [ht.2]
    rw [f,norm_real,Real.norm_of_nonneg (by positivity),← mul_assoc,← Real.exp_add]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by linarith [ht.1]))
      (by linarith [ht.2])
  rw [kernel_eq,norm_mul,← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) g

lemma arc_limits {W : Wave} {F : Hol} {r : ℝ} (h : Lift a r W F) (hr : r<0)
    (w : IntervalIntegrable W volume (-1) 0) :
    ∃ L : ℂ, BDOrderBC.BD (fun θ u => contour a F θ u.1 u.2) L := by
  have j := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := (-1:ℝ))
    (b₂ := 0) (a := (-1:ℝ)) (f := W) (μ := volume)
    (measure_singleton 0) (by simpa using w)).tendsto
  have u := (j.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT neg_one_lt_zero))).add_const
    (BDOrderBC.tail a (vol F) (LogPlane.edge (-1)))
  refine ⟨(∫ x in (-1:ℝ)..0, W x) + BDOrderBC.tail a (vol F) (LogPlane.edge (-1)),?_⟩
  filter_upwards [h.ray hr] with θ z
  refine ⟨_,u,?_⟩
  filter_upwards [Orders.negTop] with b hb
  rw [h.ftc neg_one_lt_zero hb,BDOrderBC.tail,sub_add_sub_cancel]
  exact z b

def extraRay (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  defect p (mag j) q a w.2 * contour a (witness p i j a v) θ w.1 w.2

theorem extra_zero (p : Model) (hi : 0<mag i) (hj : 0<mag j) (q a : Bool) (v : ℝ) :
    BDOrderBC.BD (extraRay p i j q a v) 0 := by
  obtain ⟨L,g⟩ := arc_limits (witness_kind p hi hj a v) (neg_lt_zero.mpr hi)
    (local_extra p hi hj a v)
  have h : BDOrderBC.BD (fun _ w => defect p (mag j) q a w.2) 0 :=
    .of_forall fun _ => ⟨_,defect_zero p hj q a,.of_forall fun _ => tendsto_const_nhds⟩
  simpa only [extraRay,zero_mul] using! BDOrderA.Native.mulBD h g

private lemma prim_linear {F G : Hol} (f : Differentiable ℂ F) (g : Differentiable ℂ G)
    (c : ℂ) : prim (fun z => F z - c*G z) = fun z => prim F z - c*prim G z := by
  let L := fun z => prim F z - c*prim G z
  have e (z) : HasDerivAt L (F z - c*G z) z :=
    (primitive f z).sub ((primitive g z).const_mul c)
  have d : Differentiable ℂ L := fun z => (e z).differentiableAt
  have m : deriv L = fun z => F z - c*G z := funext fun z => (e z).deriv
  funext z
  have u := primitive_affine d z
  rw [m,show L 0 = 0 by simp [L,LogPlane.zero f,LogPlane.zero g],add_zero] at u
  exact u.symm

lemma contour_linear {F G : Hol} (f : Differentiable ℂ (vol F)) (g : Differentiable ℂ (vol G))
    (c : ℂ) (a : Bool) (θ T b : ℝ) :
    contour a (fun z => F z-c*G z) θ T b =
      contour a F θ T b - c*contour a G θ T b := by
  have d : vol (fun z => F z-c*G z) = fun z => vol F z-c*vol G z := by
    funext z; unfold vol; ring
  rw [contour_eq (show Differentiable ℂ (vol (fun z => F z-c*G z)) by rw [d]; exact f.sub (g.const_mul c)),
    d,prim_linear f g c,contour_eq f,contour_eq g]
  ring

def ray (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : Orders.Field := fun θ w =>
  contour a (finiteFn p i j q a v θ w.2) θ w.1 w.2

theorem ray_eq (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i) (hj : 0<mag j)
    (q a : Bool) (v : ℝ) :
    ∀ᶠ θ in pos0, ∀ b<0, ∀ T, ray p i j q a v θ (T,b) =
      nested p i j q a v θ (T,b) - extraRay p i j q a v θ (T,b) := by
  filter_upwards [finite_eq hp ha hi hj q a v] with θ t
  intro b hb T
  simp only [ray,nested,extraRay,t b hb]
  exact contour_linear (lifting (mix_grade hi hj q a v hp ha)).grade.time.diff
    (witness_kind p hi hj a v).grade.time.diff _ _ _ _ _

end MWZ.CommonA
