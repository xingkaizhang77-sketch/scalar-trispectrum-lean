module
public import MWZ.OrdersInitial
import all Clock.ShortSurface
import all Clock.ContactSurface
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Moving MWZ.Window Clock.Bulk.SK.Initial

variable {r m s : ℝ} {u du v dv : Wave}

lemma with_mod {f : ℝ → Wave} (h : Modulation f) (hu : Free r (Δ m) u du)
    (bd : BDData r s u du) (hr : 0<r) (hs : s^2=1) (hm : m≠0) :
    Stable (fun w => Initial.single m r s u du (-w.a) * f (-w.a) 0) 0 := by
  let F := fun t => Initial.single m r s u du t * f t 0
  have c : ContinuousOn F (Ioi 0) := (single_cont r s hu).mul (h.continuous 0 le_rfl)
  have p : Modulation (fun t _ => f t 0) :=
    ⟨fun _ _ => h.continuous _ le_rfl,
      by obtain ⟨a,b,z⟩ := h.uniform;exact ⟨a,b,fun t _ ht _ => z t 0 ht le_rfl⟩,
      fun _ _ => tendsto_const_nhds,h.smooth,h.rate⟩
  apply AtZero.stable (f:=F) _ (read_moving p hu bd hr hs hm)
  refine ⟨c,?_⟩
  obtain ⟨a,b,d⟩ := single_growth r 0 hm hu bd hr (by rw [← Real.sqrt_sq_eq_abs,hs,Real.sqrt_one])
  obtain ⟨k,l,z⟩ := h.uniform
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  let G := fun t : ℝ => t*Initial.growth a t*k
  have j : Continuous G := by unfold G Initial.growth;fun_prop
  apply (j.integrableOn_Icc (μ:=volume) (a:=0) (b:=1)).mono_set Ioc_subset_Icc_self |>.mono'
    (((continuous_ofReal.continuousOn.mul c).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Pi.mul_apply,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
  unfold G
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.1.le
  exact (norm_mul_le _ _).trans (mul_le_mul (d r ⟨le_rfl,by simp⟩ t ht.1)
    (z _ _ ht.1 le_rfl) (norm_nonneg _) (by unfold Initial.growth;have := ht.1;positivity))

lemma pure (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0<r) (hs : s^2=1) (hm : m≠0) :
    Stable (fun w => Initial.single m r s u du (-w.a)) 0 := by
  have c : Modulation (fun _ _ => 1) := by
    refine ⟨fun _ _ => continuousOn_const,⟨1,zero_le_one,by simp⟩,fun _ _ => tendsto_const_nhds,
      contDiffOn_const,?_⟩
    simp
    exact Asymptotics.isBigO_zero ..
  simpa using with_mod c hu bd hr hs hm

lemma apart (p : Model) (q y : Bool) (hu : Free r (Δ m) u du)
    (bd : BDData r s u du) (hm : m≠0) (t b : ℝ) (ht : 0<t) (hb : b<0) :
    let f := coeff p r q y m u du
    f t b = f t 0 + (f 1 b - f 1 0) := by
  let f := coeff p r q y m u du
  have eq (z : ℝ) (hz : z<0) : f t z = f t b + (f 1 z - f 1 b) := by
    have i {x w : ℝ} (h : x<0) (k : w<0) :=
      (((Moving.reg p q y hu).mono (negInterval h k)).intervalIntegrable (μ:=volume))
    simp only [f,coeff_eq p q y hu ht hb,coeff_eq p q y hu ht hz,coeff_eq p q y hu one_pos hz,
      coeff_eq p q y hu one_pos hb]
    rw [← intervalIntegral.integral_add_adjacent_intervals (i (neg_lt_zero.mpr ht) hb) (i hb hz),
      ← intervalIntegral.integral_add_adjacent_intervals (i neg_one_lt_zero hb) (i hb hz)]
    abel
  have l := (moving_coeff p q y hu bd hm).limit
  have e : f t 0 = f t b + (f 1 0 - f 1 b) :=
    tendsto_nhds_unique (l _ ht) (((l _ one_pos).sub_const (f 1 b) |>.const_add (f t b)).congr'
      (negTop.mono fun z hz => (eq z hz).symm))
  dsimp only
  change f t b = f t 0 + (f 1 b - f 1 0)
  rw [e]
  abel

lemma moving (p : Model) (q y : Bool) (hu : Free r (Δ m) u du)
    (bd : BDData r s u du) (hv : Free r (Δ m) v dv) {z : ℝ} (b : BDData r z v dv)
    (hr : 0<r) (hs : s^2=1) (hm : m≠0) :
    Stable (sample m r s u du (coeff p r q y m v dv)) 0 := by
  have j := moving_coeff p q y hv b hm
  have e := (j.limit _ one_pos).sub_const (coeff p r q y m v dv 1 0)
  have h := (with_mod j hu bd hr hs hm).add ((pure hu bd hr hs hm).mul e)
  rw [mul_zero,add_zero] at h
  apply h.congr
  intro w _
  rw [Moving.sample,apart p q y hv b hm _ _ (neg_pos.mpr w.ha) w.hb]
  ring
end MWZ.Orders
