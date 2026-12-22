module
public import MWZ.CommonBCWeight
/-! The limit of a hard current on the interval ending at b. This
is an integral estimate, after the inner time has been integrated. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

variable {U W : Wave} {F G : ℝ → Wave} {e : ℝ}

structure Stable (F : ℝ → Wave) (U : Wave) : Prop where
  inner : ∀ b : ℝ, b<0 → IntegrableOn (F b) (Iic b)
  full : IntegrableOn U (Iio 0)
  limit : Tendsto (fun b : ℝ => ∫ x in Iic b, F b x) future (𝓝 (∫ x in Iio (0:ℝ), U x))

lemma Stable.cut (h : IntegrableOn U (Iio 0)) : Stable (fun _ => U) U := by
  refine ⟨fun _ hb => h.mono_set (Iic_subset_Iio.mpr hb),h,?_⟩
  let X := fun b : ℝ => (Iic b).indicator U
  have t : Tendsto (fun b => ∫ x in Iio (0:ℝ), X b x) future (𝓝 (∫ x in Iio (0:ℝ), U x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖U x‖)
      (.of_forall fun b => (h.indicator (measurableSet_Iic (a:=b))).aestronglyMeasurable)
      (.of_forall fun b => .of_forall fun x => norm_indicator_le_norm_self _ _) h.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (mem_Iio.mp hx)] with b hb
    exact (indicator_of_mem (show x ∈ Iic b from hb.1.le) U).symm
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [show X b = (Iic b).indicator U from rfl,setIntegral_indicator measurableSet_Iic,
    inter_eq_self_of_subset_right (Iic_subset_Iio.mpr (mem_Iio.mp hb))]

lemma Stable.zero : Stable (fun _ _ => 0) (fun _ => 0) :=
  cut integrableOn_zero

lemma Stable.congr (h : Stable F U) (fg : ∀ b<0, ∀ x≤b, F b x=G b x)
    (uw : ∀ x<0, U x=W x) : Stable G W := by
  have j (b) (hb : b<0) : F b =ᵐ[volume.restrict (Iic b)] G b :=
    (ae_restrict_mem measurableSet_Iic).mono fun x hx => fg b hb x hx
  have t : U =ᵐ[volume.restrict (Iio 0)] W :=
    (ae_restrict_mem measurableSet_Iio).mono fun x hx => uw x hx
  refine ⟨fun b hb => (h.inner b hb).congr (j _ hb),h.full.congr t,?_⟩
  rw [← integral_congr_ae t]
  apply h.limit.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb using integral_congr_ae (j b hb)

lemma Stable.scale (h : Stable F U) {A : Wave} {c : ℂ} (m : Tendsto A future (𝓝 c)) :
    Stable (fun b x => A b * F b x) (fun x => c * U x) := by
  refine ⟨fun b hb => (h.inner _ hb).const_mul _,h.full.const_mul _,?_⟩
  simp_rw [integral_const_mul]
  exact m.mul h.limit

lemma Stable.drop (h : Stable F U) {A : Wave} (m : Tendsto A future (𝓝 0)) :
    Stable (fun b x => A b * F b x) (fun _ => 0) := by
  simpa only [zero_mul] using h.scale m

lemma Stable.sub (h : Stable F U) (l : Stable G W) :
    Stable (fun b x => F b x - G b x) (fun x => U x - W x) := by
  refine ⟨fun b hb => (h.inner b hb).sub (l.inner b hb),h.full.sub l.full,?_⟩
  rw [integral_sub h.full l.full]
  apply (h.limit.sub l.limit).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (integral_sub (h.inner b hb) (l.inner b hb)).symm

lemma Stable.drop_sub (h : Stable F U) {A : Wave} (m : Tendsto A future (𝓝 0))
    (l : Stable G W) : Stable (fun b x => F b x - A b * G b x) U := by
  simpa only [sub_zero] using h.sub (l.drop m)

lemma Stable.past (h : Stable F U) (hb : b<0) :
    Tendsto (fun T => ∫ x in T..b, F b x) atBot (𝓝 (∫ x in Iic b, F b x)) :=
  intervalIntegral_tendsto_integral_Iic _ (h.inner b hb) tendsto_id

lemma Stable.both (h : Stable F U) :
    Orders.Twice future atBot (fun b T => ∫ x in T..b, F b x) (∫ x in Iio (0:ℝ), U x) :=
  ⟨_,h.limit,(show ∀ᶠ x in future, x<0 from self_mem_nhdsWithin).mono fun _ hb => h.past hb⟩

theorem Good.soft (h : Good W) (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i) (a : Bool) :
    Stable (fun b x => W x * centeredAt p i a b x)
      (fun x => W x * Triad.centered p a x (mag i)) := by
  have j := Stable.cut ((ExchangeDirect.full hp ha (v:=p.m) rfl a h).1 _ hi)
  have l := Stable.cut (h.contour p a hi)
  have v := (basic_zero p hi a).div_const (softScale p (mag i))
  rw [zero_div] at v
  apply (j.drop_sub v l).congr _ (fun _ _ => rfl)
  intro b hb x hx
  rw [centered_eq hp ha hi a hx hb,correction,miss]
  ring
end MWZ.CommonBC
