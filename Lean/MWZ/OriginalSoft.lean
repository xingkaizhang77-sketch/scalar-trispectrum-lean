module
public import MWZ.OriginalTrees
public import Clock.BDModeWightman

/-! A direct application of the integrated Wightman expansion.
Here the late endpoint has already been removed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original

lemma halfPower : Falls 3 (power (3/2)) := by
  apply controlled (fun x hx => (power_deriv _ x hx).continuousAt.continuousWithinAt)
  refine ⟨1,zero_le_one,fun t _ ht => ?_⟩
  rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr ht),Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (neg_pos.mpr ht).le]
  norm_num

def source (l : ℝ) (p : ℂ) (U V : Mode) : Wave :=
  fun t => measureVertex (grad p U V) t * power (ix l) t

lemma source_ok {U V : Mode} (l : ℝ) (p : ℂ) (u : LightOK U) (v : LightOK V)
    {a : ℝ} (ha : a < 0) :
    Reg (source l p U V) ∧
    Integrable (fun t => ‖source l p U V t‖ * ‖power (3/2) t‖) (volume.restrict (Ioo a 0)) := by
  have g := grad_ll p u v
  constructor
  · exact (g.reg.div (continuous_ofReal.pow 4).continuousOn
      (fun t ht => pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Iio.mp ht).ne))).mul (phase l).reg
  · have i := (((g.mul (phase l)).mul halfPower).integrable ha).norm
    convert i using 1
    funext t
    simp only [source,measureVertex,norm_mul,norm_div]
    ring

def square (a : ℝ) := (volume.restrict (Ioo a 0)).prod (volume.restrict (Ioo a 0))
def weight (l : ℝ) (p q : ℂ) (U V W X : Mode) (s : Set (ℝ × ℝ)) :=
  s.indicator (fun t => source l p U V t.1 * source (-l) q W X t.2)

/-- Direct exchange, fixed early time, fixed hard data. The two charge
orientations are obtained by choosing l or -l. The reversed Wightman
ordering is obtained by interchanging the vertices and the sector. -/
theorem direct_soft {a m : ℝ} (ha : a < 0) (hm : 0 < m) (l : ℝ)
    (p q : ℂ) {U V W X : Mode} (u : LightOK U) (v : LightOK V)
    (w : LightOK W) (x : LightOK X) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    let F := weight l p q U V W X s
    Tendsto (fun k : ℝ =>
      (∫ t, F t * (mode k m t.1 * conj (mode k m t.2)) ∂square a) -
      (∫ t, F t * splitKernel k m t.2 t.1 ∂square a)) (𝓝[>] 0) (𝓝 0) := by
  intro F
  have h : ∀ᵐ t ∂volume.restrict (Ioo a 0), t < 0 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => ht.2
  have hn : ∀ᵐ t ∂square a, t.1 < 0 ∧ t.2 < 0 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  obtain ⟨r,i⟩ := source_ok l p u v ha
  obtain ⟨d,j⟩ := source_ok (-l) q w x ha
  apply integrated_split hm hn _ _ (fun _ hk => free hk hm.ne') (fun _ hk => field hk hm.ne')
  · let S := (Iio (0:ℝ)) ×ˢ (Iio (0:ℝ))
    have c : ContinuousOn (fun t : ℝ × ℝ => source l p U V t.1 * source (-l) q W X t.2) S :=
      (r.comp continuousOn_fst (fun _ (ht : _ ∈ S) => ht.1)).mul
        (d.comp continuousOn_snd (fun _ (ht : _ ∈ S) => ht.2))
    rw [← Measure.restrict_eq_self_of_ae_mem (s := S) hn]
    exact (c.aestronglyMeasurable (measurableSet_Iio.prod measurableSet_Iio)).indicator hs
  · have e := (i.mul_prod j).indicator hs
    apply e.congr
    exact .of_forall fun t => by
      by_cases h : t ∈ s <;> simp [F,momentWeight,weight,h]; ring

end MWZ.Original
