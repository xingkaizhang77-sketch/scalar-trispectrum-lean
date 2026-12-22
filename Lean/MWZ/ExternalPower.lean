module
public import MWZ.Quantization

/-! Power of a free external field. Both operators are inserted at the
same negative time before that time is taken to the boundary. The value
assigned to an arbitrary mode at zero never enters the argument. -/
open Clock Clock.Oscillator Complex Filter Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.FreeModes

def power (f : Wave) : ℝ :=
  (limUnder (𝓝[<] (0:ℝ)) (fun t => expect (phi (f t)) (dagger (f t)))).re

theorem power_limit {k : ℝ} {f v : Wave} (hk : 0 < k) (h : Stationary k 0 f v) :
    Tendsto (fun t => expect (phi (f t)) (dagger (f t))) (𝓝[<] 0) (𝓝 (Bulk.extNorm k)) := by
  have j : Predictions k 0 (Light.u k) (Light.du k) := predict (by simp) (light_normal hk)
  have e := (j.2 f v h).2.2.2
  have a : Light.u k 0 * conj (Light.u k 0) = Bulk.extNorm k := by
    simpa [Light.external,Dyson.leg,Bulk.external,Bulk.light,Bulk.plane] using
      Dyson.external_eq (fun _ => k) (i := 0) hk true 0
  have c := (Light.first k 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 0))
  rw [← a]
  apply (c.mul c.star).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (e t t ht ht).1.symm

theorem power_eq {k : ℝ} {f v : Wave} (hk : 0 < k) (h : Stationary k 0 f v) :
    power f = (Bulk.extNorm k).re := by
  rw [power,(power_limit hk h).limUnder_eq]

end MWZ.FreeModes
