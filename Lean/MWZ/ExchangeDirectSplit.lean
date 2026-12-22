module
public import MWZ.ExchangeDirectPlaced
public import MWZ.ExchangeAbelTerminal

/-! Exact resolution at each nonzero soft momentum after taking the
finite part on the full time axis. No limit in q is taken at this step. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDirect
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach
open Clock.Bulk.SoftRetarded
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f u : Wave}
  {K : Mom} {r y z v e q : ℝ} {X : ℝ → Mom} {b : Bool} {H : Wave}

theorem integrated_resolve (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
    (hq : 0<q) (m : Measured p b v H) :
    (∫ t in Iio (0:ℝ), H t * centered p b t q) =
      tone v q * (∫ t in Iio (0:ℝ), H t * wave p v t) +
      tone (-v) q * (∫ t in Iio (0:ℝ), H t * wave p (-v) t) +
      (∫ t in Iio (0:ℝ), H t * softError p.l p.m p.c (P b) q t) := by
  have j : IntegrableOn (fun t => tone v q * (H t * wave p v t) +
      tone (-v) q * (H t * wave p (-v) t)) (Iio 0) :=
    ((m.2.1 v).const_mul (tone v q)).add ((m.2.1 (-v)).const_mul (tone (-v) q))
  rw [← sub_eq_iff_eq_add',← integral_const_mul,← integral_const_mul,
    ← integral_add ((m.2.1 v).const_mul _) ((m.2.1 (-v)).const_mul _),
    ← integral_sub (m.1 q hq) j]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  simp only [resolve hp ha hv b ht hq,Attach.wave]
  ring

def kernel (p : Model) (X : ℝ → Mom) (a : Bool) (q e : ℝ) :=
  three p a (mag (X q 0)) (mag (X q 1)) (mag (X q 2)) e

def projected (p : Model) (X : ℝ → Mom) (v q e : ℝ) :=
  (∫ t in Iio (0:ℝ), kernel p X false q e t * wave p v t) +
  (∫ t in Iio (0:ℝ), kernel p X true q e t * wave p v t)

def rest (p : Model) (P : Bool → Wave) (X : ℝ → Mom) (q e : ℝ) :=
  (∫ t in Iio (0:ℝ), kernel p X false q e t * softError p.l p.m p.c (P false) q t) +
  (∫ t in Iio (0:ℝ), kernel p X true q e t * softError p.l p.m p.c (P true) q t)
    - constantAt (X q) * ExchangeReference.readout p q

variable (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
include h hp ha hv
theorem resolveD (k : inputs (X q) (mag (X q 0)) (mag (X q 1)) (mag (X q 2)))
    (hq : 0<q) (he : 0<e) :
    Tendsto (partialD p (f 0) X e q) Tilt.ends (𝓝 (released p (f 0) X e q)) ∧
    released p (f 0) X e q =
      tone v q * projected p X v q e + tone (-v) q * projected p X (-v) q e + rest p P X q e := by
  have m (a : Bool) : Measured p a v (kernel p X a q e) := directB hp ha hv a he
  have a : regulated p (f 0) (X q) e q =ᵐ[volume.restrict (Iio 0)]
      fun t => kernel p X false q e t * centered p false t q +
        kernel p X true q e t * centered p true t q := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    exact regulated_eq h hp ha (e := e) k ht hq
  have i := ((m false).1 q hq).add ((m true).1 q hq)
  have u : Tendsto (partialD p (f 0) X e q) Tilt.ends
      (𝓝 (measured p (f 0) X e q - constantAt (X q) * ExchangeReference.readout p q)) :=
    release (W := original p (f 0) (X q) e q) (L := constantAt (X q)) hp ha hq (i.congr a.symm)
  unfold released
  rw [u.limUnder_eq]
  refine ⟨u,?_⟩
  rw [measured,integral_congr_ae a,integral_add ((m false).1 q hq) ((m true).1 q hq),
    integrated_resolve hp ha hv hq (m false),integrated_resolve hp ha hv hq (m true),
    projected,projected,rest]
  ring

theorem splitD (k : inputs K r y z) (hX : Tendsto X pos0 (𝓝 K)) :
    ∀ᶠ q in pos0, ∀ e : ℝ, 0<e →
      Tendsto (partialD p (f 0) X e q) Tilt.ends (𝓝 (released p (f 0) X e q)) ∧
      released p (f 0) X e q =
        tone v q * projected p X v q e + tone (-v) q * projected p X (-v) q e + rest p P X q e := by
  obtain ⟨_,_,u⟩ := (bounds k hX).2
  filter_upwards [u,self_mem_nhdsWithin] with q i hq
  exact fun _ he => resolveD h hp ha hv i.1 hq he

theorem both_at (k : inputs K r y z) (he : 0<e) :
    coefficient p (f 0) K v e =
      (∫ t in Iio (0:ℝ), three p false r y z e t * wave p v t) +
      (∫ t in Iio (0:ℝ), three p true r y z e t * wave p v t) := by
  have m (a : Bool) := (directB (r := r) (y := y) (z := z) hp ha hv a he).2.1 v
  rw [coefficient,← integral_add (m false) (m true)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  exact density_eq h hp ha hv k ht

end MWZ.ExchangeDirect
