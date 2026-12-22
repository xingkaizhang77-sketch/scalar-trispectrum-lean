module
public import MWZ.ExchangeAbel

/-! At each positive soft momentum take the vacuum boundary value *before*
reading its two oscillatory coefficients.  The two nonconvergent carriers
are kept intact when applying the iterated limits to the remainder. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Spectrum MWZ.External MWZ.Triad

def Terminal (F : ℝ → ℝ → ℂ) (v : ℝ) (A : ℂ) : Prop :=
  (∀ᶠ q in pos0, Tendsto (F q) pos0 (𝓝 (limUnder pos0 (F q)))) ∧
  Tendsto (Triad.sample v (fun q => limUnder pos0 (F q))) pos0 (𝓝 A)

variable {F U W R : ℝ → ℝ → ℂ} {v : ℝ} {A B : ℂ}
lemma terminal (hv : v ≠ 0) (ha : Reads U A) (hb : Reads W B) (he : Reads R 0)
    (ht : ∀ᶠ q in pos0, ∀ᶠ e in pos0,
      F q e = tone v q * U q e + tone (-v) q * W q e + R q e) :
    Terminal F v A := by
  obtain ⟨L,t,u⟩ := ha
  obtain ⟨M,r,s⟩ := hb
  obtain ⟨N,a,b⟩ := he
  have eq : ∀ᶠ q in pos0, Tendsto (F q) pos0
      (𝓝 (tone v q * L q + tone (-v) q * M q + N q)) := by
    filter_upwards [t,r,a,ht] with q i j k h
    exact (((i.const_mul _).add (j.const_mul _)).add k).congr' (h.mono fun _ e => e.symm)
  refine ⟨eq.mono fun _ h => by rw [h.limUnder_eq]; exact h,?_⟩
  have cv {Z : Wave} {C : ℂ} (h : Tendsto Z pos0 (𝓝 C)) (w : ℝ) :
      Tendsto (fun q => tone w q * (Z q - C)) pos0 (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_iff_norm_sub_tendsto_zero.mp h).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [norm_mul,tone,amp_unit w hq,one_mul]
  apply identify (B := B) hv
  have d := ((cv u v).add (cv s (-v))).add b
  rw [zero_add,zero_add] at d
  apply d.congr'
  filter_upwards [eq] with q h
  rw [h.limUnder_eq]
  ring

lemma undamped {Z : Wave} (h : Tendsto Z pos0 (𝓝 A)) : Reads (fun _ e => Z e) A :=
  ⟨fun _ => A,.of_forall fun _ => h,tendsto_const_nhds⟩

end MWZ.ExchangeAbel
