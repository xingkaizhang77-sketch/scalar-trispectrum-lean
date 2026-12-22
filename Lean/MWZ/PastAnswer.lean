module
public import MWZ.PastRemain
/-! The product of the individual exponentials has the same limit
as the polynomially weighted common cutoff for the physical complex coefficient. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Past
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Probe MWZ.Spectrum MWZ.Moving
variable (p : Model) {k l : Vec} (hk : 0<mag k) (hl : 0<mag l)
    (eq : mag k = mag l) (hz : k+l=0) (q u : Bool)

lemma twice : Tendsto (fun e : ℝ => 2*e) pos0 pos0 := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [ContinuousWithinAt] using ((continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)).const_mul (2:ℝ)
  filter_upwards [self_mem_nhdsWithin] with e he
  exact mul_pos (by norm_num) he

include hk hl eq in
lemma two_time :
    Tendsto (combined p q u k l) pos0 (𝓝 0) := by
  unfold combined; simpa only [zero_add,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun y _ =>
      (difference p hl eq (!q) y (index p.m (!u))).add (difference p hk eq.symm (!q) y (index p.m (!u)))

include hk hl eq hz in
theorem all_right :
    Tendsto (fun e => ∑ z, Tilt.valued p q u k l e z)
      pos0 (𝓝 (sumAt (index p.m (!u)) (out p l (!q)))) := by
  obtain ⟨z,v⟩ := direct_limit p hk hl q u eq hz
  have h := (((read p hk hl q u eq hz).comp twice).add (v.sub (v.comp twice))).add
    (two_time p hk hl eq q u)
  rw [sub_self,add_zero,add_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  exact (separation p hk hl q u he.1 he.2.le).symm

variable (K : Mom) (h2 : 0<mag (K 2)) (h3 : 0<mag (K 3))

include h2 h3 in
theorem finish (aligned : mag (K 2) = mag (K 3)) (zero : K 2 + K 3 = 0) :
    Tendsto (Tilt.result p q u K) pos0 (𝓝 (finalCoeff p K q u)) := by
  rw [finalCoeff,Flux.weights u _ _ (Flux.neg p q _)]
  exact (all_right p h2 h3 aligned zero q u).const_mul _

abbrev Flow := pos0.curry Tilt.scan

lemma start : Tendsto Prod.fst Flow pos0 := tendsto_fst.mono_left curry_le_prod
lemma ratio : Tendsto (fun t => t.2.2) Flow pos0 :=
  (show Tendsto Prod.snd Tilt.scan pos0 from tendsto_snd.mono_left curry_le_prod).comp
    (show Tendsto Prod.snd Flow Tilt.scan from tendsto_snd.mono_left curry_le_prod)

include h2 h3 in
theorem waves (aligned : mag (K 2) = mag (K 3)) (zero : K 2 + K 3 = 0) :
    Tendsto (fun t => Tilt.harmonics p K t.1 t.2.2 - released p K t.2.2) Flow (𝓝 0) := by
  have v (b r : Bool) : Tendsto (fun t => wave p b r t.2.2 * Tilt.result p b r K t.1 -
      wave p b r t.2.2 * finalCoeff p K b r) Flow (𝓝 0) := by
    have j := (((finish p b r K h2 h3 aligned zero).comp start).sub_const (finalCoeff p K b r)).norm
    rw [sub_self,norm_zero] at j
    apply squeeze_zero_norm' _ j
    filter_upwards [ratio.eventually self_mem_nhdsWithin] with t ht
    rw [← mul_sub,norm_mul,unit p b r ht,one_mul]
    exact le_rfl
  simpa only [Tilt.harmonics,released,← Finset.sum_sub_distrib,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun r _ => v b r
end MWZ.Past
