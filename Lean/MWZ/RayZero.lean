module
public import MWZ.RaySoft
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! A common final surface allows the two soft and switching limits in either order. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Pure
open MWZ.LogPlane MWZ.Window MWZ.Sector

open MWZ.Spectrum
lemma boundary {F : ℝ → ℕ → ℂ} {C : ℝ}
    (l : ∀ d, 0<d → Tendsto (F d) atTop (𝓝 (limUnder atTop (F d))))
    (b : ∀ᶠ n in atTop, ∀ d, 0<d → ‖F 0 n - F d n‖ ≤ C*d) :
    Tendsto (F 0) atTop (𝓝 (limUnder atTop (F 0))) ∧
    Tendsto (fun d => limUnder atTop (F d)) pos0 (𝓝 (limUnder atTop (F 0))) := by
  have t : Tendsto (fun d : ℝ => C*d) pos0 (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      (show Tendsto (fun d : ℝ => C*d) (𝓝 0) (𝓝 (C*0)) from tendsto_id.const_mul C))
  have c : CauchySeq (F 0) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨d,hd,h⟩ := ((show ∀ᶠ d in pos0, 0<d from self_mem_nhdsWithin).and
      (t.eventually (gt_mem_nhds (show 0<ε/3 by positivity)))).exists
    obtain ⟨N,v⟩ := eventually_atTop.1 (b.and (Metric.tendsto_nhds.1 (l d hd)
      (ε/6) (by positivity)))
    have a (n : ℕ) (hn : n≥N) : dist (F 0 n) (limUnder atTop (F d)) < ε/2 := by
      apply (dist_triangle _ (F d n) _).trans_lt
      have u : dist (F 0 n) (F d n) ≤ C*d := by rw [dist_eq_norm];exact (v _ hn).1 d hd
      change C*d < ε/3 at h
      linarith [(v _ hn).2]
    refine ⟨N,fun m hm n hn => ?_⟩
    apply (dist_triangle _ (limUnder atTop (F d)) _).trans_lt
    rw [dist_comm _ (F 0 n)]
    linarith [a _ hm,a _ hn]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
  have y : Tendsto (F 0) atTop (𝓝 (limUnder atTop (F 0))) := by rw [hx.limUnder_eq];exact hx
  refine ⟨y,?_⟩
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ t
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [norm_sub_rev]
  exact le_of_tendsto (y.sub (l d hd)).norm (b.mono fun n hn => hn d hd)

variable (w : Cutoffs) (hb : -1 ≤ w.b) {θ : ℝ} (h : Allowed θ θ) (p : Model)
  (hp : 0<p.l) {k r s : ℝ} (hk : 0<k) (kr : k<r) (hs : 0<s)
include hb h hp hk kr hs
theorem no_switch (z : Bool) :
    Tendsto (raw w θ p k r s 0 z) atTop (𝓝 (result w θ p k r s 0 z)) ∧
    Tendsto (fun δ => result w θ p k r s δ z) pos0 (𝓝 (result w θ p k r s 0 z)) := by
  obtain ⟨C,_,b⟩ := six_stable w h p hk (hk.trans kr) z
  have j := shrinking p.m (Action.mu_pos p.principal) hs
  have eq (d : ℝ) (hd : 0≤d) : result w θ p k r s d z =
      limUnder atTop (fixedAt w θ p k r s d z) := by
    unfold result limUnder
    rw [Filter.map_congr (at_ray w h p hk (hk.trans kr) hs hd z)]
  have l (d : ℝ) (hd : 0<d) : Tendsto (fixedAt w θ p k r s d z) atTop
      (𝓝 (limUnder atTop (fixedAt w θ p k r s d z))) := by
    rw [← eq d hd.le,recovers w hb h p hp hk kr hs hd]
    exact (soft w hb h p hp hk kr hs hd z).congr' (at_ray w h p hk (hk.trans kr) hs hd.le z)
  have a : ∀ᶠ n in atTop, ∀ d : ℝ, 0<d →
      ‖fixedAt w θ p k r s 0 z n - fixedAt w θ p k r s d z n‖ ≤ C*d := by
    filter_upwards [j.eventually b] with n u
    intro d hd
    simpa only [fixedAt,gap,sub_self,zero_sub,abs_neg,abs_zero,zero_add,abs_of_pos hd] using
      u (le_refl 0) (le_refl 0) (le_refl 0) hd.le
  obtain ⟨m,f⟩ := boundary (F:=fun d => fixedAt w θ p k r s d z) l a
  rw [eq 0 le_rfl]
  refine ⟨m.congr' (at_ray w h p hk (hk.trans kr) hs le_rfl z).symm, f.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (eq d (mem_Ioi.mp hd).le).symm
end MWZ.Pure
