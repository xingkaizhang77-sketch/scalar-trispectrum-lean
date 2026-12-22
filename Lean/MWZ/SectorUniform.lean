module
public import MWZ.SectorRead
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Uniform extraction for all past surfaces. Discrete rescalings leave the desired phase unchanged. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

open MWZ.Moving MWZ.Probe
open MWZ.Spectrum (pos0)
variable (p : Model) {k r s e δ : ℝ}

def leading (w : Cutoffs) (p : Model) (k r e δ s : ℝ) (u : Bool) :=
  if u then Sample.bothSoft w p e δ (Geometry.quad k r 0) s
  else Sample.independent w p e δ (Geometry.quad k r 0)

lemma turn (w : Cutoffs) (u : Bool) (hs : 0<s) :
    leading w p k r e δ (period p.m s) u = leading w p k r e δ s u := by
  cases u
  · rfl
  · simp only [leading,ite_true,Sample.bothSoft,period,
      Sample.piece_step w p e δ _ (shift_pos p.m hs),Sample.piece_step w p e δ _ hs,neg_neg]

def shrink (m s : ℝ) (n : ℕ) := s * (gain m)⁻¹ ^ n
lemma smaller (m : ℝ) (hs : 0<s) (n : ℕ) : 0<shrink m s n := by
  unfold shrink gain
  positivity

lemma shrinking (m : ℝ) (hm : 0<m) (hs : 0<s) :
    Tendsto (shrink m s) atTop pos0 := by
  have h : 1<gain m := one_lt_pow₀ (Real.one_lt_exp_iff.mpr (by positivity)) (by decide)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall (smaller m hs)⟩
  unfold shrink
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0≤(gain m)⁻¹ by positivity) (inv_lt_one_of_one_lt₀ h)).const_mul s

lemma turns (w : Cutoffs) (u : Bool) (hs : 0<s) (n : ℕ) :
    leading w p k r e δ (shrink p.m s n) u = leading w p k r e δ s u := by
  induction n with
  | zero => simp [shrink]
  | succ n ih =>
    rw [← turn p w u (smaller p.m hs (n+1)),
      show period p.m (shrink p.m s (n+1)) = shrink p.m s n by
        have h : gain p.m ≠ 0 := by unfold gain; positivity
        rw [show ∀ y, period p.m y = y * gain p.m by intro y; unfold period Moving.shift gain; ring]
        simp only [shrink,pow_succ]
        field_simp]
    exact ih

variable {ι : Type} {l : Filter ι} {E S J : ι → ℝ} (soft : Tendsto S l pos0)
  (limit : ∀ᶠ x in l, 0<E x ∧ E x ≤ 1)
  (rate : Tendsto (fun x => Tilt.rate (S x) (E x)) l (𝓝 0))
  (fresh : ∀ᶠ x in l, 0≤J x)

include soft limit rate fresh in
lemma uniform (hk : 0<k) (hr : 0<r) (u : Bool) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in l, ∀ w : Cutoffs,
      dist (Sample.channelPart w p (E i) (J i) (Geometry.quad k r) (S i) u)
        (leading w p k r (E i) (J i) (S i) u) < ε := by
  have t : Tendsto (@Prod.fst ι Cutoffs) (l ×ˢ ⊤) l := tendsto_fst
  obtain ⟨Y,H⟩ := Geometry.realizable hk hr
  have h := Sample.extraction p H (soft.comp t) (t.eventually limit)
    (rate.comp t) Prod.snd (t.eventually fresh) u
  obtain ⟨pa,ha,pb,hb,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp h ε hε)
  filter_upwards [ha] with i hi
  intro w
  have v := h hi (y:=w) (eventually_top.mp hb w)
  rw [dist_zero_right] at v
  rw [dist_eq_norm]
  exact v
end MWZ.Sector
