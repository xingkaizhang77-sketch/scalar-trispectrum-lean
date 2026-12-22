module
public import MWZ.RawOrder
/-! At each hard ratio evaluate all four oscillations directly from
the unshifted vertex moments with the direct finite part only. -/
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Common
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe MWZ.Order
open MWZ.Local Shared
variable (p : Model) {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

open MWZ.Span MWZ.Spectrum
lemma phase (K : Mom) (j : 0<mag (K 1)) (l : 0<mag (K 3))
    (u : mag (K 0) = mag (K 1)) (v : mag (K 2) = mag (K 3))
    (f : K 0 + K 1 = 0) (g : K 2 + K 3 = 0)
    {s : ℝ} (hs : 0<s) (ha : p.α≠0) :
    Joint (diagonal p s K) (printed p s K) := by
  have z : mag (K 0 + K 1) = 0 := by rw [f];simp [mag,scalar]
  have t : mag (K 2 + K 3) = 0 := by rw [g];simp [mag,scalar]
  have pair (a q : Bool) : Joint (paired p s K a q)
      (joinedAt s p.m a (out p (K 1) q) (out p (K 3) (!q))) := by
    have e := Shared.product ((direct_read p j u z q a).scale (amplitude s p.m a))
      (direct_read p l v t (!q) a)
    simp only [sumAt,score,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,
      Pi.smul_apply,smul_eq_mul,mul_assoc] at e
    unfold Probe.paired joinedAt sumAt
    exact e
  rw [Probe.printed,← both p (K 1) (K 3) j l ha hs]
  unfold Probe.diagonal
  simp only [signalPair,Fintype.sum_bool]
  exact ((pair true true).add (pair true false)).add ((pair false true).add (pair false false))

lemma sorted_read (K : Mom) (j : 0<mag (K 1)) (l : 0<mag (K 3))
    (u : mag (K 0) = mag (K 1)) (v : mag (K 2) = mag (K 3))
    (f : K 0 + K 1 = 0) (g : K 2 + K 3 = 0) (o : mag (K 1) ≤ mag (K 3))
    (hl : 0<p.l) (ha : p.α≠0) {s : ℝ} (hs : 0<s) :
    Joint (kept p s K) (Moving.paper p (K 1) (K 3) s - Trace.harmonics p K) := by
  have e : flipAt K = false := decide_eq_false (by linarith)
  have b := Local.identify p (K 1) (K 3) j l ha
  rw [decide_eq_false o.not_gt] at b
  rw [Local.sum_paper,add_sub_right_comm,← b,← evaluate p K j l]
  have t (q : Bool) := crossed_joint (finite p j u f hl q) (finite p l v g hl (!q)) false
  have x : Joint (factor p K) (pairedAt p (K 1) (K 3) false) := by
    unfold factor
    simp only [e,pairedAt,Fintype.sum_bool]
    exact (t true).add (t false)
  exact x.add (phase p K j l u v f g hs ha)

include H in
theorem scaled_read (hl : 0<p.l) (ha : p.α≠0) :
    let B := sortedMom (X 0)
    ∀ᶠ h in pos0, ∀ s : ℝ, 0<s →
      let K := Span.change B h
      Joint (kept p s K) (Moving.paper p (K 1) (K 3) s - Trace.harmonics p K) := by
  intro B
  have i := Trace.pos H 1
  have j := Trace.pos H 3
  filter_upwards [Ioo_mem_nhdsGT (div_pos j i)] with h hh
  intro s hs K
  have o : mag (B 1) < mag (Mean.up h (B 3)) := by
    rw [Mean.size hh.1,lt_div_iff₀ hh.1,mul_comm]
    exact (lt_div_iff₀ i).mp hh.2
  have m : mag (Mean.up h (B 2)) = mag (Mean.up h (B 3)) := by
    rw [Mean.size hh.1,Mean.size hh.1,(Trace.aligned H).1.2]
  have z : Mean.up h (B 2) + Mean.up h (B 3) = 0 := by
    funext n
    change B 2 n / h + B 3 n / h = 0
    rw [← add_div,show B 2 n + B 3 n = 0 from congrFun (Trace.aligned H).2 n,zero_div]
  exact sorted_read p K i (Mean.pos hh.1 j) (Trace.aligned H).1.1 m
    (Surface.early H) z o.le hl ha hs
end MWZ.Common
