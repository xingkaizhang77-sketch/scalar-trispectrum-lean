module
public import MWZ.EndBranch
/-! The two nonlocal powers use the raw, signed two-time arms.
The soft momentum is allowed to vary with both independent regulators. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
abbrev joint := (atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)
abbrev Point := ℝ × ℝ
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)
    (hz : k+l=0) (q u : Bool)
def signed (k l : Vec) (q u : Bool) (t : ℝ) :=
  ∑ z : Order.Tag, Tilt.valued p (!q) (!u) k l (t⁻¹/2) z

include hl eq hz in
theorem signed_limit :
    Tendsto (signed p k l q u) atTop (𝓝 (sumAt (index p.m u) (out p l q))) := by
  have i := (Past.all_right p (eq.symm ▸ hl) hl eq hz (!q) (!u)).comp half_inv
  simp only [Bool.not_not] at i
  exact i

lemma norm_amp (s m : ℝ) (b u : Bool) : ‖amp s m b u‖ = ‖amp 1 m b u‖ := by
  have t (s : ℝ) : ‖Modes.osc m s‖ = 1 := by
    simp [Modes.osc,norm_exp,ix]
  cases b <;> cases u <;> simp [amp,term,t]

def same (s : ℝ) (K : Mom) (t : Point) (u q : Bool) :=
  (amp s p.m true u * amp s p.m false u) *
    (signed p (K 0) (K 1) q u t.1 * signed p (K 2) (K 3) (!q) u t.2)
def diagonal (s : ℝ) (K : Mom) (t : Point) := ∑ u, ∑ q, same p s K t u q
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)

include H in
theorem same_limit (s : Point → ℝ) : let K := X 0
    Tendsto (fun t => same p (s t) K t u q -
      joinedAt (s t) p.m u (out p (K 1) q) (out p (K 3) (!q))) joint (𝓝 0) := by
  intro K
  have b := H.lower.trans_le (H.refband 1 (by decide)).1
  have c := H.lower.trans_le (H.refband 3 (by decide)).1
  have L := (signed_limit p b H.pairs.1 H.zero.1 q u).comp (show Tendsto Prod.fst joint atTop from tendsto_fst)
  have R := (signed_limit p c H.pairs.2 H.zero.2 (!q) u).comp (show Tendsto Prod.snd joint atTop from tendsto_snd)
  have v := (((L.mul R).sub_const (sumAt (index p.m u) (out p (K 1) q) *
    sumAt (index p.m u) (out p (K 3) (!q)))).norm).const_mul
      (‖amp 1 p.m true u‖ * ‖amp 1 p.m false u‖)
  dsimp only [K] at v
  rw [sub_self,norm_zero,mul_zero] at v
  apply squeeze_zero_norm' _ v
  exact .of_forall fun t => by
    rw [same,joinedAt,← mul_sub,norm_mul,norm_mul,norm_amp (s t),norm_amp (s t)]
    exact le_rfl

include H in
theorem diagonal_limit (ha : p.α≠0) (s : Point → ℝ) (hs : ∀ᶠ t in joint, 0<s t) :
    Tendsto (fun t => diagonal p (s t) (X 0) t - printed p (s t) (X 0)) joint (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun u _ => tendsto_finsetSum Finset.univ
    fun q _ => same_limit p q u H s
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib] at h
  apply h.congr'
  filter_upwards [hs] with t ht
  rw [printed,← both p _ _ (H.lower.trans_le (H.refband 1 (by decide)).1)
    (H.lower.trans_le (H.refband 3 (by decide)).1) ha ht]
  rfl
end MWZ.Branch
