module
public import MWZ.SwitchEnd
/-! Identification of each charge routing and each sign of the
nonlocal oscillation, uniformly in the phase of the soft momentum. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e : ℝ)

open MWZ.Angle MWZ.Moving MWZ.Spectrum MWZ.FiniteCollapsed
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a : ℝ} (H : Family Y X a d D)
  {ι : Type} {l : Filter ι} {E S : ι → ℝ} (soft : Tendsto S l pos0)
  (release : Tendsto E l pos0)

def term (K : Mom) (s e : ℝ) (u q : Bool) :=
  (amp s p.m true u * amp s p.m false u) *
    (arm p (K 0) (K 1) q u e * arm p (K 2) (K 3) (!q) u e)

def result (K : Mom) (s e : ℝ) := ∑ u, ∑ q, term p K s e u q

include H in
theorem result_window (s : ℝ) (he : 0<e) (he' : e≤1) :
    Tendsto (fun t => bothSoft (windowAt t) p e (X 0) s)
      Tilt.ends (𝓝 (result p (X 0) s e)) := by
  simp only [bothSoft,fold_exact,result]
  have a (i : Fin 4) := H.lower.trans_le (H.refband i i.isLt).1
  exact tendsto_finsetSum Finset.univ fun u _ => tendsto_finsetSum Finset.univ fun q _ =>
    ((arm_window p (a 0) (a 1) q u he he').mul
      (arm_window p (a 2) (a 3) (!q) u he he')).const_mul _

lemma arm_limit {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l)
    (hz : k+l=0) (q u : Bool) :
    Tendsto (arm p k l q u) pos0 (𝓝 (sumAt (index p.m u) (out p l q))) := by
  have h := Past.all_right p (eq.symm ▸ hl) hl eq hz (!q) (!u)
  simp only [Bool.not_not] at h
  exact h

include H release in
lemma term_limit (S : ι → ℝ) (q u : Bool) : let K := X 0
    Tendsto (fun t => term p K (S t) (E t) u q -
      joinedAt (S t) p.m u (out p (K 1) q) (out p (K 3) (!q))) l (𝓝 0) := by
  intro K
  have b := H.lower.trans_le (H.refband 1 (by decide)).1
  have c := H.lower.trans_le (H.refband 3 (by decide)).1
  have L := (arm_limit p b H.pairs.1 H.zero.1 q u).comp release
  have R := (arm_limit p c H.pairs.2 H.zero.2 (!q) u).comp release
  have v := (((L.mul R).sub_const (sumAt (index p.m u) (out p (K 1) q) *
    sumAt (index p.m u) (out p (K 3) (!q)))).norm).const_mul
      (‖amp 1 p.m true u‖ * ‖amp 1 p.m false u‖)
  dsimp only [K] at v
  rw [sub_self,norm_zero,mul_zero] at v
  apply squeeze_zero_norm' _ v
  exact .of_forall fun t => by
    rw [term,joinedAt,← mul_sub,norm_mul,norm_mul,Branch.norm_amp (S t),Branch.norm_amp (S t)]
    exact le_rfl

include H release in
theorem waveform (ha : p.α≠0) (S : ι → ℝ) (hs : ∀ᶠ t in l, 0<S t) :
    Tendsto (fun t => result p (X 0) (S t) (E t) - printed p (S t) (X 0)) l (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun u _ => tendsto_finsetSum Finset.univ
    fun q _ => term_limit p H release S q u
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib] at h
  apply h.congr'
  filter_upwards [hs] with t ht
  rw [printed,← both p _ _ (H.lower.trans_le (H.refband 1 (by decide)).1)
    (H.lower.trans_le (H.refband 3 (by decide)).1) ha ht]
  rfl
end MWZ.Switch
