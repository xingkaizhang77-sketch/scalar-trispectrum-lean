module
public import MWZ.PastTotal
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli Clock.InIn Clock.Bulk.SK QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Spectrum MWZ.Past

/-- Keep the branch of the current vertex. The mixing sign must still be summed. -/
def mask (a₀ a : Bool) : ℂ := if a₀=a then 1 else 0
lemma mask_le (a₀ a : Bool) : ‖mask a₀ a‖ ≤ 1 := by unfold mask;split <;> simp
def block (p : Model) (k l : Vec) (q a₀ y : Bool) : Weight 2 :=
  fun s t => mask a₀ (s 0) * Split.mixed p k l q y s t

lemma regular (p : Model) {k l : Vec} (hl : 0<mag l) (q a₀ y : Bool) (w : Cutoffs) :
    Order.acceptable w (block p k l q a₀ y) :=
  fun s => continuousOn_const.mul (mix_reg w p k l hl q y s)

lemma growth (p : Model) {k l : Vec} (hl : 0<mag l) (hk : 0<mag k) (q a₀ y : Bool) (s : Signs 2) :
    Spectrum.Uniform (block p k l q a₀ y s) :=
  (Uniform.const _).mul (mixed_growth p hl hk q y s)

variable {p : Model} {d D L : ℝ} (R : Profile p)
  (hd : 0<d) (hD : 0<D) {i j : Vec} (hi : Band d D i) (hj : Band d D j)
  (q a₀ : Bool) (v : ℝ)

include hd hD hi hj in
lemma double (x : Bool) (l : 1≤L) (t : Times 2) (ht : ∀ u, t u ∈ Ico (-L) 0) :
    ‖Tilt.signedEnd v (block p i j q a₀ x) 0 t‖ ≤ Tilt.armB R d D L * majorant L t := by
  have lt : 0<L := by linarith
  have u := all_legs R.ha R.j R.hb R.k lt hd hD
  have c := u.pos
  have h := all_hard R.h R.hv lt
  have m (a : Bool) : ‖mask a₀ a * mid p i (t 0) a‖ ≤ costV p L (legCost d D R.a R.b L) * r L (t 0)^8 :=
    (show ‖mask a₀ a * mid p i (t 0) a‖ ≤ ‖mid p i (t 0) a‖ from by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (mask_le _ _)).trans
      (mid_ok lt u hi (ht 0) p a)
  have b := half_bound lt h (by positivity) (hd.trans_le hj.1) (ht 0) (ht 1)
    (by unfold costV;positivity) m (mix_ok lt u hj (ht 1) p q x)
  have s : Tilt.signedEnd v (block p i j q a₀ x) 0 t =
      (∑ a, Window.Late.half p.m (mag j) (t 0) (t 1) (fun a => mask a₀ a * mid p i (t 0) a) (Window.Late.mix p q x j (t 1)) a) *
        Bulk.power (Δ v) (t 0) := by
    unfold Tilt.signedEnd
    rw [split2,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Window.Late.half,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    change mask a₀ a * (ins _ _ a _ * ins _ _ b _ * external _ _ a _ * external _ _ b _ *
        rline _ (t 0) (t 1) a b) * _ = _
    unfold mid Window.Late.mix
    ring
  rw [s,norm_mul]
  apply (mul_le_mul b.cancel (Tilt.power_norm v l (ht 0).2) (norm_nonneg _)
    ((norm_nonneg _).trans b.cancel)).trans
  simp only [Tilt.armB,Profile.armCost,Late.majorant,Fin.prod_univ_two]
  exact le_of_eq (by ring)

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)

include eq hl in
theorem matched : Compares (openEnd (block p k l q a₀ y) 0 v)
    (fun e => endAt simple e v (block p k l q a₀ y) 0)
    (fun e => endAt damping e v (block p k l q a₀ y) 0) := by
  obtain ⟨R⟩ := available p
  have i : Band (mag l) (mag l) k := ⟨eq.ge,eq.le⟩
  have j : Band (mag l) (mag l) l := ⟨le_rfl,le_rfl⟩
  exact compareEnd (regular p hl q a₀ y) (growth p hl (eq.symm ▸ hl) q a₀ y)
    (Tilt.arm_degrees R _ _).2 (fun _ => double R hl hl i j q a₀ v y)
end MWZ.Branch
