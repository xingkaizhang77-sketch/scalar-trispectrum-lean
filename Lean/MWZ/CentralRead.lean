module
public import MWZ.CentralJoint
public import MWZ.PhaseExamples
public import MWZ.BDWave
/-! Direct readout from the contour and the integer series. -/
open Complex Filter Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Original.Bridge
variable (p : Model) (n : ℕ) (K : Mom) (s : ℝ)

def seriesAt (u : Bool) (h : ℝ) :=
  ∑' d, Series.combine (left p u) (right p u)
    (fun t i j => Series.chart (endAt p u) n t i j h) d

def wave := SK.abel (joint p n K s) - pack K (fun u => seriesAt p n u (ratio K))

lemma evaluation (hh : 0 < ratio K) {z : ℂ} (a : Reads p K n s z) :
    wave p n K s = z ∧
    Evaluates (fun e r => treeFP p K n s e r - joint p n K s e r) 0 := by
  obtain ⟨v,h,t,c⟩ := a
  have r : (fun u => seriesAt p n u (ratio K)) = v :=
    funext fun u => (h u).2.1.tsum_eq
  rw [wave,joint_eq p n K hh,r,SK.abel_eq c,add_sub_cancel_right]
  exact ⟨rfl,by simpa only [neg_one_mul,←sub_eq_add_neg,sub_self] using t.add (c.scale (-1))⟩

theorem distinction (w : ℝ) (i : ℕ) : Δ w ≠ (i:ℂ) := by
  intro h
  have t := congrArg Complex.re h
  norm_num [Δ,ix] at t
  rcases le_or_gt i 1 with e|e
  · have a : (i:ℝ) ≤ 1 := by exact_mod_cast e
    linarith
  · have a : (2:ℝ) ≤ i := by exact_mod_cast Nat.succ_le_of_lt e
    linarith

variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Probe.Family Y X a d D)
include H in
theorem fixed_ratio (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (ha : p.α ≠ 0) (hs : 0<s) :
    FromTree p (X 0) n s Y (wave p n (X 0) s) ∧
    Evaluates (fun e r => treeFP p (X 0) n s e r - joint p n (X 0) s e r) 0 ∧
    (∀ m, wave p m (X 0) s = wave p n (X 0) s) ∧
    wave p n (X 0) s = (TeX.collapsedFinite p.α p.Λ p.c p.l p.m
      (mag (X 0 1)) (mag (X 0 1)) (mag (X 0 3)) (mag (X 0 3)) s : ℂ) := by
  have eq (j : ℕ) := evaluation p j (X 0) s (sorted H).1 (measured p j s H ha hs)
  have r := (eq n).1
  exact ⟨(from_tree p n s H g pot hg ha hs _).2 r,(eq n).2,
    fun m => (eq m).1.trans r.symm,r⟩

open Probe.Geometry in
theorem physical_scales (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (ha : p.α ≠ 0) (hl : 0<p.l) {k l : ℝ} (hk : 0<k) (ht : 0<l) :
    ∃ Y, Probe.Family Y (quad k l) (min k l) (min k l) (max k l) ∧
    ∀ j : ℕ, ∀ t : ℝ, 0<t →
      let M := quad k l 0
      let z := wave p j M t
      FromTree p M j t Y z ∧
      Evaluates (fun e r => treeFP p M j t e r - joint p j M t e r) 0 ∧
      (∀ m, wave p m M t = z) ∧
      (∀ P : Vec, mag P = 1/2 → Evaluates (signalIntegral p P k k l l t) z) ∧
      z = (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k l l t : ℂ) := by
  obtain ⟨u,hu⟩ := realizable hk ht
  obtain ⟨_,b,_,d⟩ := lengths hk ht (Set.left_mem_Icc.mpr (lt_min hk ht).le)
  refine ⟨u,hu,?_⟩
  intro j t h M z
  obtain ⟨f,r,o,e⟩ := fixed_ratio p j t hu g pot hg ha h
  have a : z = (TeX.collapsedFinite p.α p.Λ p.c p.l p.m k k l l t : ℂ) := by
    simpa only [z,M,Probe.Geometry.quad,Link.mom,b,d] using e
  refine ⟨f,r,o,?_,a⟩
  intro P hP
  rw [a,← Paper.FiniteMatch.collapsed_eq]
  exact finite_four p P hP ha hl.ne' hk hk ht ht h

end MWZ.Central
