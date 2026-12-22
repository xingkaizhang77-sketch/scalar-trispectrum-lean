module
public import MWZ.GeneralCyclic
public import MWZ.GeneralBPath

/-! At every sufficiently small positive soft momentum each selected
line is a legal input to the full propagator. The two cyclic ledgers
can thus be compared on actual paths without a regularity hypothesis. -/
open Clock Clock.Bulk Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralB
open MWZ.Window MWZ.Spectrum MWZ.General

private lemma apart (a b : Vec) (h : mag b < mag a) : 0 < mag (a+b) :=
  lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr h.ne')) (soft_gap a b)

set_option maxHeartbeats 600000 in
private theorem legal {K : Mom} (k : Conserved K)
    (a : mag (K 3) < mag (K 0)) (b : mag (K 3) < mag (K 1))
    (c : mag (K 3) < mag (K 2)) (d : 0 < mag (K 3)) :
    Regular Window.single K := by
  have s0 := apart _ _ a
  have s1 := apart _ _ b
  have s2 := apart _ _ c
  unfold Conserved at k
  have t0 : 0 < mag (K 1 + K 2) := by
    rw [show K 1 + K 2 = -(K 0 + K 3) by
      apply eq_neg_of_add_eq_zero_left; rw [← k]; abel,mag_flip]
    exact s0
  have t1 : 0 < mag (K 0 + K 2) := by
    rw [show K 0 + K 2 = -(K 1 + K 3) by
      apply eq_neg_of_add_eq_zero_left; rw [← k]; abel,mag_flip]
    exact s1
  have t2 : 0 < mag (K 0 + K 1) := by
    rw [show K 0 + K 1 = -(K 2 + K 3) by
      apply eq_neg_of_add_eq_zero_left; rw [← k]; abel,mag_flip]
    exact s2
  have t3 : 0 < mag (K 1 + K 0) := add_comm (K 0) (K 1) ▸ t2
  simp [Regular,Window.single,attach,singleBE,singleC,plain,bits,choicesB,choicesC,
    chargedChoices,Pick.regular,Item.reroute,List.getD,d,d.trans a,d.trans b,d.trans c,s0,s1,t0,t1,t2,t3]

variable {D : Central.Data} {X : ℝ → Mom} {s : ℝ → Vec}

theorem Path.regular (h : Path D X s) :
    ∀ᶠ q in pos0, Conserved (withSoft (keep X q) (s q)) ∧
      Regular Window.single (withSoft (keep X q) (s q)) := by
  obtain ⟨rx,ry,rz,_⟩ := Clock.Paper.hard_ratios D.hx D.hy D.hz
  have t : Tendsto (fun q : ℝ => q) pos0 (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h.soft,h.conserved,t.eventually_lt h.first ry,
      t.eventually_lt h.second rz,t.eventually_lt h.third rx] with q hq e k a b c
  have d : Conserved (withSoft (keep X q) (s q)) := k
  exact ⟨d,legal d (e.trans_lt a) (e.trans_lt b) (e.trans_lt c) ((mem_Ioi.mp hq).trans_eq e.symm)⟩

theorem Path.cyclic {p : Model} {g : Action.Grad} {pot f v : Wave}
    (h : Path D X s) (m : EOM p g pot f v) :
    ∀ᶠ q in pos0, ∀ w : Cutoffs,
      orders (Selection.selected Selection.fourth Link.full) w p (f 0) (withSoft (keep X q) (s q)) =
      integrals cyclicLedger w p (withSoft (keep X q) (s q)) := by
  filter_upwards [h.regular] with q a w
  exact dyson_cyclic p w _ m a.1 a.2

end MWZ.GeneralB
