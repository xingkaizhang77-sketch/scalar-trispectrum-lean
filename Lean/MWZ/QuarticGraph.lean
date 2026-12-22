module
public import MWZ.QuarticFour
/-! Recover both charge orientations of the physical graph and verify outer integrability. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}

open Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed
variable {g : Action.Grad} {pot f u : Wave} (h : EOM p g pot f u)
    (hp : External.Physical p P) {i j : Vec} {r s : ℝ}

variable (hi : mag i=k) (hj : mag j=1) (hk : 0<k) (hb : B<0)

lemma val_conj {F J : Wave} (h : ∀ t≤B, F t = conj (J t)) :
    val e B F = conj (val e B J) := by
  rw [val,val,← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  simp [h t ht,damp,← Complex.exp_conj]

include h hp hi hj hk hb
theorem branch_eq (a : Bool) :
    val e B (outer p (f 0) i j true a) = val e B (kernel p a k) := by
  have := SoftRetarded.path_limit.neBot
  unfold val
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [outer,(packet_limit h hp hi hj hk ((mem_Iic.mp ht).trans_lt hb) a).limUnder_eq]

theorem branch_conj (a : Bool) :
    val e B (outer p (f 0) i j false a) = conj (val e B (kernel p (!a) k)) := by
  have := SoftRetarded.path_limit.neBot
  apply val_conj
  exact fun _ ht => (reverse_limit h hp hi hj hk (ht.trans_lt hb) a).limUnder_eq

theorem graph_eq :
    graph p (f 0) i j true e B = whole p e B k := by
  unfold graph whole total
  rw [branch_eq h hp hi hj hk hb,branch_eq h hp hi hj hk hb]

theorem graph_reverse :
    graph p (f 0) i j false e B = conj (whole p e B k) := by
  unfold graph whole total
  rw [branch_conj h hp hi hj hk hb,branch_conj h hp hi hj hk hb,map_add,add_comm]
  rfl

theorem exists_integral (he : 0<e) (hu : k≤1) (a q : Bool) :
    IntegrableOn (fun t => damp e t * outer p (f 0) i j q a t) (Iic B) := by
  have := SoftRetarded.path_limit.neBot
  have m (b : Bool) := (kernel_family b hp).integrable he hb (show k∈small from ⟨hk,hu⟩)
  cases q
  · refine (conjCLE.toContinuousLinearMap.integrable_comp (m (!a))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    change conj (_ * _) = _
    rw [outer,(reverse_limit h hp hi hj hk ((mem_Iic.mp ht).trans_lt hb) a).limUnder_eq]
    simp [damp,← Complex.exp_conj]
  · apply (m a).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [outer,(packet_limit h hp hi hj hk ((mem_Iic.mp ht).trans_lt hb) a).limUnder_eq]
end MWZ.Quartic
