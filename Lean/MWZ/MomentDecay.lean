module
public import MWZ.MomentRead
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
open MWZ.OpenEnd MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Past MWZ.Window.Split

/-- Decay on the moving final strip, with the old uniform exponential allowance for the remote past. -/
def decay (V : ℝ → Wave) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ b in future, ∀ t, t≤b →
    Rate.weight 1 t true * ‖V b t‖ ≤ C * |t|^((1:ℝ)/8)

def stripBound (V : ℝ → Wave) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ t in future, ∀ b : ℝ, b<0 → t≤b →
    ‖V b t‖ ≤ C * |t|^((1:ℝ)/8)

lemma decay_of_strip {V : ℝ → Wave} (g : Tie.Small V) (h : stripBound V) : decay V := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨M,v⟩ := g.bound 1 one_pos
  obtain ⟨r,hr,j⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp u
  have a : 0<(-r)^((1:ℝ)/8) := Real.rpow_pos_of_pos (neg_pos.mpr hr) _
  refine ⟨C+|M|/(-r)^((1:ℝ)/8),by positivity,?_⟩
  filter_upwards [v,self_mem_nhdsWithin] with b w hb t ht
  have l := ht.trans_lt (mem_Iio.mp hb)
  rw [add_mul]
  rcases lt_or_ge r t with e|e
  · have k := j (show t ∈ Ioo r 0 from ⟨e,l⟩) b hb ht
    exact ((mul_le_of_le_one_left (norm_nonneg _) (Rate.weights one_pos t true).2).trans k).trans
      (le_add_of_nonneg_right (by positivity))
  have m := Real.rpow_le_rpow (neg_pos.mpr hr).le ((neg_le_neg e).trans (neg_le_abs t))
    (by norm_num : (0:ℝ)≤1/8)
  exact ((w t ht).trans (le_abs_self _)).trans ((show |M| ≤ |M|/(-r)^((1:ℝ)/8)*|t|^((1:ℝ)/8) by
    conv_lhs => rw [← div_mul_cancel₀ |M| a.ne']
    gcongr).trans (le_add_of_nonneg_left (by positivity)))

lemma strip_of_half {V : ℝ → Wave} {C : ℝ} (hC : 0≤C)
    (u : ∀ᶠ t in future, ∀ b : ℝ, b<0 → t≤b → ‖V b t‖ ≤ C * (-t)^((1:ℝ)/2)) :
    stripBound V := by
  refine ⟨C,hC,?_⟩
  filter_upwards [u,Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with t ht he b hb l
  rw [abs_of_neg he.2]
  exact (ht b hb l).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (neg_pos.mpr he.2)
      (by linarith [he.1]) (by norm_num)) hC)

end MWZ.Moment

