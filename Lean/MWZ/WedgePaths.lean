module
public import MWZ.WedgeFuture
/-! Two independent approaches to the future. No restriction on their relative rates. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Wedge
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

abbrev joint := pos0 ×ˢ future

def W (a b : ℝ) := Switch.windowAt (a,b)
lemma window_eq {a b : ℝ} (ha : a<0) (hb : b<0) : W a b = restrictTo a b ha hb := by
  rw [W,Switch.windowAt,dite_eq_left (show (a,b).1 < 0 ∧ (a,b).2 < 0 from ⟨ha,hb⟩)]
  rfl

lemma early {a : ℝ} (ha : a < 0) : Tendsto (fun h : ℝ => a/h) pos0 atBot := by
  apply tendsto_atBot.2
  intro t
  have m : Tendsto (fun h : ℝ => t*h) pos0 (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul t
  filter_upwards [self_mem_nhdsWithin,m.eventually (Ioi_mem_nhds ha)] with y hy ht
  exact (div_le_iff₀ (mem_Ioi.mp hy)).2 (le_of_lt ht)

lemma ht : Tendsto Prod.fst joint pos0 := tendsto_fst
lemma bt : Tendsto Prod.snd joint future := tendsto_snd
lemma start : ∀ᶠ x in joint, 0<x.1 ∧ x.2<0 :=
  (ht.eventually self_mem_nhdsWithin).and (bt.eventually self_mem_nhdsWithin)

lemma both : Tendsto (fun x : ℝ × ℝ => x.1*x.2) joint future := by
  have t := (tendsto_nhdsWithin_iff.mp ht).1.mul (tendsto_nhdsWithin_iff.mp bt).1
  rw [zero_mul] at t
  exact tendsto_nhdsWithin_iff.mpr ⟨t,start.mono fun _ h => mul_neg_of_pos_of_neg h.1 h.2⟩

lemma one (hh : 0<h) : Tendsto (fun b : ℝ => h*b) future future := by
  have t := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Iio 0))).const_mul h
  rw [mul_zero] at t
  refine tendsto_nhdsWithin_iff.mpr ⟨t,?_⟩
  filter_upwards [self_mem_nhdsWithin] with b hb using mul_neg_of_pos_of_neg hh hb

lemma returned {a b : ℝ} (ha : a<0) (hb : b<0) (hh : 0<h) :
    back (W a b) h = Switch.windowAt (a/h,b) := by
  rw [window_eq ha hb,back,dite_eq_left hh,← show W (a/h) b = Switch.windowAt (a/h,b) from rfl,
    window_eq (div_neg_of_neg_of_pos ha hh) hb]
  rfl

lemma face {a b : ℝ} (ha : a<0) (hb : b<0) (hh : 0<h) :
    phys (W a b) hh = W a (h*b) := by
  rw [window_eq ha hb,window_eq ha (mul_neg_of_pos_of_neg hh hb)]
  rfl

end MWZ.Wedge
