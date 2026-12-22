module
public import MWZ.BoundaryFlatRaw
public import MWZ.BDOrderAGap
/-! At fixed observation time match the terminal difference, without setting it to zero before removing the past cutoff. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BoundaryFlat
open MWZ.LogPlane MWZ.Window MWZ.BDOrderA
open MWZ.Switching (trace)
set_option maxHeartbeats 900000
open MWZ.BDOrderBC MWZ.Spectrum
variable {w : Cutoffs} {p : Model} {j : Vec} {k m v θ : ℝ}

open MWZ.BDOrderA.Native (turn_limit turned flip_pos realGap)
variable (p : Model) (hj : 0<mag j) (q y a : Bool) (hv : v^2=p.m^2)
include hv in
lemma piece_limit :
    ∀ᶠ θ in pos0, ∀ t, t<0 → Tendsto (fun T => Tilt.sampled (piece p j q y a v θ) (T,t))
      atBot (𝓝 (turned p hj q y a v t)) := by
  filter_upwards [terminal p hj q y a v] with θ h
  intro t ht
  have z := (h t ht).add (((turn_limit p hj q y a hv).2 t ht).1)
  simpa only [sub_add_cancel,zero_add] using z

include hv in
lemma limit_gap :
    ∀ᶠ θ in pos0, ∀ t, t<0 → Tendsto (fun T => raw p j q a v θ (T,t) -
      Native.flat p j q a v θ (T,t)) atBot (𝓝 (realGap p hj q a v t)) := by
  filter_upwards [piece_limit p hj q true a hv,piece_limit p hj q false a hv,
      piece_limit p (flip_pos hj) q true a hv,piece_limit p (flip_pos hj) q false a hv]
    with θ c d e f
  intro t ht
  have z := (((c t ht).add (d t ht)).add ((e t ht).add (f t ht))).const_mul
    (-(Moving.phase a * Split.multiplier p)/(2*Δ v))
  apply z.congr'
  filter_upwards [eventually_lt_atBot t] with T hT
  let w : Cutoffs := ⟨T,t,hT.trans ht,ht⟩
  have h := raw_eq (w:=w) p hj q a hv θ hT
  simp only [w,correction] at h
  simp only [raw,Tilt.sampled,dite_eq_left (And.intro (hT.trans ht) ht),h,add_sub_cancel_left]

include hv hj in
theorem solve : BD (raw p j q a v) (Moving.out p j q a v) := by
  have x := (Native.flat_rel p hj q a v).proven (Orders.flat p hj q a v).result
  filter_upwards [x,limit_gap p hj q a hv] with θ h f
  obtain ⟨A,B,C⟩ := h
  have s := (Native.gap_zero p hj q a hv).add B
  rw [zero_add] at s
  refine ⟨_,s,?_⟩
  filter_upwards [C,self_mem_nhdsWithin] with t c ht
  simpa only [sub_add_cancel] using (f t ht).add c

include hj in
theorem solved : Native.solved raw p j := by
  intro q a u
  exact solve p hj q a (by cases u <;> simp [FiniteCollapsed.index])

end MWZ.BoundaryFlat
