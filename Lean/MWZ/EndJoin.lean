module
public import MWZ.EndDirect
/-! The endpoint sample is taken before either regulator is removed.
In particular the two local SK weights need not be equal. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Branch
open MWZ.Spectrum
variable {F D E : Test} {P R : ℝ → ℂ} {z u : ℂ}

lemma reg_sub (b : SK.Regular (E+F)) (a : SK.Regular F) : SK.Regular E := by
  have n : SK.Regular ((-1:ℂ) • F) := by
    intro e x he hx hs
    have h (s : ℝ) : sampleAt ((-1:ℂ) • F) x s = -1 * sampleAt F x s := by
      unfold sampleAt;split <;> simp
    simp only [h,mul_left_comm (weightAt e _) (-1:ℂ)]
    exact (a e x he hx hs).const_mul _
  simpa using reg_add b n

lemma initial {D : Test} {v : ℂ} (r : Reads D v) (t : ℝ) (ht : 0<t) :
    Tendsto (observation D t⁻¹) pos0 (𝓝 (close D t)) := by
  obtain ⟨_,_,f,_⟩ := r
  have g := f _ (inv_pos.mpr ht)
  rw [close,ite_eq_left ht,g.limUnder_eq]
  exact g

theorem join (r : Reads (E+D+F) z) (d : Reads D u) (dr : Tendsto R atTop (𝓝 u))
    (p : Transfer F P) :
    ∀ᶠ A in atTop, Tendsto (fun t => R t + P t + mean A (close E) t) atTop (𝓝 z) := by
  have q := transfer r p
  obtain ⟨s,J,G,g,c,_,_⟩ := p
  have v := close_limit d
  have m : SK.Regular (E+D) := reg_sub r.1 s
  have l (t : ℝ) (ht : 0<t) : close (E+D) t = close (E+D+F) t - G t := by
    rw [close,ite_eq_left ht,(close_sub r s g ht).limUnder_eq]
  have i (t : ℝ) (ht : 0<t) : close E t = close (E+D) t - close D t := by
    have y := isolate m d.1 (initial d) ht (close_sub r s g ht)
    rw [l t ht,close,ite_eq_left ht,y.limUnder_eq]
  filter_upwards [q,tail_int (close_meas r) (close_limit r),tail_int (close_meas d) v] with A j h k
  have w := (dr.sub (mean_limit v k.1 k.2)).add j
  rw [sub_self,zero_add] at w
  apply w.congr'
  filter_upwards [eventually_ge_atTop A] with t ht
  have a (x : ℝ) (hx : x ∈ uIcc A t) : 0<x := by
    rw [uIcc_of_le ht] at hx
    exact h.1.trans_le hx.1
  have b : IntervalIntegrable (close (E+D)) volume A t := by
    have u := (c.mono (show uIcc A t ⊆ Ioi 0 from fun _ hx => a _ hx)).intervalIntegrable (μ:=volume)
    exact ((h.2 A t le_rfl ht).sub u).congr (by
      intro x hx
      exact (l x (a x (Ioc_subset_Icc_self hx))).symm)
  have y : (∫ x in A..t, close E x) = ∫ x in A..t, (close (E+D) x - close D x) :=
    intervalIntegral.integral_congr fun x hx => i x (a x hx)
  simp only [mean,y,intervalIntegral.integral_sub b (k.2 A t le_rfl ht),sub_div]
  abel
end MWZ.Branch
