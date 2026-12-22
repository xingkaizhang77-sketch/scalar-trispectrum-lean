module
public import MWZ.JoinShape
/-! Undo the switches on a compact interval. The reference split
at zero damping comes from the branch sum, not a paper coefficient. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

lemma no_tilt (i j : Vec) :
    Switch.fold w p 0 i j q u = sumAt (index p.m u) (Common.actual p i j q w) := by
  have h := Common.balanced p j q w (index p.m u)
  have k : sumAt (index p.m u) (Common.actual p i j q w) = sumAt (index p.m u) (rawAt w p i j q) := by
    simp only [Common.actual,sumAt,Pi.add_apply] at *
    linear_combination h
  rw [k,← Order.right_eq,Switch.fold]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases z with x|⟨_|_,y⟩ <;> simp only [Tilt.sumEnd,Switch.signed,Tilt.off,Bool.not_not,Order.rightValue]

lemma clear (v : ℝ) {G : Weight n} (r : Fin n) (hg : acceptable w G) :
    Tendsto (fun e => Switch.signed w e v G r) pos0 (𝓝 (Switch.signed w 0 v G r)) := by
  simp only [Switch.signed,Tilt.off]
  exact Tilt.release w (B:=fun _ => Bulk.power (Δ v)) r hg (fun _ => Mean.power w _)

lemma fold_limit {k l : Vec} (hk : 0<mag k) (hl : 0<mag l) :
    Tendsto (fun e => Switch.fold w p e k l q u) pos0 (𝓝 (Switch.fold w p 0 k l q u)) := by
  unfold Switch.fold
  apply tendsto_finsetSum
  intro z _
  rcases z with x|⟨_|_,y⟩
  · exact clear w _ 0 (direct_reg _ _ _ _ _ _)
  · exact clear w _ 0 (mix_reg _ _ _ _ hl _ _)
  · exact clear w _ 0 (mix_reg _ _ _ _ hk _ _)

lemma switch_limit (K : Mom) (hk : 0<mag (K 2)) (hl : 0<mag (K 3)) (hh : 0<h) :
    Tendsto (fun e => adjusted w p K e h) pos0 (𝓝 (adjusted w p K 0 h)) := by
  have r : Tendsto (fun e => e/h) pos0 pos0 := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).div_const h
    · filter_upwards [self_mem_nhdsWithin] with e he using div_pos he hh
  simp only [adjusted,part,dite_eq_left hh,zero_div]
  apply tendsto_finsetSum
  intro b _
  apply tendsto_finsetSum
  intro a _
  exact ((fold_limit (phys w hh) p (!b) (!a) (Mean.pos hh hk) (Mean.pos hh hl)).comp r).const_mul _

lemma at_zero (K : Mom) (hh : 0<h) (hf : flipAt (Span.change K h) = false) :
    adjusted w p K 0 h = Common.factor p (Span.change K h) (phys w hh) (phys w hh) := by
  simp only [adjusted,part,dite_eq_left hh,zero_div,no_tilt,Common.factor,hf,products]
  rfl
end MWZ.Join
