module
public import MWZ.InnerValue
/-! The six regular later assignments and the SK sum at the remaining direct assignment admit a fixed-ratio limit. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded
open MWZ.Order MWZ.Span MWZ.Spectrum MWZ.Wedge MWZ.Even
variable (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}
variable {i j : Vec} (hi : 0 < mag i) (hj : 0 < mag j) {a t : ℝ}
variable {G : Weight n}
def finishes (F : ℝ × ℝ → ℂ) := ∀ᶠ h : ℝ in pos0, has (fun b => F (h,b))

lemma common (ha : a<0) (eq : mag i = mag j)
    (r : Fin n) (g : ∀ w, acceptable w G)
    (hg : Integrable (Tilt.signed e 0 G r) (Window.base Tilt.allTime n)) :
    finishes (test p q u hi hj ha e G r) := by
  let F := fun x (y : Times n) => (∑ s, Tilt.tilt e G s y) * val p q hi hj ha x u (y r)
  let J := fun x => (box (R a x) n).indicator (F x)
  let ν := Window.base Tilt.allTime n
  have M (x : ℝ × ℝ) (hx : 0<x.1 ∧ x.2<0) := Even.finite p q u hi hj ha eq hx r
    (Common.regular (R a x) e (g _))
  obtain ⟨C,c,A⟩ := Even.bound p q u hi hj ha
  unfold finishes
  filter_upwards [A.curry,self_mem_nhdsWithin] with h D hh
  have v : 0<h := hh
  let L := fun y => limUnder future (fun d => J (h,d) y)
  have T : Tendsto (fun d : ℝ => ∫ y, J (h,d) y ∂ν) future (𝓝 (∫ y, L y ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hg.norm.const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with d hd
      have m : IntegrableOn (F (h,d)) (box (R a (h,d)) n) ν := by
        rw [IntegrableOn,show ν = _ from rfl,Tilt.cut_eq]
        simp only [F,Finset.sum_mul]
        exact integrable_finsetSum _ (fun s _ => M (h,d) ⟨v,hd⟩ s)
      exact (m.integrable_indicator (box_ms _)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,D] with d hd ax
      filter_upwards with y
      by_cases z : y ∈ box (R a (h,d)) n
      · have k := (Even.crop_eq (n:=n) ha (x:=(h,d)) ⟨v,hd⟩ ▸ z : y ∈ Tilt.cutAt (a/h,d))
        rw [show J (h,d) y = F (h,d) y from indicator_of_mem z _]
        unfold F
        rw [norm_mul]
        apply (mul_le_mul_of_nonneg_left (ax (y r) (k r (mem_univ _))) (norm_nonneg _)).trans
        simp [Tilt.signed,Tilt.signedEnd,Tilt.tilt,← Finset.sum_mul,Δ,ix,
          Trace.envelope,mul_comm,mul_left_comm,mul_assoc]
      · simp only [J,indicator_of_notMem z,norm_zero]
        positivity
    · filter_upwards [Tilt.support n] with y hy
      have k : ∀ᶠ b in future, ∀ j, y j ≤ b := by
        rw [eventually_all]
        exact fun j => (show ∀ᶠ b in future, b ∈ Ioo (y j) 0 from Ioo_mem_nhdsLT (hy j)).mono (fun _ d => d.1.le)
      have f : has (fun d => F (h,d) y) :=
        (Inner.value p hi hj q u ha v (hy r)).scale (∑ s, Tilt.tilt e G s y)
      have e : has (fun d => (Wedge.slice (a/h) n).indicator (F (h,d)) y) := by
        by_cases z : y ∈ Wedge.slice (a/h) n
        · simpa only [indicator_of_mem z] using f
        · simp only [indicator_of_notMem z]
          exact constant _
      apply has.out
      apply e.same
      filter_upwards [k,self_mem_nhdsWithin] with d hd d'
      have z : y ∈ box (R a (h,d)) n ↔ y ∈ Wedge.slice (a/h) n := by
        rw [Even.crop_eq ha (x:=(h,d)) ⟨v,d'⟩]
        simp only [Tilt.cutAt,Wedge.slice,Set.mem_pi,mem_Icc,mem_Ici,hd,and_true]
      by_cases m : y ∈ Wedge.slice (a/h) n
      · exact (indicator_of_mem m _).trans (indicator_of_mem (z.mpr m) _).symm
      · exact (indicator_of_notMem m _).trans (indicator_of_notMem (mt z.mp m) _).symm
  refine ⟨_,T.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  simp only [J,ν,integral_indicator (box_ms _),Tilt.cut_eq,F,Finset.sum_mul]
  exact integral_finsetSum _ (fun s _ => M (h,d) ⟨v,hd⟩ s)
end MWZ.Inner
