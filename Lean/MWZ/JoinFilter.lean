module
public import MWZ.JoinLeading
/-! Finite differences in log scale. A coincident frequency is read
only once, with all of its contributions combined. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

variable (r : ℝ) (F : ℝ → ℂ) (A : Labels → ℂ)

def stretch (r s : ℝ) := Real.exp (Real.pi/(r-s))
lemma positive (s : ℝ) : 0<stretch r s := Real.exp_pos _

lemma separate {s : ℝ} (g : r ≠ s) : tone r (stretch r s) ≠ tone s (stretch r s) := by
  let t := stretch r s
  have a : 0<t := positive r s
  have b : tone (r-s) t = -1 := by
    rw [tone,cpow_def_of_ne_zero (ofReal_ne_zero.mpr a.ne'),← ofReal_log a.le,
      ix,← mul_assoc,← ofReal_mul,show Real.log t * (r-s) = Real.pi by
        rw [show Real.log t = _ from Real.log_exp _,div_mul_cancel₀ _ (sub_ne_zero.mpr g)],
      exp_pi_mul_I]
  intro e
  rw [tone,show ix (r-s) = ix r - ix s by simp [ix,sub_mul],
    cpow_sub _ _ (ofReal_ne_zero.mpr a.ne')] at b
  change (t:ℂ)^ix r = (t:ℂ)^ix s at e
  rw [e,div_self (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr a.ne')))] at b
  norm_num at b

def comb (p : Model) (r : ℝ) (F : ℝ → ℂ) : List Labels → ℝ → ℂ
  | [] => F
  | i :: S =>
    let s := freqAt p i
    if r = s then comb p r F S else
      let t := stretch r s
      fun h => (comb p r F S (t*h) - tone s t * comb p r F S h) / (tone r t - tone s t)

def weight (p : Model) (r : ℝ) (A : Labels → ℂ) : List Labels → Labels → ℂ
  | [] => A
  | i :: S =>
    let s := freqAt p i
    if r = s then weight p r A S else
      let t := stretch r s
      fun z => ((tone (freqAt p z) t - tone s t) * weight p r A S z) / (tone r t - tone s t)

lemma selected (S : List Labels) (z : Labels) :
    (freqAt p z = r → weight p r A S z = A z) ∧
    (freqAt p z ≠ r → z ∈ S → weight p r A S z = 0) := by
  induction S with
  | nil => simp [weight]
  | cons i S ih =>
    by_cases f : r = freqAt p i
    · simp only [weight,ite_eq_left f]
      refine ⟨ih.1,fun d m => ih.2 d ?_⟩
      exact (List.mem_cons.mp m).resolve_left (by rintro rfl;exact d f.symm)
    · simp only [weight,ite_eq_right f]
      refine ⟨fun d => ?_,fun d m => ?_⟩
      · rw [ih.1 d,d,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (separate r f))]
      · rcases List.mem_cons.mp m with rfl|y
        · rw [sub_self,zero_mul,zero_div]
        · rw [ih.2 d y,mul_zero,zero_div]

def tracks (F : ℝ → ℂ) (A : Labels → ℂ) : Prop :=
  Tendsto (fun h => F h - ∑ i, tone (freqAt p i) h * A i) pos0 (𝓝 0)

lemma isolate (S : List Labels) (hF : tracks p F A) :
    tracks p (comb p r F S) (weight p r A S) := by
  induction S with
  | nil => exact hF
  | cons i S ih =>
    by_cases d : r = freqAt p i
    · simp only [comb,weight,ite_eq_left d];exact ih
    simp only [comb,weight,ite_eq_right d]
    let s := freqAt p i
    let t := stretch r s
    have ht : 0<t := positive r s
    unfold tracks at ih
    have z := ((ih.comp (Spectrum.shrink ht)).sub (ih.const_mul (tone s t))).div_const
      (tone r t - tone s t)
    rw [mul_zero,sub_zero,zero_div] at z
    apply z.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have a : (∑ j, tone (freqAt p j) (t*h) * weight p r A S j) -
        tone s t * ∑ j, tone (freqAt p j) h * weight p r A S j =
        ∑ j, tone (freqAt p j) h * ((tone (freqAt p j) t - tone s t)*weight p r A S j) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Spectrum.step ht (mem_Ioi.mp hh)]
      ring
    rw [Function.comp_apply,mul_sub,sub_sub_sub_comm,a,sub_div,Finset.sum_div]
    simp only [mul_div_assoc,s,t]
end MWZ.Join
