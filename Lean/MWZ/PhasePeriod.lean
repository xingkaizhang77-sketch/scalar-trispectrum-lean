module
public import MWZ.PhaseAngle
/-! A full turn in the internal soft phase changes both heavy modes
by a minus sign. This is proved before splitting time ordering. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Angle
variable {m s x : ℝ}
def period (m s : ℝ) := shift m (shift m s)
lemma pos (m : ℝ) (hs : 0<s) : 0<period m s := shift_pos m (shift_pos m hs)
lemma minus (hm : 0<m) (hs : 0<s) (hx : x<0) :
    approxMode (period m s) m x = -approxMode s m x := by
  change psi _ _ true _ = -psi _ _ true _
  rw [power_decompose (pos m hs) hx,power_decompose hs hx]
  simp only [Fintype.sum_bool,period,step_amp hm (shift_pos m hs),step_amp hm hs,
    Bool.false_eq_true,ite_true,ite_false,← mul_assoc,neg_mul_neg,I_mul_I]
  ring

variable (w : Cutoffs) (p : Model) {k K : Mom}
lemma unchanged {n : ℕ} (F : Signs n → Times n → ℂ) (i j : Fin n) (hm : 0<m) (hs : 0<s) :
    Window.segment w F i j (approxMode (period m s) m) = Window.segment w F i j (approxMode s m) := by
  simp only [Window.segment,Window.sk]
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  filter_upwards [box_mem w] with t ht
  have e (i : Fin n) := minus hm hs (show t i < 0 from
    (Dyson.conformal w).negative _ (ht i (mem_univ _)))
  simp only [Dline,heavy_eq,e,map_neg,neg_mul_neg]

lemma again (K : Mom) (q : Bool) (d : Pick) (hs : 0<s) :
    substitute w p (period p.m s) K q d = substitute w p s K q d := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  cases d with
  | c x y b => cases b <;> simp only [substitute,unchanged w _ _ _ hm hs]
  | _ => simp only [substitute,unchanged w _ _ _ hm hs]

lemma rescale (a : Aligned k K s) (q : Bool) (d : Pick) (hd : allowed d = true) :
    substitute w p s k q d = change K d s * substitute w p s K q d := by
  have z {n : ℕ} (F : Signs n → Times n → ℂ) (x : ℂ) :
      sk (window w) (fun a t => x*F a t) = x * sk (window w) F := by
    simp only [Window.sk,integral_const_mul,Finset.mul_sum]
  cases d with
  | a x y =>
    simp only [substitute,Window.segment,factorA p a,mul_assoc (change K _ s)]
    exact z _ _
  | b x y =>
    simp only [substitute,Window.segment,factorB p a,mul_assoc (change K _ s)]
    exact z _ _
  | c x y b =>
    cases b
    · simp [substitute,Window.segment,factorC p a,change,first,second]
    · contradiction
  | _ => contradiction
end MWZ.Probe
