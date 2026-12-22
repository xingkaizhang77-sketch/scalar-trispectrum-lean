module
public import MWZ.OrdersAxis

/-! Two separately averaged initial times, one final time, one switch.
Both finite integrations precede any limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum MWZ.Window
variable {F G : Shared.Test} {x y : ℂ}

lemma mean_add (h : Stable F x) (k : Stable G y) (e T r : ℝ)
    (ht : T< -1) (hr : -1<r) (hn : r<0) :
    mean (fun w => F w + G w) e (T,r) = mean F e (T,r) + mean G e (T,r) := by
  have v (a t : ℝ) : sampleAt (fun w => F w + G w) a t = sampleAt F a t + sampleAt G a t := by
    unfold sampleAt; split <;> simp
  have t := neg_le_neg (ht.le.trans hr.le)
  have s : uIcc (-r) (-T) ⊆ Ici (-r) := by rw [uIcc_of_le t];exact Icc_subset_Ici_self
  have a := (show Continuous (InIn.weightAt e) by unfold InIn.weightAt;fun_prop).continuousOn
    (s:=uIcc (-r) (-T))
  simp only [mean,v,mul_add]
  rw [intervalIntegral.integral_add (f:=fun t => InIn.weightAt e t * sampleAt F (-r) t)
    (g:=fun t => InIn.weightAt e t * sampleAt G (-r) t)
    (a.mul ((h.reg _ (neg_pos.mpr hn)).mono s)).intervalIntegrable
    (a.mul ((k.reg _ (neg_pos.mpr hn)).mono s)).intervalIntegrable]
  ring


lemma mean_mul (c : ℂ) (e : ℝ) (w : ℝ×ℝ) :
    mean (fun t => c * F t) e w = c * mean F e w := by
  have v (a t : ℝ) : sampleAt (fun t => c * F t) a t = c*sampleAt F a t := by
    unfold sampleAt;split <;> simp
  simp only [mean,v,mul_left_comm (weightAt e _) c,intervalIntegral.integral_const_mul]
  ring

def row (F : Shared.Matrix) (e : ℝ) (w : ℝ×ℝ) (l : Cutoffs) := mean (F l) e w
def averageBoth (F : Shared.Matrix) : Field := fun e w => mean (row F e w) e w
lemma diagonal_both (F : Shared.Matrix) (e r : ℝ) :
    averageBoth F e (diagonal r) = Shared.simultaneous F e r := by
  rw [averageBoth, mean_eq, Shared.simultaneous]
  have d : row F e (diagonal r) = Shared.inner F e r := funext fun _ => mean_eq _ _ _
  rw [d]

structure Coupled (F : Shared.Matrix) (z : ℂ) : Prop where
  first : ∀ l, ∃ x, Stable (F l) x
  second : ∀ e T r, T< -1 → -1<r → r<0 → ∃ x, Stable (row F e (T,r)) x
  total : Proven (averageBoth F) z

theorem Coupled.add {U V : Shared.Matrix} (h : Coupled U x) (k : Coupled V y) :
    Coupled (fun l r => U l r + V l r) (x+y) := by
  have eq (e T r : ℝ) (ht : T< -1) (hr : -1<r) (hn : r<0) :
      row (fun l r => U l r + V l r) e (T,r) =
        fun l => row U e (T,r) l + row V e (T,r) l := by
    funext l
    obtain ⟨_,a⟩ := h.first l
    obtain ⟨_,b⟩ := k.first l
    exact mean_add a b e T r ht hr hn
  constructor
  · intro l
    obtain ⟨_,a⟩ := h.first l
    obtain ⟨_,b⟩ := k.first l
    exact ⟨_,a.add b⟩
  · intro e T r ht hr hn
    rw [eq _ _ _ ht hr hn]
    obtain ⟨_,a⟩ := h.second e T r ht hr hn
    obtain ⟨_,b⟩ := k.second e T r ht hr hn
    exact ⟨_,a.add b⟩
  apply (h.total.add k.total).congr
  intro e _ T r ht hr hn
  obtain ⟨_,a⟩ := h.second e T r ht hr hn
  obtain ⟨_,b⟩ := k.second e T r ht hr hn
  rw [averageBoth,averageBoth,averageBoth,eq _ _ _ ht hr hn]
  exact (mean_add a b e T r ht hr hn).symm

theorem coupled_mul (h : Stable F x) (k : Stable G y) :
    Coupled (fun l r => F l * G r) (x*y) := by
  have eq (e : ℝ) (w : ℝ×ℝ) :
      row (fun l r => F l * G r) e w = fun l => mean G e w * F l := by
    funext l
    exact (mean_mul (F:=G) (F l) e w).trans (mul_comm _ _)
  refine ⟨fun l => ⟨_,k.scale (F l)⟩,?_,?_⟩
  · intro e T r _ _ _
    rw [eq]
    exact ⟨_,h.scale _⟩
  apply (h.result.mul k.result).congr
  intro e _ T r _ _ _
  rw [averageBoth,eq,mean_mul,mul_comm]

end MWZ.Orders

