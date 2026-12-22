module
public import MWZ.PhasePeriod
/-! Three physical configurations with identical phases determine the
zero-angle coefficient without restricting the time windows. -/
open Complex Filter Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Angle

def gain (m : ℝ) := (Real.exp (Real.pi/(2*m)))^2
def den (m : ℝ) : ℂ := ((gain m:ℂ)^2-1)*((gain m:ℂ)^4-1)
lemma den_ne {m : ℝ} (hm : 0<m) : den m ≠ 0 := by
  have t : 1<Real.exp (Real.pi/(2*m)) := Real.one_lt_exp_iff.mpr (by positivity)
  have g : 1<gain m := one_lt_pow₀ t (by decide)
  have h (i : ℕ) (hi : i ≠ 0) : (gain m:ℂ)^i - 1 ≠ 0 := by
    rw [← ofReal_pow,← ofReal_one,← ofReal_sub]
    exact ofReal_ne_zero.mpr (sub_pos.mpr (one_lt_pow₀ g hi)).ne'
  exact mul_ne_zero (h 2 (by decide)) (h 4 (by decide))

def samples (m s : ℝ) (f : ℝ → ℂ) : ℂ :=
  (f (period m (period m s)) - ((gain m:ℂ)^2+(gain m:ℂ)^4)*f (period m s)
    + (gain m:ℂ)^6*f s)/den m

lemma one_pick {m s : ℝ} (hm : 0<m) (a b v : ℂ) {f : ℝ → ℂ}
    (h : ∀ t ∈ [s,period m s,period m (period m s)],
       f t = (1+a*(t:ℂ)^2+b*(t:ℂ)^4)*v) : samples m s f = v := by
  rw [samples,div_eq_iff (den_ne hm),h _ (by simp),h _ (by simp),h _ (by simp)]
  have e (x : ℝ) : period m x = x * gain m := by unfold period shift gain; ring
  simp only [e,ofReal_mul,den]
  ring

variable (w : Cutoffs) (p : Model) {s : ℝ} (X : ℝ → Mom) (K : Mom)
def locs (m s : ℝ) := [s,period m s,period m (period m s)]

lemma on_shell (hs : 0 < s) (h : ∀ t ∈ locs p.m s, Aligned (X t) K t) :
    samples p.m s (fun t => leadingOrders collapsed w p t (X t)) =
      leadingOrders collapsed w p s K := by
  have d (L : List Item) (hl : L ⊆ collapsed) :
      samples p.m s (fun t => leadingOrders L w p t (X t)) = leadingOrders L w p s K := by
    induction L with
    | nil => simp [leadingOrders,samples]
    | cons i L ih =>
      have hi := hl (List.mem_cons_self ..)
      have a := ih (fun _ ht => hl (List.mem_cons_of_mem _ ht))
      have b : samples p.m s (fun t => substitute w p t (i.reroute (X t)) i.q i.d) =
          substitute w p s (i.reroute K) i.q i.d := by
        apply one_pick (m := p.m) (Action.mu_pos p.principal) (first (i.reroute K) i.d) (second (i.reroute K) i.d)
        intro t ht
        rw [Probe.rescale w p (Angle.routes (h t ht) i hi) _ _ (Late.routes i hi).2]
        unfold change
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl|rfl|rfl
        · rfl
        · rw [again w p _ _ _ hs]
        · rw [again w p _ _ _ (pos p.m hs),again w p _ _ _ hs]
      simp only [samples,leadingOrders,List.map_cons,List.sum_cons] at a b ⊢
      rw [← a,← b]
      ring
  exact d _ (fun _ h => h)
end MWZ.Probe
