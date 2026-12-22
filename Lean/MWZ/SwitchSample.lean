module
public import MWZ.SwitchSum
/-! Use identical switches on different physical momenta. The three
samples cancel the angular polynomial exactly before any limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e : ℝ)

open MWZ.Angle MWZ.Moving
variable {K : Mom}

lemma repeat_at (K : Mom) (q : Bool) (d : Pick) (hs : 0<s) :
    Tilt.graph p K (approxMode (period p.m s) p.m) e q w d =
    Tilt.graph p K (approxMode s p.m) e q w d := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  cases d with
  | c x y b => cases b <;> simp only [Tilt.graph,unchanged w _ _ _ hm hs]
  | _ => simp only [Tilt.graph,unchanged w _ _ _ hm hs]

lemma rescale_each (a : Aligned k K s) (q : Bool) (d : Pick) (hd : allowed d = true) :
    Tilt.graph p k (approxMode s p.m) e q w d =
      Angle.change K d s * Tilt.graph p K (approxMode s p.m) e q w d := by
  have z {n : ℕ} (F : Weight n) (i j : Fin n) (x : ℂ) :
      Window.segment w (tilt e (fun a t => x * F a t)) i j (approxMode s p.m) =
      x * Window.segment w (tilt e F) i j (approxMode s p.m) := by
    simp only [Window.segment,Window.sk,tilt,mul_left_comm (Tilt.switch e _) x,
      mul_assoc x,integral_const_mul,Finset.mul_sum]
  cases d with
  | a x y =>
    exact (congrArg (fun F => Window.segment w (tilt e F) 0 1 (approxMode s p.m))
      (funext fun j => funext (factorA p a q x y j))).trans (z _ _ _ _)
  | b x y =>
    exact (congrArg (fun F => Window.segment w (tilt e F) 0 1 (approxMode s p.m))
      (funext fun j => funext (factorB p a q x y j))).trans (z _ _ _ _)
  | c x y b =>
    cases b
    · simp only [Tilt.graph,funext (fun j => funext (factorC p a q x y j)),Angle.change,first,second,zero_mul,add_zero,one_mul]
    · contradiction
  | _ => contradiction

variable (X : ℝ → Mom) (K : Mom)
def sample (s : ℝ) (A : List Item) := samples p.m s fun t =>
  Tilt.channel p (X t) (approxMode t p.m) e A w

lemma interpolate (hs : 0<s) (h : ∀ t ∈ locs p.m s, Aligned (X t) K t) :
    sample w p e X s collapsed = Tilt.channel p K (approxMode s p.m) e collapsed w := by
  have d (L : List Item) (hl : L ⊆ collapsed) :
      sample w p e X s L = Tilt.channel p K (approxMode s p.m) e L w := by
    induction L with
    | nil => simp [sample,Tilt.channel,samples]
    | cons i L ih =>
      have hi := hl (List.mem_cons_self ..)
      have a := ih (fun _ ht => hl (List.mem_cons_of_mem _ ht))
      have b : samples p.m s (fun t =>
          Tilt.graph p (i.reroute (X t)) (approxMode t p.m) e i.q w i.d) =
          Tilt.graph p (i.reroute K) (approxMode s p.m) e i.q w i.d := by
        apply one_pick (m := p.m) (Action.mu_pos p.principal) (Angle.first (i.reroute K) i.d)
          (Angle.second (i.reroute K) i.d)
        intro t ht
        rw [rescale_each w p e (Angle.routes (h t ht) i hi) _ _ (Late.routes i hi).2]
        unfold Angle.change
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl|rfl|rfl
        · rfl
        · rw [repeat_at w p e _ _ _ hs]
        · rw [repeat_at w p e _ _ _ (pos p.m hs),repeat_at w p e _ _ _ hs]
      simp only [sample,samples,Tilt.channel,List.map_cons,List.sum_cons] at a b ⊢
      rw [← a,← b]
      ring
  exact d _ (fun _ h => h)
end MWZ.Switch
