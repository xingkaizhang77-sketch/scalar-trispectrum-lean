module
public import MWZ.SampleSum
/-! Interpolate at physical soft momenta without changing either switch. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

open MWZ.Angle MWZ.Moving
variable {K : Mom}

lemma repeat_at (K : Mom) (q : Bool) (d : Pick) (hs : 0<s) :
    graph p K (approxMode (period p.m s) p.m) e δ q w d =
    graph p K (approxMode s p.m) e δ q w d := by
  have hm : 0 < p.m := Action.mu_pos p.principal
  cases d with
  | c x y b => cases b <;> simp only [graph,unchanged w _ _ _ hm hs]
  | _ => simp only [graph,unchanged w _ _ _ hm hs]

lemma rescale_each (a : Aligned k K s) (q : Bool) (d : Pick) (hd : allowed d = true) :
    graph p k (approxMode s p.m) e δ q w d =
      Angle.change K d s * graph p K (approxMode s p.m) e δ q w d := by
  have z {n : ℕ} (F : Weight n) (i j : Fin n) (x : ℂ) :
      Window.segment w (tilt e (fun a t => x * F a t)) i j (approxMode s p.m) =
      x * Window.segment w (tilt e F) i j (approxMode s p.m) := by
    simp only [Window.segment,Window.sk,tilt,mul_left_comm (Tilt.switch e _) x,
      mul_assoc x,integral_const_mul,Finset.mul_sum]
  have h : flipAt k = flipAt K := by rw [flipAt,flipAt,a.1.a,a.1.b,a.2.a,a.2.b]
  have mul {n m l : ℕ} (σ : Fin m ⊕ Fin l ≃ Fin n) (F : Weight n) (x : ℂ) :
      side δ σ (flipAt K) (fun a t => x * F a t) =
        fun a t => x * side δ σ (flipAt K) F a t := by
    funext b t;unfold side;ring
  cases d with
  | a x y =>
    rw [graph,graph,h,show weightA p k q x y = _ from
      funext (fun j => funext (factorA p a q x y j)),mul,z]
  | b x y =>
    rw [graph,graph,h,show weightB p k q x y = _ from
      funext (fun j => funext (factorB p a q x y j)),mul,z]
  | c x y b =>
    cases b
    · simp only [graph,h,funext (fun j => funext (factorC p a q x y j)),Angle.change,Angle.first,Angle.second,zero_mul,add_zero,one_mul]
    · contradiction
  | _ => contradiction

variable (X : ℝ → Mom) (K : Mom)
def sample (s : ℝ) (A : List Item) := samples p.m s fun t =>
  channel p (X t) (approxMode t p.m) e δ A w

lemma interpolate (hs : 0<s) (h : ∀ t ∈ locs p.m s, Aligned (X t) K t) :
    sample w p e δ X s collapsed = channel p K (approxMode s p.m) e δ collapsed w := by
  have d (L : List Item) (hl : L ⊆ collapsed) :
      sample w p e δ X s L = channel p K (approxMode s p.m) e δ L w := by
    induction L with
    | nil => simp [sample,channel,samples]
    | cons i L ih =>
      have hi := hl (List.mem_cons_self ..)
      have a := ih (fun _ ht => hl (List.mem_cons_of_mem _ ht))
      have b : samples p.m s (fun t =>
          graph p (i.reroute (X t)) (approxMode t p.m) e δ i.q w i.d) =
          graph p (i.reroute K) (approxMode s p.m) e δ i.q w i.d := by
        apply one_pick (m := p.m) (Action.mu_pos p.principal) (Angle.first (i.reroute K) i.d)
          (Angle.second (i.reroute K) i.d)
        intro t ht
        rw [rescale_each w p e δ (Angle.routes (h t ht) i hi) _ _ (Late.routes i hi).2]
        unfold Angle.change
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl|rfl|rfl
        · rfl
        · rw [repeat_at w p e δ _ _ _ hs]
        · rw [repeat_at w p e δ _ _ _ (pos p.m hs),repeat_at w p e δ _ _ _ hs]
      simp only [sample,samples,channel,List.map_cons,List.sum_cons] at a b ⊢
      rw [← a,← b]
      ring
  exact d _ (fun _ h => h)
end MWZ.Sample
