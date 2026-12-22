module
public import MWZ.LogPlaneGraph
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Canonical real contour equals the previous full finite-window sample, including every SK phase and both switches. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.LogPlane

open MWZ.Window MWZ.Window.Split
variable (w : Cutoffs) (p : Model) {k : Mom} {s : ℝ} (e δ : ℝ) (q : Bool)
def legal (k : Mom) := ∀ n : ℕ, n < 4 → 0 < mag (k n)

lemma reroute {i : Item} (hi : i ∈ collapsed) (hk : legal k) : legal (i.reroute k) := by
  have hr := (Window.Late.routes i hi).1
  rcases i with ⟨r,q,b⟩
  simp only [plain,pairB,pairC,List.nil_append,List.cons_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  intro n hn
  apply hk
  change r.getD n n < 4
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> interval_cases n <;> decide

lemma single_switch (e : ℝ) (t : Times 1) : Tilt.switch e t = switch e (t 0) := by
  rw [Tilt.product,Fintype.prod_unique]
  rfl
lemma double_switch (e : ℝ) (t : Times 2) : Tilt.switch e t = switch e (t 0)*switch e (t 1) := by
  rw [Tilt.product,Fin.prod_univ_two]
  rfl

lemma untie {n u v : ℕ} (σ : Fin u ⊕ Fin v ≃ Fin n) (f : Bool) (G : Weight n) (a : Signs n) (t : Times n) :
    Tilt.tilt e (Sample.side δ σ f G) a t =
      Tilt.switch (Sample.first e δ f) (t ∘ fst σ) * Tilt.switch (Sample.last e δ f) (t ∘ snd σ) * G a t := by
  rw [Tilt.tilt,Sample.side,← mul_assoc,Sample.separate]

set_option maxHeartbeats 2000000 in
lemma original (hs : 0 < s) (hk : legal k) (i : Pick) :
    graph (straight w) p k s e δ q i =
      Sample.graph p k (BD.Schlafli.mode s p.m) e δ q w i := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  have h0 := hk 0 (by decide)
  have h1 := hk 1 (by decide)
  have h2 := hk 2 (by decide)
  have h3 := hk 3 (by decide)
  cases i with
  | a x y =>
    simp only [graph,Sample.graph,Window.segment,Window.sk]
    apply Finset.sum_congr rfl
    intro a _
    apply integral_congr_ae
    filter_upwards [box_mem (n := 2) w] with t ht
    have h (i : Fin 2) : t i < 0 := (ht i (mem_univ _)).2.trans_lt w.hb
    simp only [twoBody,pair_real w p _ _ _ h0 h1 (h 0),pair_real w p _ _ _ h2 h3 (h 1),
      real_bond _ _ hs hm (h 0) (h 1),untie,single_switch,Function.comp_apply,rates,
      show fst (finSumFinEquiv (m := 1) (n := 1)) 0 = 0 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 1)) 0 = 1 by rfl,weightA,Dline]
    ring
  | b x y =>
    simp only [graph,Sample.graph,Window.segment,Window.sk]
    apply Finset.sum_congr rfl
    intro a _
    apply integral_congr_ae
    filter_upwards [box_mem (n := 3) w] with t ht
    have h (i : Fin 3) : t i < 0 := (ht i (mem_univ _)).2.trans_lt w.hb
    simp only [threeBody,twoBody,pair_real w p _ _ _ h0 h1 (h 0),center_real w p _ _ h2 (h 1),
      mix_real w p _ _ _ h3 (h 2),real_bond _ _ hs hm (h 0) (h 1),real_bond _ _ h3 hm (h 1) (h 2),
      untie,single_switch,double_switch,Function.comp_apply,rates,
      show fst (finSumFinEquiv (m := 1) (n := 2)) 0 = 0 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 2)) 0 = 1 by rfl,
      show snd (finSumFinEquiv (m := 1) (n := 2)) 1 = 2 by rfl,weightB,prop,Dline]
    ring
  | c x y z =>
    cases z
    · simp only [graph,Sample.graph,Window.segment,Window.sk]
      apply Finset.sum_congr rfl
      intro a _
      apply integral_congr_ae
      filter_upwards [box_mem (n := 4) w] with t ht
      have h (i : Fin 4) : t i < 0 := (ht i (mem_univ _)).2.trans_lt w.hb
      simp only [fourBody,twoBody,center_real w p _ _ h0 (h 0),center_real w p _ _ h2 (h 1),
        mix_real w p _ _ _ h1 (h 2),mix_real w p _ _ _ h3 (h 3),
        real_bond _ _ hs hm (h 0) (h 1),real_bond _ _ h1 hm (h 0) (h 2),real_bond _ _ h3 hm (h 1) (h 3),
        untie,double_switch,Function.comp_apply,rates,
        show fst crossPerm 0 = 0 by rfl,show fst crossPerm 1 = 2 by rfl,
        show snd crossPerm 0 = 1 by rfl,show snd crossPerm 1 = 3 by rfl,weightC,prop,Dline]
      ring
    · rfl
  | _ => rfl

lemma straight_sample (hs : 0 < s) (hk : legal k) :
    channel (straight w) p k s e δ collapsed =
      Sample.channel p k (BD.Schlafli.mode s p.m) e δ collapsed w := by
  unfold channel Sample.channel
  congr 1
  apply List.map_congr_left
  exact fun i hi => original w p e δ i.q hs (reroute hi hk) i.d
end MWZ.LogPlane
