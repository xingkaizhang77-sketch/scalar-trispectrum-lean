module
public import MWZ.LateSum
/-! Exact finite SK sums for the three 12|34 topologies, including their
actual Wick multiplicities. No discarded branch or time ordering. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L x y s m D d : ℝ}

variable {n : ℕ}
def delta (m s : ℝ) (F : Signs n → Times n → ℂ) (i j : Fin n) (t : Times n) :=
  ∑ a : Signs n, F a t * err m s (t i) (t j) (a i) (a j)
lemma splitSigns (f : Signs (n+1) → ℂ) :
    ∑ a, f a = ∑ a : Bool, ∑ b : Signs n, f (Fin.cons a b) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl
lemma emptySigns (f : Signs 0 → ℂ) : ∑ a, f a = f ![] :=
  Fintype.sum_subsingleton f _
lemma split2 (f : Signs 2 → ℂ) :
    ∑ a, f a = ∑ a : Bool, ∑ b : Bool, f ![a,b] := by
  simp only [splitSigns,emptySigns]
  rfl

lemma split3 (f : Signs 3 → ℂ) :
    ∑ a, f a = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a,b,c] := by
  simp only [splitSigns,emptySigns]
  rfl

lemma split4 (f : Signs 4 → ℂ) :
    ∑ a, f a = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, f ![a,b,c,d] := by
  simp only [splitSigns,emptySigns]
  rfl

lemma kernelA (p : Model) (k : Mom) (q : Bool) (e f : Option Bool) (t : Times 2) :
    delta p.m s (weightA p k q e f) 0 1 t =
      4*joinSK p.m s (t 0) (t 1) (direct p q e (k 0) (k 1) (t 0))
        (direct p (!q) f (k 2) (k 3) (t 1)) := by
  unfold delta joinSK
  rw [split2]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [weightA,direct]
  ring
lemma kernelB (p : Model) (k : Mom) (q : Bool) (e : Option Bool) (f : Bool) (t : Times 3) :
    delta p.m s (weightB p k q e f) 0 1 t =
      2*joinSK p.m s (t 0) (t 1) (direct p q e (k 0) (k 1) (t 0))
        (half p.m (mag (k 3)) (t 1) (t 2) (mid p (k 2) (t 1)) (mix p (!q) f (k 3) (t 2))) := by
  unfold delta joinSK half
  rw [split3]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp [weightB,direct,mid,mix,prop,Dline,rline]
  ring
lemma kernelC (p : Model) (k : Mom) (q e f : Bool) (t : Times 4) :
    delta p.m s (weightC p k q e f) 0 1 t =
      joinSK p.m s (t 0) (t 1)
        (half p.m (mag (k 1)) (t 0) (t 2) (mid p (k 0) (t 0)) (mix p q e (k 1) (t 2)))
        (half p.m (mag (k 3)) (t 1) (t 3) (mid p (k 2) (t 1)) (mix p (!q) f (k 3) (t 3))) := by
  unfold delta joinSK half
  rw [split4]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp [weightC,mid,mix,prop,Dline,rline]
  left; ring

def HardBand (d D : ℝ) (k : Mom) := ∀ i : ℕ, i < 4 → Band d D (k i)

def Major (L m s C : ℝ) (F : Signs n → Times n → ℂ) (i j : Fin n) :=
  ∀ t : Times n, (∀ u, t u ∈ Ico (-L) 0) →
    ‖delta m s F i j t‖ ≤ C*s^2*∏ u, r L (t u)^13

structure Covers (p : Model) (L d D s U V W : ℝ) : Prop where
  a : ∀ k, HardBand d D k → ∀ q e f, Major L p.m s U (weightA p k q e f) 0 1
  b : ∀ k, HardBand d D k → ∀ q e f, Major L p.m s V (weightB p k q e f) 0 1
  c : ∀ k, HardBand d D k → ∀ q e f, Major L p.m s W (weightC p k q e f) 0 1

theorem covers (p : Model) (l : 0 < L) (hd : 0 < d) (hD : 0 < D) :
    ∃ U V W : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ W ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), Covers p L d D s U V W := by
  obtain ⟨C,hc⟩ := legs l hd hD
  obtain ⟨H,hh,h⟩ := hard (Action.mu_pos p.principal).ne' l
  obtain ⟨E,he,hs⟩ := soft (Action.mu_pos p.principal).ne' l
  let A₀ := costA p L D C
  let B₀ := 4*costV p L C*costM p L C*H
  have c := hc.pos
  have a₀ : 0 ≤ A₀ := by unfold A₀ costA;positivity
  have b₀ : 0 ≤ B₀ := by unfold B₀ costV costM;positivity
  refine ⟨16*A₀^2*E,8*A₀*B₀*E,4*B₀^2*E,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [hs] with s hS
  have leaf {k j : Vec} (u : Band d D k) (v : Band d D j) (q : Bool) (e : Option Bool)
      {t : ℝ} (ht : t ∈ Ico (-L) 0) :
      Endpoint (r L t) A₀ (direct p q e k j t) :=
    (direct_ok l hd hc u v ht p q e).endpt (rp l ht.2).le (ru l ht)
  have pair {k j : Vec} (u : Band d D k) (v : Band d D j) (q e : Bool)
      {x y : ℝ} (hx : x ∈ Ico (-L) 0) (hy : y ∈ Ico (-L) 0) :
      Endpoint (r L x) (B₀*r L y^13)
        (half p.m (mag j) x y (mid p k x) (mix p q e j y)) :=
    half_bound l h hh (hd.trans_le v.1) hx hy (by unfold costV; positivity)
      (mid_ok l hc u hx p) (mix_ok l hc v hy p q e)
  constructor
  · intro k j q e f t ht
    rw [kernelA,norm_mul,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
    apply (mul_le_mul_of_nonneg_left (join_bound l hS he (ht 0) (ht 1)
      (leaf (j 0 (by decide)) (j 1 (by decide)) q e (ht 0))
      (leaf (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1))) (by norm_num : (0:ℝ) ≤ 4)).trans
    exact le_of_eq (by simp [Fin.prod_univ_succ];ring)
  · intro k j q e f t ht
    rw [kernelB,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    apply (mul_le_mul_of_nonneg_left (join_bound l hS he (ht 0) (ht 1)
      (leaf (j 0 (by decide)) (j 1 (by decide)) q e (ht 0))
      (pair (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1) (ht 2))) (by norm_num : (0:ℝ) ≤ 2)).trans
    exact le_of_eq (by simp [Fin.prod_univ_succ];ring)
  · intro k j q e f t ht
    rw [kernelC]
    apply (join_bound l hS he (ht 0) (ht 1)
      (pair (j 0 (by decide)) (j 1 (by decide)) q e (ht 0) (ht 2))
      (pair (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1) (ht 3))).trans
    exact le_of_eq (by simp [Fin.prod_univ_succ];ring)
end MWZ.Window.Late
