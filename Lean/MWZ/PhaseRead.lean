module
public import MWZ.PhasePhysical
/-! The extension of the separately factored endpoints is specified
explicitly. No identity between the mean of a product and the product
of two means is used. -/
open Complex Filter Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Probe
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed

def Twice (F : Cutoffs → Cutoffs → ℂ) (z : ℂ) :=
  ∃ G, (∀ l, Reads (F l) (G l)) ∧ Reads G z
lemma Twice.add {F G : Cutoffs → Cutoffs → ℂ} {x y : ℂ} (f : Twice F x) (g : Twice G y) :
    Twice (fun l r => F l r + G l r) (x+y) := by
  obtain ⟨a,h,u⟩ := f
  obtain ⟨b,k,v⟩ := g
  exact ⟨a+b,fun l => (h l).add (k l),u.add v⟩
lemma Twice.unique {F : Cutoffs → Cutoffs → ℂ} {x y : ℂ} (f : Twice F x) (g : Twice F y) :
    x = y := by
  obtain ⟨a,h,u⟩ := f
  obtain ⟨b,k,v⟩ := g
  rw [show a = b from funext fun l => (h l).unique (k l)] at u
  exact u.unique v
lemma product_read {A B : Cutoffs → ℂ} {x y : ℂ} (f : Reads A x) (g : Reads B y) (c : ℂ) :
    Twice (fun l r => c*(A l * B r)) (c*(x*y)) := by
  refine ⟨(c*y) • A,fun l => ?_,?_⟩
  · have h := g.scale (c*A l)
    convert h using 1
    · funext r
      simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    · simp only [Pi.smul_apply,smul_eq_mul]
      ring
  · rw [show c*(x*y) = c*y*x by ring]
    exact f.scale _

variable (p : Model) {X : ℝ → Mom} {Y : ℝ → MWZ.Late.Legs} {a d D s : ℝ}
    (H : Family Y X a d D)
def printed (s : ℝ) (K : Mom) :=
  (a24 p.α p.Λ p.c p.l p.m (mag (K 1)) (mag (K 3)) s : ℂ)
include H in
theorem read_pair (hs : 0<s) (ha : p.α ≠ 0) :
    Twice (diagonal p s (X 0)) (printed p s (X 0)) := by
  have j := H.lower.trans_le (H.refband 1 (by decide)).1
  have l := H.lower.trans_le (H.refband 3 (by decide)).1
  have z : mag (X 0 0 + X 0 1) = 0 := by rw [H.zero.1];simp [mag,scalar]
  have t : mag (X 0 2 + X 0 3) = 0 := by rw [H.zero.2];simp [mag,scalar]
  have pair (u q : Bool) : Twice (paired p s (X 0) u q)
      (joinedAt s p.m u (out p (X 0 1) q) (out p (X 0 3) (!q))) := by
    have e := product_read (direct_read p j H.pairs.1 z q u)
      (direct_read p l H.pairs.2 t (!q) u) (amp s p.m true u * amp s p.m false u)
    simp only [sumAt,score,ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] at e
    exact e
  rw [printed,← both p (X 0 1) (X 0 3) j l ha hs]
  unfold diagonal; simp only [signalPair,Fintype.sum_bool]
  exact ((pair true true).add (pair true false)).add ((pair false true).add (pair false false))
end MWZ.Probe
