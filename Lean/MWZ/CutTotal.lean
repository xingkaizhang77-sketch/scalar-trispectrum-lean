module
public import MWZ.CutUnits
public import MWZ.BDTotal
public import MWZ.CutSignal
public import MWZ.CutOrder
/-! Reduction of the entire selected tree sum, including the surface terms.
The second theorem about the projected integral is a separate comparison. -/
open Filter Clock Clock.Bulk Clock.Bulk.SK MWZ.Window
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Link
open MWZ.Window.Late
variable (p : Model) (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    {s d D : ℝ} (hd : 0 < d) (hD : 0 < D)

def expandedTree (X : MWZ.Late.Legs) (s : ℝ) (w : Cutoffs) :=
  let k := mom X.p X.q X.r X.s
  let T := if w.a ≤ w.b then
    Split.sew (Split.physicalHalf w p s) k (Split.flipAt k) +
      if mag (k 0)+mag (k 1) = mag (k 2)+mag (k 3) then Split.tie w p s k else 0
    else Split.halves w p s k
  pureDyson w p p.BG k + (T + Split.timeOrder w p k + orders otherCollapsed w p p.BG k)

def fullDefect (X : MWZ.Late.Legs) (s : ℝ) :=
  observation (fun w => dyson4 w p p.BG X - expandedTree p X s w)

def equalPairs (X : MWZ.Late.Legs) := mag X.p = mag X.q ∧ mag X.r = mag X.s

include hd in
theorem cut_exact {X : MWZ.Late.Legs} (hs : 0 < s)
    (b : HardBand d D (mom X.p X.q X.r X.s)) (h : equalPairs X) :
    fullDefect p X s = defect p X s := by
  let k := mom X.p X.q X.r X.s
  have hh : mag (k 0) = mag (k 1) := h.1
  have hg' : mag (k 2) = mag (k 3) := h.2
  have e : expandedTree p X s = decomposed p X s := by
    funext w
    by_cases u : w.a ≤ w.b
    · have t := Split.physical_all w p u hs (hd.trans_le (b 1 (by decide)).1)
        (hd.trans_le (b 3 (by decide)).1) hh hg'
      simp only [expandedTree,decomposed,ite_eq_left u,t]
    · simp only [expandedTree,decomposed,ite_eq_right u]
  rw [fullDefect,e,defect]

include pot hg hd hD
theorem tree_bound {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ X : MWZ.Late.Legs,
      HardBand d D (mom X.p X.q X.r X.s) → mag (X.p+X.q) = s → equalPairs X →
      ∃ z, Tendsto (fullDefect p X s e) (𝓝[>] (0:ℝ)) (𝓝 z) ∧ ‖z‖ ≤ C*s^2 := by
  obtain ⟨C,c,h⟩ := bound_halves p g pot hg hd hD he
  refine ⟨C,c,fun s hs X b m k => ?_⟩
  rw [cut_exact p hd hs b k]
  exact h s hs X b m

variable (X : ℝ → MWZ.Late.Legs)
    (band : ∀ᶠ s in 𝓝[>] (0:ℝ), HardBand d D (mom (X s).p (X s).q (X s).r (X s).s) ∧
      mag ((X s).p + (X s).q) = s ∧ equalPairs (X s))
include band
theorem tree_limit :
    Tendsto (fun e => limUnder (𝓝[>] (0:ℝ)) (fun s =>
      limUnder (𝓝[>] (0:ℝ)) (fullDefect p (X s) s e))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply (remove_past p g pot hg hd hD X (band.mono fun _ u => ⟨u.1,u.2.1⟩)).congr
  intro e
  unfold Filter.limUnder
  apply congrArg
  apply Filter.map_congr
  filter_upwards [band,self_mem_nhdsWithin] with s u hs
  rw [cut_exact p hd hs u.1 u.2.2]
end MWZ.Link

namespace MWZ.Ray
open Clock.InIn
theorem leading (i : ℕ)
    (α Λ c l m : ℝ) (ha : α ≠ 0) (hΛ : 0 < Λ) (hm : 0 < m) (hl : m < l)
    (family : ℝ → Model)
    (h : ∀ n, 0 < n → (family n).α = α ∧ (family n).Λ = Λ ∧ (family n).c = c ∧
      (family n).l = n*l ∧ (family n).m = n*m)
    {k₁ k₂ k₃ k₄ ks : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (hs : 0 < ks) :
    ∃ A : ℝ → ℝ, (∀ n : ℝ, 0 < n → Ordered.EvaluatesOrdered
      (projectedSignal (family n) k₁ k₂ k₃ k₄ ks i) (A n : ℂ)) ∧
      Tendsto (fun n : ℝ => n*(A n -
      TeX.collapsedWave α Λ c (n*l) (n*m) (k₁+k₂) (k₃+k₄) (k₁*k₂*k₃*k₄))) atTop (𝓝 0) := by
  refine ⟨fun n => AppendixA.signal α Λ c (n*l) (n*m) k₁ k₂ k₃ k₄ ks,?_,
    AppendixA.leading α Λ c l m k₁ k₂ k₃ k₄ ks hΛ hm hl h₁ h₂ h₃ h₄ hs⟩
  intro n hn
  obtain ⟨e,f,j,k,z⟩ := h n hn
  have a := four_signals (family n) i (by rw [e]; exact ha) h₁ h₂ h₃ h₄ hs
  rw [← Paper.FiniteMatch.collapsed_eq,e,f,j,k,z] at a
  exact a
end MWZ.Ray
