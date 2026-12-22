module
public import MWZ.GeneralOrderFace
public import MWZ.ExchangeOrderSum

/-! Order the two *energy sums*. At a limiting tie the order may switch
arbitrarily often. Both inputs at either sorted position then have the
same limiting magnitude and paired scalar product. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving
open MWZ.Spectrum

variable {k l : ℝ} {X : ℝ → Mom} (hk : 0<k) (hl : 0<l) (g : General.Path k l X)
open Probe.Geometry

lemma arm_limit {u v : ℝ → Vec} {i j : Vec} (hp : 0<k) (hi : mag i=k)
    (hj : mag j=k) (eq : i+j=0)
    (a : Tendsto (fun s => mag (u s)) pos0 (𝓝 k))
    (b : Tendsto (fun s => mag (v s)) pos0 (𝓝 k))
    (c : Tendsto (fun s => mag (u s + v s)) pos0 (𝓝 0)) : Arm u v i j := by
  have h : scalar i j = -k^2 := by
    rw [eq_neg_of_add_eq_zero_left eq,←hj]
    simp [scalar,mag_square,Finset.sum_neg_distrib]
  exact ⟨hi.symm ▸ hp,hj.symm ▸ hp,by rw [hi]; exact a,by rw [hj]; exact b,
    by rw [h]; exact General.dot_limit a b c⟩

lemma choose {a b : ℝ → ℝ} (da : Tendsto a pos0 (𝓝 k)) (db : Tendsto b pos0 (𝓝 k))
    (f : ℝ → Bool) :
    Tendsto (fun s => if f s then a s else b s) pos0 (𝓝 k) := by
  intro U u
  change ∀ᶠ s in pos0, (if f s then a s else b s) ∈ U
  filter_upwards [da.eventually u,db.eventually u] with s i j
  split
  · exact i
  · exact j

lemma select {a b : ℝ → ℝ} (da : Tendsto a pos0 (𝓝 k)) (db : Tendsto b pos0 (𝓝 l))
    (f : ℝ → Bool) (c : Bool) (hf : k ≠ l → ∀ᶠ s in pos0, f s=c) :
    Tendsto (fun s => if f s then a s else b s) pos0 (𝓝 (if c then k else l)) := by
  by_cases e : k=l
  · subst k
    rw [ite_self]
    exact choose da db f
  cases c
  · exact db.congr' ((hf e).mono fun _ h => by simp [h])
  · exact da.congr' ((hf e).mono fun _ h => by simp [h])

include hk hl g in
lemma sorted :
    Near (fun s => sortedMom (X s)) (sortedMom (quad k l 0)) := by
  obtain ⟨_,H⟩ := realizable hk hl
  let M := quad k l 0
  let f (s : ℝ) := flipAt (X s)
  let c := flipAt M
  have h : mag (M 0)=k ∧ mag (M 1)=k ∧ mag (M 2)=l ∧ mag (M 3)=l :=
    lengths hk hl (left_mem_Icc.mpr (lt_min hk hl).le)
  obtain ⟨i,j,r,z⟩ := h
  obtain ⟨u,v,w,t⟩ := g.arms
  have d : k≠l → ∀ᶠ s in pos0, f s = c := by
    intro ne
    have e : c=decide (l<k) := by simp [c,flipAt,i,j,r,z]; constructor <;> intro h <;> linarith
    rw [e]
    rcases ne.lt_or_gt with h|h
    · filter_upwards [(u.add v).eventually_lt (w.add t) (add_lt_add h h)] with s m
      simp [f,flipAt,not_lt.mpr m.le,not_lt.mpr h.le]
    · filter_upwards [(w.add t).eventually_lt (u.add v) (add_lt_add h h)] with s m
      simp [f,flipAt,m,h]
  have l₀ := select w u f c (fun ne => d (Ne.symm ne))
  have l₁ := select t v f c (fun ne => d (Ne.symm ne))
  have r₀ := select u w f c d
  have r₁ := select v t f c d
  have l₂ := choose g.soft.2 g.soft.1 f
  have r₂ := choose g.soft.1 g.soft.2 f
  change Near (fun s => sortedMom (X s)) (sortedMom M)
  constructor
  · apply arm_limit (k := if c then l else k) (by split <;> assumption)
    · rw [sortedMom,← show c=flipAt M by rfl]
      split <;> assumption
    · rw [sortedMom,← show c=flipAt M by rfl]
      split <;> assumption
    · exact Central.first_zero H
    · exact l₀.congr fun s => by simp only [sortedMom,f]; split <;> rfl
    · exact l₁.congr fun s => by simp only [sortedMom,f]; split <;> rfl
    · exact l₂.congr fun s => by simp only [sortedMom,f]; split <;> rfl
  · apply arm_limit (k := if c then k else l) (by split <;> assumption)
    · rw [sortedMom,← show c=flipAt M by rfl]
      split <;> assumption
    · rw [sortedMom,← show c=flipAt M by rfl]
      split <;> assumption
    · exact (Trace.aligned H).2
    · exact r₀.congr fun s => by simp only [sortedMom,f]; split <;> rfl
    · exact r₁.congr fun s => by simp only [sortedMom,f]; split <;> rfl
    · exact r₂.congr fun s => by simp only [sortedMom,f]; split <;> rfl

end MWZ.GeneralOrder
