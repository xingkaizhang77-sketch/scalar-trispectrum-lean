module
public import MWZ.WordCheck
public import MWZ.Integrals
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Ordered insertions of labelled vertex monomials, on a common time
window. Everything on the LHS uses Physlib's Expansion.order. -/
open QFT.Wick QFT.InIn MeasureTheory
@[expose] public noncomputable section
namespace MWZ.Window
variable {n : ℕ}

structure Weights (n : ℕ) where
  V : Fin n → ℝ → ℂ
  K : ℕ → Bool → ℝ → ℂ
  h : ℕ → ℝ → ℂ

abbrev Times (n : ℕ) := Fin n → ℝ
abbrev Signs (n : ℕ) := Fin n → Bool

def Weights.basis (d : Weights n) (L : Layout n) (i : Fin n) : Vertex ℕ :=
  ⟨L.words i,fun _ => d.V i⟩

def Weights.kernel (d : Weights n) : Kernel ℕ n where
  time := id
  boundary i _ _ t := ⟨d.K i false t,d.K i true t⟩
  bulk G _ i j _ _ x y := heavy (d.h (channel G i j) x) (d.h (channel G i j) y)

def base (μ : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

def dyson (μ : Measure ℝ) (L : Layout n) (d : Weights n) :=
  (Expansion.bosonic wickRule).order 0 (d.basis L) L.ext (fun _ => d.kernel) (base μ n) id

def sk (μ : Measure ℝ) (F : Signs n → Times n → ℂ) :=
  ∑ b : Signs n, ∫ t, F b t ∂base μ n

def Dline (h : ℝ → ℂ) (b : Signs n) (t : Times n) (i j : Fin n) :=
  line (t i) (t j) (b i) (b j) (heavy (h (t i)) (h (t j)))

def bond (d : Weights n) (b : Signs n) (t : Times n) : Bond n → ℂ
  | .leg i v => d.K i (b v) (t v)
  | .link r i j => Dline (d.h r) b t i j

def vertexProduct (d : Weights n) (b : Signs n) (t : Times n) :=
  ∏ i, phase (b i) * d.V i (t i)

def reading (L : Layout n) (d : Weights n) (b : Signs n) (t : Times n) :=
  vertexProduct d b t * (L.target.map fun G => (G.map (bond d b t)).prod).sum

private lemma flip (h : ℝ → ℂ) (x y : ℝ) (a b : Bool) :
    line y x b a (heavy (h y) (h x)) = line x y a b (heavy (h x) (h y)) := by
  rw [heavy_eq, heavy_eq]
  rcases lt_trichotomy x y with e|e|e
  · cases a <;> cases b <;> simp [propagator, e, not_lt_of_ge e.le, mul_comm]
  · subst y; cases a <;> cases b <;> simp [propagator, mul_comm]
  · cases a <;> cases b <;> simp [propagator, e, not_lt_of_ge e.le, mul_comm]

private lemma singleEdge (d : Weights n) (b : Signs n) (t : Times n)
    (u : Fin n → Fin n) (G : Graph ℕ n) (s : ℕ) (e : Edge ℕ n) :
    d.kernel.edge (fun _ => false) G (fun i => ⟨b (u i)⟩) (t ∘ u) s e =
    bond d b t (relabel u G e) := by
  rcases e with ⟨i|i,j,f,g⟩
  · simp [Kernel.edge,Weights.kernel,contourPropagator_boson,Pair.reverse,
      Branch.forward,TimeOrder.first,relabel,bond]
    cases b (u j) <;> rfl
  · simp only [Kernel.edge,Weights.kernel,Bool.false_and,contourPropagator_boson,
      TimeOrder.ofTimes,relabel, Function.comp_apply, id_eq]
    split
    · rfl
    · exact flip (d.h (channel G i j)) (t (u j)) (t (u i)) _ _

def value (d : Weights n) (b : Signs n) (t : Times n) (g : Multiset (Bond n)) :=
  (g.map (bond d b t)).prod

private lemma perGraph (d : Weights n) (b : Signs n) (t : Times n)
    (u : Fin n → Fin n) (G : Graph ℕ n) :
    d.kernel.product (fun _ => false) G (fun i => ⟨b (u i)⟩) (t ∘ u) =
      value d b t (record u G) := by
  simp only [Kernel.product,value,record,Multiset.map_coe,Multiset.prod_coe,List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_mapIdx,List.getElem_map, Function.comp_apply]
  apply singleEdge

def entry (L : Layout n) (d : Weights n) (u : Fin n → Fin n) (b : Fin n → Branch)
    (t : Times n) :=
  (Expansion.bosonic wickRule).integrand 0 L.ext (d.basis L ∘ u) d.kernel b t

lemma entry_ok {L : Layout n} (hl : L.Valid) (d : Weights n) (p : Equiv.Perm (Fin n))
    (b : Signs n) (t : Times n) :
    entry L d p (fun i => ⟨b (p i)⟩) (t ∘ p) = reading L d b t := by
  rw [entry,Expansion.unsigned_integrand]
  change (∏ i, phase (b (p i)) * d.V (p i) (t (p i))) *
    ((contractions L p).map (fun G => d.kernel.product (fun _ => false) G
      (fun i => ⟨b (p i)⟩) (t ∘ p))).sum = _
  rw [Equiv.prod_comp p (fun i => phase (b i) * d.V i (t i)), reading,vertexProduct]
  congr 1
  have h := hl p
  rw [ite_eq_left (fun _ _ e => p.injective e)] at h
  have z := congrArg (fun g : Multiset (Multiset (Bond n)) => (g.map (value d b t)).sum) h
  simp only [Layout.expected,Multiset.map_coe, Multiset.sum_coe, List.map_map,Function.comp_def] at z
  simp_rw [perGraph d b t p]
  change _ = (L.target.map (fun g : List (Bond n) => value d b t (g : Multiset (Bond n)))).sum at z
  refine z.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  rw [value,Multiset.map_coe,Multiset.prod_coe]

lemma entry_empty {L : Layout n} (hl : L.Valid) (d : Weights n)
    {u : Fin n → Fin n} (hu : ¬ Function.Injective u) (b : Fin n → Branch) (t : Times n) :
    entry L d u b t = 0 := by
  have h := hl u
  rw [ite_eq_right (fun e => hu fun {i j} a => e i j a)] at h
  have hc : contractions L u = [] := by simpa using h
  rw [entry,Expansion.unsigned_integrand]
  change _ * ((contractions L u).map (fun G => d.kernel.product (fun _ => false) G b t)).sum = _
  simp [hc]

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

lemma reorder (p : Equiv.Perm (Fin n)) (F : Times n → ℂ) :
    (∫ t, F (t ∘ p) ∂base μ n) = ∫ t, F t ∂base μ n := by
  have h := (measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ)
    (fun _ => μ) p.symm).integral_comp' F
  have g (t : Times n) : MeasurableEquiv.piCongrLeft (fun _ => ℝ) p.symm t = t ∘ p := by
    funext i
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa using Equiv.piCongrLeft_apply_apply (fun _ => ℝ) p.symm t (p i)
  simp_rw [g] at h
  exact h

/-- For every permutation of the vertex slots, change both the contour
indices and the times. Repeated or missing routed vertices give no graph. -/
theorem order_to_sk {L : Layout n} (hl : L.Valid) (d : Weights n) :
    dyson μ L d = sk μ (reading L d) := by
  let S := fun u : Fin n → Fin n =>
    ∑ b : Fin n → Branch, ∫ t, entry L d u b t ∂base μ n
  have each (p : Equiv.Perm (Fin n)) : sk μ (reading L d) = S p := by
    apply Fintype.sum_equiv (p.symm.arrowCongr Branch.equivBool.symm)
    intro b
    rw [← reorder μ p (entry L d p ((p.symm.arrowCongr Branch.equivBool.symm) b))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (entry_ok hl d p b t).symm)
  have no (u : Fin n → Fin n) (h : u ∉ Set.range (fun p : Equiv.Perm (Fin n) => ⇑p)) :
      S u = 0 := by
    have hu : ¬ Function.Injective u := fun a =>
      h ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp a),rfl⟩
    simp [S, entry_empty hl d hu]
  have h := Fintype.sum_of_injective (fun p : Equiv.Perm (Fin n) => ⇑p)
    (fun _ _ h => Equiv.ext (congrFun h)) (fun _ => sk μ (reading L d)) S no each
  change (↑(n.factorial) : ℂ)⁻¹ * (∑ u, S u) = _
  rw [← h,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero n)),one_mul]

end MWZ.Window
