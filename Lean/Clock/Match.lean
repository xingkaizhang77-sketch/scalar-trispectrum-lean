module
public import Clock.Manuscript
public import Clock.Bridge
public import Clock.Triangle
/-! Relate the expressions read from the manuscript to the kernels:
background, four hard weights, and the full single-soft sum. -/
open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Paper
open InIn

def printed (α c l m y : ℝ) :=
  let mass := Real.sqrt (m^2+9/4)
  TeX.vertices c l (l+y : ℝ) (Δ y) α (conj (TeX.background α mass l))

lemma background_match (α l m : ℝ) :
    TeX.background α (Real.sqrt (m^2+9/4)) l = χ α l m := by
  unfold TeX.background χ
  rw [← ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  unfold ix
  ring

lemma printed_match (α c l m y : ℝ) (ha : α ≠ 0) (hy : y^2=m^2) :
    let d : ℂ := ↑(1-c : ℝ)
    let h := conj (χ α l m)/α
    printed α c l m y =
      (1,C d (ix l) (Δ y) h,Clock.M d (ix l) (Δ y),N d (ix l) (Δ y) h) := by
  obtain ⟨_,_,_,hd⟩ := dictionary α l m y ha hy
  simp only [printed,background_match,TeX.vertices,C,Clock.M,N,hd,phase_sq,
    ofReal_sub,ofReal_one,Prod.mk.injEq]
  refine ⟨trivial,?_,?_,?_⟩
  · ring
  · unfold ix;ring
  · rw [show 3-Δ y-ix l = 3/2-I*↑(l+y : ℝ) by unfold Δ ix;push_cast;ring]
    simp only [div_eq_mul_inv]
    ring

def rules (α c l m y : ℝ) :=
  Bulk.hard (↑(1-c:ℝ)) l (ix l) (Δ y) (conj (χ α l m)/α) 1

lemma vertices_match (α c l m y : ℝ) :
    let d : ℂ := ↑(1-c:ℝ)
    let h := conj (χ α l m)/α
    rules α c l m y =
      (1,C d (ix l) (Δ y) h,Clock.M d (ix l) (Δ y),N d (ix l) (Δ y) h) := by
  simp only [rules,Bulk.hard_eq _ _ _ _ _ _ (show ix l = l*I by rfl),Bulk.scale,mul_one]

/-- Keep the direct derivative interaction in the integrand, with the
bare coupling. Only the two additional mixings use the bulk reduction. -/
def hard (α c l m y : ℝ) : End :=
  let (C0,_,M0,M1) := rules α c l m y
  let h := conj (χ α l m)/α
  ⟨l+y,C0+M0+M1,-Bulk.quartic (↑(1-c:ℝ))*h⟩

lemma hard_match (α c l m y : ℝ) :
    hard α c l m y = line α (1-c) l m y := by
  simp only [hard,vertices_match α c l m y,line,Bulk.quartic,neg_mul]

def routed (α c l m y : ℝ) (A R : ℂ) :=
  Bulk.route (↑(1-c:ℝ)) l (ix l) (Δ y) (conj (χ α l m)/α) A R

lemma diagrams_match (α c l m y : ℝ) (ha : α ≠ 0) (hy : y^2=m^2) (g q H : ℂ) :
    Bulk.sum (routed α c l m y (c*g*q) (c*g*H)) =
      softGraphs (↑(1-c:ℝ)) (ix l) (Δ y) (conj (χ α l m)/α) g q H := by
  obtain ⟨_,_,hh,_⟩ := dictionary α l m y ha hy
  unfold routed
  rw [Bulk.route_eq _ _ _ _ _ _ _ (show ix l = l*I by rfl) hh]
  simp only [Bulk.sum,softGraphs,ofReal_sub,ofReal_one,sub_sub_cancel]
  ring

/-- Compare four separate outputs. In particular an error in (e) cannot
be masked by the opposite error in (c). -/
theorem diagram_targets (α c l m y : ℝ) (ha : α ≠ 0) (hy : y^2=m^2) (g q H : ℂ) :
    routed α c l m y (c*g*q) (c*g*H) =
    TeX.diagrams c l (Δ y) g q H (printed α c l m y) := by
  obtain ⟨_,_,hh,_⟩ := dictionary α l m y ha hy
  unfold routed
  rw [Bulk.route_eq _ _ _ _ _ _ _ (show ix l = l*I by rfl) hh,printed_match α c l m y ha hy]
  simp only [TeX.diagrams,phase_sq,ofReal_sub,ofReal_one,sub_sub_cancel,Prod.mk.injEq]
  exact ⟨trivial,by ring,by ring,by ring⟩

/-- The first part of both section 6 theorems. These are identities of
cutoff integrals with endpoint terms displayed, for either late power.
The same functions rules and routed enter the subsequent Abel calculation. -/
def Reductions (α c : ℝ) : Prop :=
  ∀ (l m y : ℝ), y^2=m^2 →
    let z := Δ y
    let t := ix l
    let h := conj (χ α l m)/α
    let d : ℂ := ↑(1-c:ℝ)
    rules α c l m y = printed α c l m y ∧
    (∀ (w : Bulk.Window z t) (U V : Bulk.Leg)
      (A : Bulk.Kernel U.k z) (B : Bulk.Kernel V.k z), V.k^2=U.k^2 →
      Bulk.rawPair w U V A B d l h = Bulk.scale (w.avg (U.f*V.f)) (rules α c l m y)) ∧
    (∀ (w : Bulk.Window z t) (U : Bulk.Leg) (A D : Bulk.Kernel U.k z),
      ∃ hh : h*(3-z-t)*(z-t)=1,
        let G := Bulk.shiftSol w U (Bulk.bare w U A) d l h rfl hh
        ∀ x : ℝ, x < 0 →
          (w.solve D _ G.cf).f x = G.f x + D.u x*(D.A-Bulk.bracket G D.v D.dv w.a) +
            D.v x*(D.B+Bulk.bracket G D.u D.du w.b)) ∧
    (∀ (w : Bulk.Window z t) (U V W : Bulk.Leg)
      (A : Bulk.Kernel U.k z) (B : Bulk.Kernel V.k z) (D : Bulk.Kernel W.k z)
      (a b e : ℂ),
      W.k^2=U.k^2+V.k^2+2*a → U.k^2=V.k^2+W.k^2+2*b → V.k^2=W.k^2+U.k^2+2*e →
      ∃ hh : h*(3-z-t)*(z-t)=1, Bulk.rawTriangle w U V W A B D d l h a b e rfl hh =
        routed α c l m y (w.avg (U.f*V.f*W.f)) (Bulk.mixed w U V W A B D)) ∧
    (∀ g q H : ℂ, routed α c l m y (c*g*q) (c*g*H) =
      TeX.diagrams c l z g q H (printed α c l m y))

theorem reductions (α c : ℝ) (ha : α ≠ 0) : Reductions α c := by
  intro l m y hy z t h d
  refine ⟨(vertices_match α c l m y).trans (printed_match α c l m y ha hy).symm,?_,?_,?_,
    diagram_targets α c l m y ha hy⟩
  · intro w U V A B hk
    rw [Bulk.pair_integrals w U V A B d l h hk (delta_ne y),Bulk.hard_eq _ _ _ _ _ _ (show t = l*I by rfl),
      vertices_match]
  · intro w U A D
    obtain ⟨_,_,hh,_⟩ := dictionary α l m y ha hy
    exact ⟨hh,Bulk.reconstruct w D _⟩
  · intro w U V W A B D a b e ha' hb he
    obtain ⟨_,_,hh,_⟩ := dictionary α l m y ha hy
    refine ⟨hh,?_⟩
    exact Bulk.triangle_integrals w U V W A B D d l h a rfl hh b e (delta_ne y) ha' hb he
end Clock.Paper
