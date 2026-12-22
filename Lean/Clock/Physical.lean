module
public import Clock.Individual
public import Clock.SurfaceAssembly
public import Clock.OrderedTailSignal
public import Clock.SoftRetardedAbel
public import Clock.BDModeWightman
public import Clock.PairShift
public import Clock.MeasuredTriangle

/-! Physical input and output of the projected integrals. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock
open InIn
namespace Paper
open Bulk.SK

open scoped ComplexConjugate in
/-- Signed, regulated hard diagrams in the order (d), (b), (e), (c).
All dimensional couplings common to the four terms have been removed. -/
def hardGraphs (α c l m r t u : ℝ) : Bulk.Cutoffs → Bulk.Four :=
  if h : 0 < r ∧ 0 < t ∧ 0 < u ∧ 0 < m then
    triangleIntegrals l m r t u h.1 h.2.1 h.2.2.1 h.2.2.2 (↑(1-c:ℝ)) (conj (χ α l m)/α)
  else 0

def readGraphs (G : Bulk.Cutoffs → Bulk.Four) : Bulk.Four :=
  (abel (observation fun c => (G c).1),abel (observation fun c => (G c).2.1),
    abel (observation fun c => (G c).2.2.1),abel (observation fun c => (G c).2.2.2))

def FourGraphs (α c l m r t u : ℝ) : Prop :=
  ∀ n : ℝ, 0 < n →
    ReadsFour (hardGraphs α c (n*l) (n*m) r t u)
      (routed α c (n*l) (n*m) (-(n*m)) (Q (n*l-n*m) r t u) (physical l m r t u n))

def Individual (α c l m : ℝ) : Prop :=
  ∀ r t u : ℝ, 0 < r → 0 < t → 0 < u → r+t+u=1 →
    2*r < 1 → 2*t < 1 → 2*u < 1 →
    let H := physical l m r t u
    (∀ n : ℝ, 0 < n → Evaluates (triangleLine (n*l) (n*m) r t u) (H n)) ∧
    Response l m r t u H ∧ FourGraphs α c l m r t u ∧
    Tendsto (fun n : ℝ =>
      let g := readGraphs (hardGraphs α c (n*l) (n*m) r t u)
      Bulk.scale g.1⁻¹ g) atTop (𝓝 (targets c l m r t u))

private lemma readGraphs_eq {G : Bulk.Cutoffs → Bulk.Four} {v : Bulk.Four}
    (h : ReadsFour G v) : readGraphs G = v := by
  unfold readGraphs
  rw [abel_eq h.1.2,abel_eq h.2.1.2,abel_eq h.2.2.1.2,abel_eq h.2.2.2.2]

/-- Coherent sum of the four independently integrated hard diagrams,
with the common soft amplitude restored before squaring. -/
def graphSum (α c l m r t u : ℝ) : Wave := fun n =>
  c * BD.g (n*l) (n*m) (-(n*m)) *
    Bulk.sum (readGraphs (hardGraphs α c (n*l) (n*m) r t u))

lemma graphSum_eq {α c l m r t u n : ℝ} (ha : α ≠ 0)
    (G : FourGraphs α c l m r t u) (hn : 0 < n) :
    graphSum α c l m r t u n =
      softResult (↑(1-c:ℝ)) (ix (n*l)) (Δ (-(n*m))) (BD.g (n*l) (n*m) (-(n*m)))
        (Q (n*l-n*m) r t u) (physical l m r t u n) := by
  obtain ⟨hz,ht,hh,_⟩ := dictionary α (n*l) (n*m) (-(n*m)) ha (neg_sq _)
  rw [graphSum,readGraphs_eq (G n hn),← soft_exact _ _ _ _ hz ht hh,
    ← diagrams_match α c _ _ _ ha (neg_sq _)]
  simp only [routed,Bulk.sum,Bulk.route,Bulk.move,Bulk.current,Bulk.pinch,
    Bulk.charged,Bulk.split,Bulk.source,Bulk.cubic,div_eq_mul_inv]
  ring

theorem measured_total {α c l m r t u : ℝ} (ha : α ≠ 0) (hm : 0 < m) (hl : m < l)
    (hs : r+t+u=1) (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1)
    (G : FourGraphs α c l m r t u) (h : Response l m r t u (physical l m r t u)) :
    Tendsto (fun n : ℝ => n^2*normSq (graphSum α c l m r t u n)) atTop
      (𝓝 (Real.pi^2*l/(m*(l+m)^2)*total (1-c) l m (shape l m r t u)^2)) := by
  apply (BD.response_limit (1-c) l m r t u hl hm hs ar.le at'.le au.le _ h).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [graphSum_eq ha G hn]

private lemma relative (α c l m : ℝ) (q H : ℂ) (hq : q ≠ 0) :
    let g := routed α c l m (-m) q H
    Bulk.scale g.1⁻¹ g = routed α c l m (-m) 1 (H/q) := by
  simp only [routed,Bulk.scale,Bulk.route,Bulk.move,Bulk.current,Bulk.pinch,
    Bulk.charged,Bulk.split,Bulk.source,Prod.mk.injEq,div_eq_mul_inv]
  exact ⟨mul_inv_cancel₀ hq,by field_simp,by field_simp,by field_simp⟩

theorem physical_coefficients (α c l m : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) :
    Individual α c l m := by
  intro r t u hr ht hu hs ar at' au
  obtain ⟨ev,h⟩ := response_integral hm hl hr ht hu hs ar at' au
  have G : FourGraphs α c l m r t u := by
    intro n hn
    have e := (dictionary α (n*l) (n*m) (-(n*m)) ha (neg_sq _)).2.2.1
    rw [hardGraphs,dite_eq_left ⟨hr,ht,hu,mul_pos hn hm⟩]
    exact read_triangle_integrals (mul_pos hn hm) (mul_lt_mul_of_pos_left hl hn)
      hr ht hu hs ar at' au _ _ e
  refine ⟨ev,h,G,?_⟩
  apply (individual α c l m r t u _ ha hm hl ar.le at'.le au.le h).congr'
  filter_upwards [eventually_gt_atTop 0,(BD.q_limit _ (sub_pos.mpr hl) r t u).eventually
    (lt_mem_nhds (by positivity : 0 < 2*Real.pi*(l-m)^2))] with n hn he
  have nz : Q (n*l-n*m) r t u ≠ 0 := by
    intro e
    simp [mul_sub,e] at he
  dsimp only
  rw [readGraphs_eq (G n hn)]
  exact (relative _ _ _ _ _ _ nz).symm

section
open Bulk Bulk.SoftRetarded MeasureTheory
open scoped ComplexConjugate

def Weighted (w y c : ℝ) (P : Wave) : Prop :=
  ∀ (D : Set ℝ), MeasurableSet D → D ⊆ Set.Iio 0 → ∀ W : Wave,
    IntegrableOn (fun t => W t * power (3/2) t) D →
    Tendsto (fun k => ∫ t in D, W t * softError w y c P k t) (𝓝[>] 0) (𝓝 0)

def WightmanLimit (m : ℝ) : Prop :=
  ∀ (μ : Measure (ℝ × ℝ)) (f : ℝ × ℝ → ℂ), (∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0) →
    AEStronglyMeasurable f μ → Integrable (BD.Schlafli.momentWeight f) μ →
    Tendsto (fun k : ℝ =>
      (∫ t, f t * (BD.Schlafli.mode k m t.1 * conj (BD.Schlafli.mode k m t.2)) ∂μ) -
      (∫ t, f t * BD.Schlafli.splitKernel k m t.2 t.1 ∂μ)) (𝓝[>] 0) (𝓝 0)

open PairFlux in
def HardPair (c l m : ℝ) : Prop :=
  ∀ (r : ℝ) (V : Vacuum r m) (α : ℝ) (ha : α ≠ 0),
    let D : ℂ := 1 - c
    let H := conj (χ α l m) / α
    let e := (dictionary α l m m ha rfl).2.2.1
    (∀ {ι : Type} {f : Filter ι} (cuts : ι → Cutoffs),
      Tendsto (fun i => (cuts i).a) f atBot →
      Tendsto (fun i => (cuts i).b) f future →
      ∀ w : Cutoffs,
        Tendsto (fun i => PairFlux.original l V D H w (cuts i) - reduced l V D H e w (cuts i)) f (𝓝 0)) ∧
    Reads (hardVertex l V D H e) (Clock.V D (ix l) (Δ m) * PairFlux.contact (l+m) r)

def Outer (l m c : ℝ) (P Q : Wave) : Prop :=
  ∀ {e b : ℝ}, 0 < e → b < 0 → ∀ p q r : ℝ,
    Tendsto (fun k =>
      branchError l m c e b p q P (fun _ => 1) (-1) (by norm_num) k -
      branchError l m c e b p q Q (fun _ => 1) 1 (by norm_num) k) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun k =>
      branchError l m c e b p q P (leg r (-1) (by norm_num)) (-1) (by norm_num) k -
      branchError l m c e b p q Q (leg r 1 (by norm_num)) 1 (by norm_num) k) (𝓝[>] 0) (𝓝 0)

/-- The same vacuum gives the heavy late coefficients and the soft insertion. -/
def SoftLines (c l m : ℝ) : Prop :=
  ∀ n : ℝ, 0 < n →
    let w := n*l
    let y := n*m
    (∀ (k : ℝ) (H : Vacuum k y),
      Tendsto (fun t : ℝ => H.u t / power (3/2) t -
        (BD.late y*(↑(-k*t:ℝ):ℂ)^ix y + BD.late (-y)*(↑(-k*t:ℝ):ℂ)^ix (-y)))
        (𝓝[<] 0) (𝓝 0)) ∧
    WightmanLimit y ∧ HardPair c w (-y) ∧
    ∃ P Q : Wave, Weighted w y c P ∧ Weighted w y c Q ∧ Outer w y c P Q ∧
      reads 1 w y c (BD.g w y) P ∧ reads 1 w y c (BD.g w y) Q ∧
      ∀ {k : ℝ} (H : Vacuum k y) {ι : Type} {f : Filter ι} (C : ι → Cutoffs),
        Tendsto (fun i => (C i).a) f atBot → Tendsto (fun i => (C i).b) f future →
        ∀ x : ℝ, x < 0 →
        let F := SoftRetarded.total k w y c (-1) (by norm_num)
        let G := SoftRetarded.total k w y c 1 (by norm_num)
        Tendsto (fun i => SoftRetarded.plus H.kernel (C i).a (C i).b F G x) f
          (𝓝 (rescale k w P x)) ∧
        Tendsto (fun i => SoftRetarded.minus H.kernel (C i).a (C i).b F G x) f
          (𝓝 (rescale k w Q x))

theorem soft_lines (c l m : ℝ) (hm : 0 < m) (hl : m < l) : SoftLines c l m := by
  intro n hn w y
  have hy : y ≠ 0 := (mul_pos hn hm).ne'
  obtain ⟨P,Q,g,j,p,q,h⟩ := physical_lines w y c (mul_pos hn (hm.trans hl)) hy
  refine ⟨fun _ H => BD.Schlafli.late_of_free H.pos hy H.free H.field,?_,?_,P,Q,
    fun _ md hd W hw => (global_limit w y c g p md hd W hw).2,
    fun _ md hd W hw => (global_limit w y c j q md hd W hw).2,fun {_ _} => outer_errors w y c g j p q,p,q,h⟩
  · intro μ f hμ hf hi
    exact BD.Schlafli.integrated_split (mul_pos hn hm) hμ hf hi
      (fun _ hk => BD.Schlafli.free hk hy) (fun _ hk => BD.Schlafli.field hk hy)
  · intro r H α ha
    exact PairFlux.equal_pair w H (neg_ne_zero.mpr hy) α c ha
end

/-- Collapsed cosine readout with the ordered commutator included.
Take the regulator limits at fixed h, then h → 0, then n → ∞. -/
def OrderedLimit (α c l m : ℝ) : Prop :=
  ∀ j : ℕ, ∃ A : Wave,
    (∀ n : ℝ, 0 < n → ∃ F : Wave,
      (∀ h : ℝ, 0 < h → Evaluates (Ordered.difference α (1-c) (n*l) (n*m) j h) (F h)) ∧
      Tendsto F (𝓝[>] 0) (𝓝 (A n))) ∧
    Tendsto (fun n => (A n).re) atTop (𝓝 (TeX.collapsed c l m))

theorem ordered_limit (α c l m : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hl : m < l) :
    OrderedLimit α c l m := by
  intro j
  refine ⟨fun n => ↑(cosineCoeff (1-c) (n*l) (n*m)),
    fun n hn => Ordered.difference_eval _ _ _ _ j ha (mul_pos hn hm),?_⟩
  rw [show TeX.collapsed c l m = amplitude (1-c) l m ^ 2 by
    unfold TeX.collapsed amplitude; rw [sub_sub_cancel,mul_pow]]
  simpa using (largeMass (1-c) l m hm hl).1

end Paper
end Clock
