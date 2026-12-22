module
public import MWZ.FreeModes
public import Clock.Oscillators

/-! Free vacuum contractions of normalized positive-frequency modes.
Derivative flags are field insertions before contour ordering, so no
derivative acts on a step function. The low-momentum estimate is for
the undifferentiated Wightman function at fixed mass and fixed weight. -/
open Complex Clock Clock.Bulk Clock.Oscillator Filter Set MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.FreeModes

/-- Charge orientation and the two possible operator orders. -/
def opPair (q : Bool) (A B : ℂ) : QFT.InIn.Pair :=
  if q then ⟨expect (phi A) (dagger B), expect (dagger B) (phi A)⟩
  else ⟨expect (dagger A) (phi B), expect (phi B) (dagger A)⟩

lemma opPair_eq (q : Bool) (A B : ℂ) : opPair q A B = heavy A B := by
  cases q <;> simp [opPair,heavy,QFT.Wightman.modeSum,(two_point A B).1,
    (two_point A B).2.1,(two_point B A).1,(two_point B A).2.1]

def insertAt (f v : Wave) (d : Bool) (x : ℝ) : ℂ := if d then v x else f x

def heavyAt (k m : ℝ) := insertAt (BD.Schlafli.mode k m) (BD.Schlafli.dmode k m)

variable {k m x y t : ℝ} {f v : Wave}

lemma heavy_pair (hk : 0 < k) (hm : 0 < m) (H : Normal k (Δ m) f v)
    (hx : x < 0) (hy : y < 0) (q d e : Bool) :
    opPair q (insertAt f v d x) (insertAt f v e y) =
      heavy (heavyAt k m d x) (heavyAt k m e y) := by
  have J := heavy_normal hk hm
  obtain ⟨ζ,hζ,h⟩ := canonical_unique (real_mass m) H.1 J.1 H.2.1 J.2.1 H.2.2 J.2.2
  have z {t : ℝ} (ht : t < 0) (a : Bool) : insertAt f v a t = ζ * heavyAt k m a t := by
    cases a
    · exact (h t ht).1
    · exact (h t ht).2
  have p (A B : ℂ) : ζ*A * conj (ζ*B) = A * conj B := by
    rw [map_mul,mul_mul_mul_comm,hζ,one_mul]
  rw [opPair_eq,z hx,z hy]
  simp [heavy,QFT.Wightman.modeSum,-map_mul,p]

/-- The boundary insertion approaches zero through negative times. Its
branch can be either one since it is eventually later than the vertex. -/
lemma boundary_line (hk : 0 < k) (H : Normal k 0 f v) (ht : t < 0) (q p a : Bool) :
    Tendsto (fun x => line x t p a (opPair q (f x) (f t))) (𝓝[<] 0)
      (𝓝 ((Dyson.leg k a).f t)) ∧
    Tendsto (fun x => line x t p a (opPair q (f x) (v t))) (𝓝[<] 0)
      (𝓝 ((Dyson.leg k a).v t)) := by
  obtain ⟨F,V⟩ := light_boundary hk H ht
  have later : ∀ᶠ x : ℝ in 𝓝[<] 0, t < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
  cases a
  · have L {B C : ℂ} (h : Tendsto (fun x => f x * conj B) (𝓝[<] 0) (𝓝 C)) :
        Tendsto (fun x => line x t p false (opPair q (f x) B)) (𝓝[<] 0) (𝓝 (conj C)) := by
      apply h.star.congr'
      filter_upwards [later] with x hx
      rw [opPair_eq,heavy_eq]
      cases p <;> simp [QFT.InIn.propagator,hx]
    have ef : conj ((Dyson.leg k true).f t) = (Dyson.leg k false).f t := by
      rw [← Dyson.external_eq (fun _ => k) (i := 0) hk true t,
        ← Dyson.external_eq (fun _ => k) (i := 0) hk false t]
      simp [Light.external]
    have ev : conj ((Dyson.leg k true).v t) = (Dyson.leg k false).v t := by
      rw [← Dyson.slope_eq (fun _ => k) (i := 0) hk true ht,
        ← Dyson.slope_eq (fun _ => k) (i := 0) hk false ht]
      simp [Light.slope]
    rw [← ef,← ev]
    exact ⟨L F,L V⟩
  · have L {B C : ℂ} (h : Tendsto (fun x => f x * conj B) (𝓝[<] 0) (𝓝 C)) :
        Tendsto (fun x => line x t p true (opPair q (f x) B)) (𝓝[<] 0) (𝓝 C) := by
      apply h.congr'
      filter_upwards [later] with x hx
      rw [opPair_eq,heavy_eq]
      cases p <;> simp [QFT.InIn.propagator,hx]
    exact ⟨L F,L V⟩

open BD.Schlafli in
theorem integrated_pair (hm : 0 < m) (q : Bool)
    {u du : ℝ → Wave} (H : ∀ k : ℝ, 0 < k → Normal k (Δ m) (u k) (du k))
    {μ : Measure (ℝ × ℝ)} {w : ℝ × ℝ → ℂ}
    (hμ : ∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (momentWeight w) μ) :
    Tendsto (fun k : ℝ =>
      (∫ t, w t * (opPair q (u k t.1) (u k t.2)).greater ∂μ) -
      (∫ t, w t * splitKernel k m t.2 t.1 ∂μ)) (𝓝[>] 0) (𝓝 0) := by
  apply (integrated_split hm hμ hw hi (fun _ hk => BD.Schlafli.free hk hm.ne')
    (fun _ hk => field hk hm.ne')).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  apply congrArg (· - _)
  apply integral_congr_ae
  filter_upwards [hμ] with t ht
  have h : opPair q (u k t.1) (u k t.2) =
      heavy (BD.Schlafli.mode k m t.1) (BD.Schlafli.mode k m t.2) :=
    heavy_pair hk hm (H k hk) ht.1 ht.2 q false false
  simp [h,heavy,QFT.Wightman.modeSum]

open BD.Schlafli in
def PhysicalLegsWith (lightN heavyN : ℝ → Wave → Wave → Prop) (m : ℝ) : Prop :=
  (∀ k : ℝ, 0 < k → ∀ f v : Wave, heavyN k f v →
    ∀ x y : ℝ, x < 0 → y < 0 → ∀ q d e a b : Bool,
      line x y a b (opPair q (insertAt f v d x) (insertAt f v e y)) =
      line x y a b (heavy (heavyAt k m d x) (heavyAt k m e y))) ∧
  (∀ k : ℝ, 0 < k → ∀ f v : Wave, lightN k f v →
    ∀ t : ℝ, t < 0 → ∀ q p a : Bool,
    Tendsto (fun x => line x t p a (opPair q (f x) (f t))) (𝓝[<] 0)
      (𝓝 ((Dyson.leg k a).f t)) ∧
    Tendsto (fun x => line x t p a (opPair q (f x) (v t))) (𝓝[<] 0)
      (𝓝 ((Dyson.leg k a).v t))) ∧
  (∀ (q : Bool) (u du : ℝ → Wave), (∀ k : ℝ, 0 < k → heavyN k (u k) (du k)) →
    ∀ (μ : Measure (ℝ × ℝ)) (w : ℝ × ℝ → ℂ),
    (∀ᵐ t ∂μ, t.1 < 0 ∧ t.2 < 0) →
    AEStronglyMeasurable w μ → Integrable (momentWeight w) μ →
    Tendsto (fun k : ℝ =>
      (∫ t, w t * (opPair q (u k t.1) (u k t.2)).greater ∂μ) -
      (∫ t, w t * splitKernel k m t.2 t.1 ∂μ)) (𝓝[>] 0) (𝓝 0))

abbrev PhysicalLegs (m : ℝ) :=
  PhysicalLegsWith (fun k => Normal k 0) (fun k => Normal k (Δ m)) m

theorem physical_legs (m : ℝ) (hm : 0 < m) : PhysicalLegs m := by
  refine ⟨?_,fun _ hk _ _ H _ ht => boundary_line hk H ht,
    fun q _ _ H _ _ => integrated_pair hm q H⟩
  intro k hk f v H x y hx hy q d e a b
  rw [heavy_pair hk hm H hx hy]

end MWZ.FreeModes
