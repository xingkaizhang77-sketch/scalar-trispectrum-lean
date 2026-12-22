module
public import MWZ.ExchangeSqueezedPathLate
public import MWZ.ExchangeAbelHigh
public import MWZ.ExchangeAbelMoment

/-! Integrate a product of three external polynomials and the common
Abel factor by shifts of absolutely integrable Fourier moments.
The moment identities are also valid before taking the soft limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeLate
open MWZ.Spectrum MWZ.ExchangeAbel

def stepPoly (A : ℂ) (M : ℕ → ℂ) (n : ℕ) : ℂ := M n + A * M (n+1)
def fourPoly (A B D E : ℂ) (M : ℕ → ℂ) : ℂ :=
  stepPoly A (stepPoly B (stepPoly D (stepPoly E M))) 0

def monomial (A : ℂ) (x : ℝ) := 1 + A * x
def fourFactor (A B D E : ℂ) (x : ℝ) :=
  monomial A x * (monomial B x * (monomial D x * monomial E x))

structure Moments (z w : ℂ) (U H : Wave) (M : ℕ → ℂ) : Prop where
  good : ∀ n, IntegrableOn (fun x => H x * entry n z w U x) (Iic (-1))
  value : ∀ n, (∫ x in Iic (-1:ℝ), H x * entry n z w U x) = M n

lemma bump {z w : ℂ} {U H : Wave} {M : ℕ → ℂ}
    (h : Moments z w U H M) (A : ℂ) :
    Moments z w U (fun x => monomial A x * H x) (stepPoly A M) := by
  have eq (n : ℕ) (x : ℝ) :
      monomial A x * H x * entry n z w U x =
      H x * entry n z w U x + A * (H x * entry (n+1) z w U x) := by
    simp only [monomial,entry,pw,pow_succ]
    ring
  constructor
  · intro n
    simp_rw [eq]
    exact (h.good n).add ((h.good (n+1)).const_mul A)
  · intro n
    simp_rw [eq]
    rw [integral_add (h.good n) ((h.good (n+1)).const_mul A),integral_const_mul,h.value,h.value]
    rfl

lemma four_integral {z w : ℂ} {U : Wave}
    (h : ∀ n, IntegrableOn (entry n z w U) (Iic (-1))) (A B D E : ℂ) :
    IntegrableOn (fun x => fourFactor A B D E x * entry 0 z w U x) (Iic (-1)) ∧
    (∫ x in Iic (-1:ℝ), fourFactor A B D E x * entry 0 z w U x) =
      fourPoly A B D E (fun n => moment n z w U) := by
  have u : Moments z w U (fun _ => 1) (fun n => moment n z w U) :=
    ⟨fun n => by simpa using h n,fun n => by simp [ExchangeAbel.moment]⟩
  have m := bump (bump (bump (bump u E) D) B) A
  simpa only [fourFactor,fourPoly,mul_one] using And.intro (m.good 0) (m.value 0)

lemma readStep {M : ℕ → ℝ → ℝ → ℂ} {L : ℕ → ℂ} {A : ℝ → ℝ → ℂ} {a : ℂ}
    (h : ∀ n, Reads (M n) (L n)) (u : Reads A a) (n : ℕ) :
    Reads (fun q e => stepPoly (A q e) (fun i => M i q e) n) (stepPoly a L n) :=
  (h n).add (u.mul (h (n+1)))

lemma readFour {M : ℕ → ℝ → ℝ → ℂ} {L : ℕ → ℂ} {A B D : Wave} {a b d : ℂ}
    (h : ∀ n, Reads (M n) (L n))
    (u : Tendsto A pos0 (𝓝 a)) (t : Tendsto B pos0 (𝓝 b)) (j : Tendsto D pos0 (𝓝 d)) :
    Reads (fun q e => fourPoly (A q) (B q) (D q) (-(e:ℂ)) (fun i => M i q e))
      (fourPoly a b d 0 L) := by
  have s : Reads (fun _ e => -(e:ℂ)) 0 := by
    simpa only [neg_one_mul,neg_zero] using (ExchangeAbel.const (-1)).mul ExchangeAbel.damp
  exact readStep (readStep (readStep (readStep h s) (frozen j)) (frozen t)) (frozen u) 0

lemma integrable_ref {U : Wave} {r C : ℝ} {z : ℂ} (g : Growth U r C) (hz : z.re+r < 3) :
    IntegrableOn (entry 0 z 0 U) (Iic (-1)) := by
  have t := (past_rpow (s := z.re+r-4) (by linarith)).const_mul C
  exact t.mono' (((cont_entry _ _ _ g.cont).mono
    (Iic_subset_Iio.mpr neg_one_lt_zero)).aestronglyMeasurable measurableSet_Iic)
    ((ae_restrict_mem measurableSet_Iic).mono fun _ hx => low_bound g hx (le_refl (0:ℝ)))

def grad (a : Bool) (r : ℝ) := I*r*Dyson.branchSign a

def far (A B D : ℂ) (e : ℝ) := (e:ℂ) + -(A+B+D)
def nested (A B D z : ℂ) (e : ℝ) (U : Wave) :=
  fourPoly A B D (-(e:ℂ)) (fun n => moment n z (far A B D e) U) - moment 0 z 0 U
def form (A B D z : ℂ) (e : ℝ) (U : Wave) (x : ℝ) :=
  fourFactor A B D (-(e:ℂ)) x * entry 0 z (far A B D e) U x - entry 0 z 0 U x

lemma far_pos (a : Bool) (r y z : ℝ) {e : ℝ} (he : 0<e) :
    0 < (far (grad a r) (grad a y) (grad a z) e).re := by
  cases a <;> simpa [far,grad,Dyson.branchSign] using he

lemma form_integral {U : Wave} {r C e : ℝ} {z A B D : ℂ}
    (g : Growth U r C) (hz : z.re+r < 3) (he : 0 < (far A B D e).re) :
    (∫ x in Iic (-1:ℝ), form A B D z e U x) = nested A B D z e U := by
  obtain ⟨u,w⟩ := four_integral (fun n => g.integrable n z he) A B D (-(e:ℂ))
  unfold form nested
  rw [integral_sub u (integrable_ref g hz),w]
  rfl

end MWZ.ExchangeLate
