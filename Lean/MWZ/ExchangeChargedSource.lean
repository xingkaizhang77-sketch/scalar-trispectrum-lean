module
public import MWZ.ExchangeChargedRet
/-! Closure under linear combinations. All primitives below are the
actual Abel integrals of a heavy homogeneous solution and the source.
Their formula is recovered by uniqueness of the regulator limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.ExchangeAbel MWZ.ExchangeCarrier MWZ.Spectrum MWZ.External MWZ.Window
variable {p : Model} {P : Bool → Wave} {a : Bool} {C : ℝ} {U V F G : ℝ → Wave}
    {k w f N : Wave} {z D : ℂ}

def primi (u F : Wave) (x : ℝ) := limUnder pos0 (weighted u F x)

def Wedge (U V F : ℝ → Wave) (f : Wave) (q t : ℝ) :=
  exp (f q*t) * (U q t * primi (V q) (F q) t - V q t * primi (U q) (F q) t)

structure Takes (U F : ℝ → Wave) : Prop where
  int : ∀ q t, t≤ -1 → ∀ e, 0<e →
    IntegrableOn (fun y => damping e |y| * density (U q) (F q) y) (Iic t)
  release : ∀ q t, t≤ -1 → Tendsto (weighted (U q) (F q) t) pos0 (𝓝 (primi (U q) (F q) t))
  moves : Tendsto (fun q => primi (U q) (F q) (-1)) pos0 (𝓝 (primi (U 0) (F 0) (-1)))

structure Source (p : Model) (P : Bool → Wave) (a : Bool) (U V : ℝ → Wave)
    (f : Wave) (F : ℝ → Wave) : Prop where
  left : Takes U F
  right : Takes V F
  retarded : Fits p P a (Wedge U V F f)

lemma Takes.plus (s : Takes U F) (t : Takes U G) :
    Takes U (fun q y => F q y + G q y) ∧ ∀ q x, x≤ -1 →
      primi (U q) (fun y => F q y + G q y) x = primi (U q) (F q) x + primi (U q) (G q) x := by
  have h (q x) (hx : x≤ -1) :
      Tendsto (weighted (U q) (fun y => F q y + G q y) x) pos0
        (𝓝 (primi (U q) (F q) x + primi (U q) (G q) x)) := by
    apply ((s.release q x hx).add (t.release q x hx)).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [weighted,weighted,weighted,← integral_add (s.int q x hx e he) (t.int q x hx e he)]
    simp only [density,mul_add,add_div]
  refine ⟨⟨?_,fun q x hx => by rw [primi,(h q x hx).limUnder_eq];exact h q x hx,?_⟩,
    fun q x hx => (h q x hx).limUnder_eq⟩
  · intro q x hx e he
    simp only [density,mul_add,add_div]
    exact (s.int q x hx e he).add (t.int q x hx e he)
  simp only [primi,(h _ (-1) le_rfl).limUnder_eq]
  exact s.moves.add t.moves

lemma Takes.scale (s : Takes U F) (d : Tendsto N pos0 (𝓝 (N 0))) :
    Takes U (fun q y => N q * F q y) ∧ ∀ q x, x≤ -1 →
      primi (U q) (fun y => N q * F q y) x = N q * primi (U q) (F q) x := by
  have lift (q e y : ℝ) :
      damping e |y| * density (U q) (fun y => N q * F q y) y =
      N q * (damping e |y| * density (U q) (F q) y) := by unfold density;ring
  have h (q x) (hx : x≤ -1) :
      Tendsto (weighted (U q) (fun y => N q * F q y) x) pos0 (𝓝 (N q * primi (U q) (F q) x)) := by
    apply ((s.release q x hx).const_mul (N q)).congr
    intro e
    simp only [weighted,lift,integral_const_mul]
  refine ⟨⟨?_,fun q x hx => by rw [primi,(h q x hx).limUnder_eq];exact h q x hx,?_⟩,
    fun q x hx => (h q x hx).limUnder_eq⟩
  · intro q x hx e he
    simp only [lift]
    exact (s.int q x hx e he).const_mul _
  simp only [primi,(h _ (-1) le_rfl).limUnder_eq]
  exact d.mul s.moves

lemma Source.plus (s : Source p P a U V f F) (t : Source p P a U V f G) :
    Source p P a U V f (fun q y => F q y + G q y) := by
  obtain ⟨l,l'⟩ := s.left.plus t.left
  obtain ⟨r,r'⟩ := s.right.plus t.right
  refine ⟨l,r,(s.retarded.plus t.retarded).equal ?_⟩
  intro q x hx
  simp only [Wedge,l' q x hx,r' q x hx]
  ring

lemma Source.scale (s : Source p P a U V f F) (d : Tendsto N pos0 (𝓝 (N 0))) :
    Source p P a U V f (fun q y => N q * F q y) := by
  obtain ⟨l,l'⟩ := s.left.scale d
  obtain ⟨r,r'⟩ := s.right.scale d
  refine ⟨l,r,(s.retarded.scale d).equal ?_⟩
  intro q x hx
  simp only [Wedge,l' q x hx,r' q x hx]
  ring
end MWZ.ExchangeCharged
