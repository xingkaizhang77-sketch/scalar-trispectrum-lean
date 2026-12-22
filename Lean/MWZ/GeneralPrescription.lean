module
public import MWZ.GeneralRecovery

/-! One list of hard kernels for both the finite-window equality and
the time-first observable. The prescription acts on densities, not
on fitted coefficients. No choice of reference soft momentum is made. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Moving (Block)

namespace Protocol

/-- An averaged reference, a density with its counterterm, or a
nested density whose inner integral is completed first. -/
abbrev Term := (Cutoffs → ℂ) ⊕ ((Wave × Wave) ⊕ (Cutoffs → Wave))

def windowed (w : Cutoffs) : Term → ℂ
  | .inl F => F w
  | .inr (.inl (F, ct)) => (∫ t, F t ∂window w) + ct (-w.b)
  | .inr (.inr F) => ∫ t, F w t ∂window w

def switched (e r : ℝ) : Term → ℂ
  | .inl F => SK.observation F e r
  | .inr (.inl (F, ct)) =>
    (∫ x in r..r⁻¹, damping e x * ((-1/(↑(-x):ℂ))^4 * F (-x))) + ct r
  | .inr (.inr F) => ∫ t in Iio (0:ℝ), damping e (-t) * (-1/(t:ℂ))^4 *
      limUnder Clock.Bulk.SoftRetarded.endFilter (fun w => F w t)

def hard (eval : Term → ℂ) (p : Model) (i j : Vec) (q : Bool) : Block := fun a v =>
  let ref := fun b => eval (.inl (fun w => Local.fp p (-b) b q w a v))
  let d := fun b c => eval (.inr (.inl (directFn p b c q a v, counter p b c q a v)))
  let m := fun b c => eval (.inr (.inr (piece p b c q a v)))
  average2 (ref j) (ref i) + (d i j - average2 (d (-j) j) (d (-i) i)) +
    (m i j - m (-j) j) + (m j i - m (-i) i)

def two (eval : Term → ℂ) (p : Model) (K : Mom) (s : ℝ) :=
  combine p K s (hard eval p (K 0) (K 1)) (hard eval p (K 2) (K 3))

def fromTree (w : Cutoffs) (p : Model) (K : Mom) (s e r : ℝ) :=
  original w p K e - General.reference w p K s e + two (switched e r) p K s

lemma arm_live (p : Model) {i j : Vec} (hi : 0<mag i) (hj : 0<mag j)
    (q : Bool) (w : Cutoffs) :
    hard (windowed w) p i j q = placed p i j q w := by
  funext a v
  simp only [hard,windowed,placed,directAt,changeMix,triplet_density,
    mixed_density w p hi,mixed_density w p hj]

theorem reduced (p : Model) (K : Mom) (s e r : ℝ) :
    two (switched e r) p K s = atEnds p K s e r := rfl

structure Same (p : Model) (K : Mom) (s : ℝ) : Prop where
  initial : ∀ w, original w p K 0 = Sample.error p K s 0 0 w +
    two (windowed w) p K s + rest w p K
  applied : ∀ w e r, fromTree w p K s e r = adjusted w p K s e r
  result : ∃ L : Wave, (∀ᶠ e in pos0, (∀ r, 0<r →
    Tendsto (fun y => fromTree (Sector.clip (ExchangeDiff.surface r) y) p K s e r)
      atBot (𝓝 (stage p K s e r))) ∧ Tendsto (stage p K s e) pos0 (𝓝 (L e))) ∧
    Tendsto L pos0 (𝓝 (read p K s))

theorem same {p : Model} {K : Mom} {s : ℝ}
    (a : 0<mag (K 0)) (b : 0<mag (K 1)) (c : 0<mag (K 2)) (d : 0<mag (K 3))
    (z : Recovery p K s) : Same p K s := by
  have j (w e r) : fromTree w p K s e r = adjusted w p K s e r := by
    rw [fromTree,reduced,adjusted,z.split]
    abel
  refine ⟨?_,j,?_⟩
  · intro w
    have l : two (windowed w) p K s = cut w p K s := by
      unfold two cut
      rw [show hard (windowed w) p (K 0) (K 1) = (fun q => placed p (K 0) (K 1) q w)
        from funext (fun q => arm_live p a b q w),
        show hard (windowed w) p (K 2) (K 3) = (fun q => placed p (K 2) (K 3) q w)
        from funext (fun q => arm_live p c d q w)]
    rw [z.full,z.split,l,add_assoc]
  obtain ⟨L,g,r⟩ := z.ends
  refine ⟨L,?_,r⟩
  filter_upwards [g] with e v
  exact ⟨fun x hx => (v.1 x hx).congr (fun y => (j _ _ _).symm),v.2⟩

theorem path {p : Model} {k t : ℝ} {X : ℝ → Mom} (hk : 0<k) (ht : 0<t)
    (h : Path k t X) (v : Result p k t X) : ∀ᶠ s in pos0, Same p (X s) s := by
  obtain ⟨a,b,c,d⟩ := h.arms
  filter_upwards [a.eventually (lt_mem_nhds hk),b.eventually (lt_mem_nhds hk),
    c.eventually (lt_mem_nhds ht),d.eventually (lt_mem_nhds ht),recovery hk ht h v]
    with s A B C D z using same A B C D z

end Protocol
end MWZ.General
