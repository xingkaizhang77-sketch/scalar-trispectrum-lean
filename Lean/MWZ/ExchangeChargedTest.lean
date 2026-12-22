module
public import MWZ.ExchangeChargedRead

/-! The moving-source hypotheses, and the two exact representations
of the same physical SK solution, matched at x = −1. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
variable {p : Model} {P : Bool → Wave} {a : Bool} {h r : ℝ → ℝ} {F : Bool → ℝ → Wave}
abbrev L (p : Model) (a : Bool) (h : ℝ → ℝ) (q : ℝ) := leftMode p a (h q)
abbrev R (p : Model) (a : Bool) (h : ℝ → ℝ) (q : ℝ) := rightMode p a (h q)
def tailGap (p : Model) (a : Bool) (h : ℝ → ℝ) (F : Bool → ℝ → Wave) (q x : ℝ) :=
  span (L p a h q) (F a q) (F (!a) q) x
def base (p : Model) (a : Bool) (h : ℝ → ℝ) (F : Bool → ℝ → Wave) (q : ℝ) :=
  latePiece (L p a h q) (R p a h q) (F a q) (F (!a) q)
def phys (p : Model) (a : Bool) (h : ℝ → ℝ) (F : Bool → ℝ → Wave) (q : ℝ) :=
  hard p (h q) a (fun b => F b q)

structure Local (p : Model) (a : Bool) (h : ℝ → ℝ) (F : Bool → ℝ → Wave) : Prop where
  regular : ∀ b q, Reg (F b q)
  gapInt : ∀ q x, x<0 → IntegrableOn (gapWave (L p a h q) (F a q) (F (!a) q)) (Ioc x 0)
  move : Tendsto (fun q => tailGap p a h F q (-1)) pos0 (𝓝 (tailGap p a h F 0 (-1)))
  loc : ∀ q, Reg (base p a h F q)
  bound : ∃ B : ℝ, ∀ q t, t∈Ioo (-1:ℝ) 0 → ‖base p a h F q t‖ ≤ B
  point : ∀ t, t∈Ioo (-1:ℝ) 0 → Tendsto (fun q => base p a h F q t) pos0 (𝓝 (base p a h F 0 t))

def Routed (p : Model) (P : Bool → Wave) (a : Bool) (r h : ℝ → ℝ) (F : Bool → ℝ → Wave) :=
  ∀ b, Source p P a (L p a h) (R p a h) (freqAt r a) (F b)

def Inside (p : Model) (a : Bool) (h : ℝ → ℝ) (F : Bool → ℝ → Wave) (q : ℝ) : Prop :=
  ∀ x, x<0 →
    (∀ e, 0<e → IntegrableOn (fun y => damping e |y| * (vertex p (h q) a x (fun b => F b q) y /
      (y:ℂ)^4)) (Iic 0)) ∧
    Tendsto (read p (h q) a x (fun b => F b q)) pos0 (𝓝 (phys p a h F q x))

def leftConst (p : Model) (a : Bool) (h : ℝ → ℝ) (F : Bool → ℝ → Wave) (q : ℝ) :=
  primi (R p a h q) (F a q) (-1)
def rightConst (p : Model) (a : Bool) (h : ℝ → ℝ) (F : Bool → ℝ → Wave) (q : ℝ) :=
  primi (L p a h q) (F (!a) q) (-1)
def freeConst (p : Model) (a : Bool) (h : ℝ → ℝ) (F : Bool → ℝ → Wave) (q : ℝ) :=
  tailGap p a h F q (-1) + primi (L p a h q) (F a q) (-1) - rightConst p a h F q

theorem glue (pos : ∀ q, 0<h q) (z : Local p a h F) (s : Routed p P a r h F)
    (q : ℝ) :
    Inside p a h F q ∧ ∀ x, x<0 →
      phys p a h F q x = base p a h F q x + L p a h q x * leftConst p a h F q -
        R p a h q x * rightConst p a h F q ∧
      phys p a h F q x =
        L p a h q x * primi (R p a h q) (F a q) x -
        R p a h q x * primi (L p a h q) (F a q) x +
        R p a h q x * freeConst p a h F q := by
  have j := free_pair p a (pos q)
  have fl (b) := density_cont j.1 (z.regular b q)
  have fr := density_cont j.2.1 (z.regular a q)
  have pieces (x : ℝ) (hx : x<0) :=
    release (p:=p) (k:=h q) (a:=a) (M:=fun b => F b q) hx (z.gapInt q x hx)
      (carry (s a).right fr hx).1 (carry (s (!a)).left (fl _) hx).1
      (carry (s a).right fr hx).2.1 (carry (s (!a)).left (fl _) hx).2.1
  refine ⟨fun x hx => ⟨(pieces x hx).1,(pieces x hx).2.1⟩,?_⟩
  intro x hx
  have shiftL b := (carry (s b).left (fl b) hx).2.2
  have shiftR := (carry (s a).right fr hx).2.2
  let U := L p a h q
  have dt : tailGap p a h F q x = tailGap p a h F q (-1) -
      (∫ y in (-1:ℝ)..x, density U (F a q) y) +
      ∫ y in (-1:ℝ)..x, density U (F (!a) q) y := by
    have e (x : ℝ) (hx : x<0) : IntervalIntegrable
        (gapWave U (F a q) (F (!a) q)) volume x 0 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr (z.gapInt q x hx)
    have i b := ((fl b).mono (negInterval neg_one_lt_zero hx)).intervalIntegrable (μ:=volume)
    have b := intervalIntegral.integral_add_adjacent_intervals
      ((e (-1) neg_one_lt_zero).trans (e x hx).symm) (e x hx)
    rw [intervalIntegral.integral_of_le hx.le,intervalIntegral.integral_of_le neg_one_lt_zero.le] at b
    have d : gapWave U (F a q) (F (!a) q) =
        fun y => density U (F a q) y - density U (F (!a) q) y := by
      funext y;simp only [gapWave,density,mul_sub,sub_div]
    rw [d,intervalIntegral.integral_sub (i a) (i (!a))] at b
    unfold tailGap span
    rw [d]
    linear_combination b
  constructor
  · unfold phys base latePiece leftConst rightConst
    rw [(pieces x hx).2.2,shiftR,shiftL]
    ring
  · have n := (pieces x hx).2.2
    change phys p a h F q x = L p a h q x * _ + R p a h q x * (tailGap p a h F q x - _) at n
    rw [n,dt,shiftL,shiftL,freeConst,rightConst]
    unfold U
    ring

end MWZ.ExchangeCharged
