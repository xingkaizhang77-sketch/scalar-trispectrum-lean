module
public import MWZ.ExchangeCarrierC
public import MWZ.ExchangeChargedVertex
/-! Branch sum for the second hard propagator of graph (c). -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window

open MWZ.ExchangeBox MWZ.Triad MWZ.ExchangeCarrier
variable {p : Model} {K : Mom} {x y : ℝ}

def cFactor (p : Model) (a : Bool) := I * MWZ.sign a * (Bulk.cubic (Attach.d p) p.l / p.Λ)^2

def cWick (p : Model) (K : Mom) (q : ℝ) (s a : Bool) (x y : ℝ) :=
  ∑ b : Bool, (if s then bridge p K b a y x (K 0 + K 1)
    else bridge p K a b x y (K 0 + ray q)) *
      ExchangeBox.rawLimit p (K 1) b y * centered p a x q

def cSource (p : Model) (K : Mom) (s b : Bool) (y : ℝ) :=
  vel (Dyson.leg (mag (K (if s then 0 else 2))) b).v y * ExchangeBox.rawLimit p (K 1) b y

def cEdge (K : Mom) (q : ℝ) (s : Bool) :=
  if s then mag (K 0 + K 1) else mag (K 0 + ray q)

lemma reversed (h : ℝ → ℂ) (x y : ℝ) (a b : Bool) :
    line y x b a (heavy (h y) (h x)) = line x y a b (heavy (h x) (h y)) := by
  rw [heavy_eq, heavy_eq]
  rcases lt_trichotomy x y with e|e|e
  · cases a <;> cases b <;> simp [QFT.InIn.propagator, e, not_lt_of_ge e.le, mul_comm]
  · subst y; cases a <;> cases b <;> simp [QFT.InIn.propagator, mul_comm]
  · cases a <;> cases b <;> simp [QFT.InIn.propagator, e, not_lt_of_ge e.le, mul_comm]

theorem cWick_eq (p : Model) (q : ℝ) (s a : Bool) (hx : x<0) (hy : y<0)
    (h0 : 0 < mag (K 0)) (h2 : 0 < mag (K 2)) :
    cWick p K q s a x y = cFactor p a *
      vel (Dyson.leg (mag (K (if s then 2 else 0))) a).v x * centered p a x q *
        vertex p (cEdge K q s) a x (cSource p K s) y := by
  rw [cWick,vertex,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hz (i : Vec) (hi : 0<mag i) (d : Bool) (z : ℝ) (h : z<0) :=
    Attach.current_weight p i rfl hi d h
  cases s
  · simp only [Bool.false_eq_true,ite_false,bridge,cEdge,cSource]
    rw [show ins p .current a x * ins p .current b y * Window.external (K 0) true a x *
      Window.external (K 2) true b y =
        ins p .current a x * Window.external (K 0) true a x *
          (ins p .current b y * Window.external (K 2) true b y) by ring,
      hz _ h0 _ _ hx,hz _ h2 _ _ hy]
    simp only [Attach.current,cFactor,Attach.link,prop,Dline,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  · simp only [ite_true,bridge,cEdge,cSource]
    rw [show ins p .current b y * ins p .current a x * Window.external (K 0) true b y *
      Window.external (K 2) true a x =
        ins p .current b y * Window.external (K 0) true b y *
          (ins p .current a x * Window.external (K 2) true a x) by ring,
      hz _ h0 _ _ hy,hz _ h2 _ _ hx]
    simp only [Attach.current,cFactor,Attach.link,prop,Dline,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [reversed]
    ring

end MWZ.ExchangeCharged
