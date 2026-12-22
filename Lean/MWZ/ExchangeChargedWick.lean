module
public import MWZ.ExchangeChargedPath
/-! Exact Wick identity before the charged hard integrals. In (b) the
pair energy and single-leg magnitude remain distinct at nonzero q. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeCharged
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.ExchangeAbel MWZ.ExchangeCarrier
open MWZ.Triad MWZ.ExchangeBox
variable {p : Model} {P : Bool → Wave} {K : Mom} {q x y : ℝ}
  {g : Action.Grad} {pot f u : Wave}

def bWick (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (a : Bool) (x y : ℝ) :=
  ∑ b : Bool, Attach.three fun z => Boxes.bTerm p B K z ![b,a] ![y,x] q

theorem bWick_eq (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (a : Bool) (hx : x<0) (hy : y<0) (hq : 0<q)
    (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1)) (h2 : 0<mag (K 2))
    (hl : 0<mag (K 0+K 1)) :
    bWick p (f 0) K q a x y =
      bFactor p a * vel (Dyson.leg (mag (K 2)) a).v x * centered p a x q *
        vertex p (mag (K 0+K 1)) a x (Attach.sourceB p (mag (K 0+K 1)) (mag (K 0)) (mag (K 1))) y := by
  let J : Mom := fun j => if j=2 then K 0+K 1 else K j
  have k : Attach.Shape J (mag (K 0+K 1)) (mag (K 0)) (mag (K 1)) := ⟨rfl,rfl,rfl,rfl,hl,h0,h1⟩
  rw [bWick,vertex,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have z (l : Option Bool) : Boxes.bTerm p (f 0) K l ![b,a] ![y,x] q =
      Attach.HB p K true l ![b,a] ![y,x] * centered p a x q := by
    apply peel_eq hp hx hq a (Attach.HB p K true l ![b,a] ![y,x])
    exact Attach.reduceB h (k:=Attach.route K q)
      (by change 0<mag (ray q);rwa [radial hq]) true hl l ![b,a] ![y,x]
  have eq := Attach.charged k p ha b hy
  change Attach.three (fun z => Window.Split.direct p (K 0) (K 1) true z ![b] ![y]) = _ at eq
  have m : prop p (K 0+K 1) ![b,a] ![y,x] 0 1 = Attach.link p (K 0+K 1) a b x y :=
    Attach.backwards _ _ _ _ _
  rw [show Attach.three (fun l => Boxes.bTerm p (f 0) K l ![b,a] ![y,x] q) =
      Attach.three (fun z => Window.Split.direct p (K 0) (K 1) true z ![b] ![y]) *
      (ins p .current a x * Window.external (K 2) true a x) * Attach.link p (K 0+K 1) a b x y *
      centered p a x q by
        simp only [Attach.three,z,Attach.HB,m,Matrix.cons_val_zero,Matrix.cons_val_one];ring,
    eq,Attach.current_weight p _ rfl h2 a hx]
  simp only [Attach.current,bFactor,Attach.link,prop,Dline,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

def raw (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (s : Option Bool) (a : Bool) (x y : ℝ) :=
  match s with
  | none => bWick p B K q a x y
  | some j => cWick p K q j a x y

def currentR (K : Mom) (s : Option Bool) := mag (K (if s.getD true then 2 else 0))
def currentT (K : Mom) (s : Option Bool) := mag (K (if s.getD true then 0 else 2))
def diagonal (K : Mom) (q : ℝ) (s : Option Bool) := cEdge K q (s.getD true)

theorem raw_eq_vertex (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α≠0)
    (s : Option Bool) (a : Bool) (hx : x<0) (hy : y<0) (hq : 0<q)
    (h0 : 0<mag (K 0)) (h1 : 0<mag (K 1)) (h2 : 0<mag (K 2))
    (hl : 0<mag (K 0+K 1)) :
    raw p (f 0) K q s a x y =
      (if s.isSome then cFactor p a else bFactor p a) *
      vel (Dyson.leg (currentR K s) a).v x * centered p a x q *
      vertex p (diagonal K q s) a x
        (source p s.isSome (diagonal K q s) (currentT K s) (K 1)) y := by
  cases s
  · exact bWick_eq h hp ha a hx hy hq h0 h1 h2 hl
  exact cWick_eq p q _ a hx hy h0 h2

end MWZ.ExchangeCharged
