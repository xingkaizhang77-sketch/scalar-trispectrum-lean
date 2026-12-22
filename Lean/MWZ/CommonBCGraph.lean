module
public import MWZ.CommonBCNested
/-! The charged pair and the two routings of the twice-mixed
graph before integrating either current time. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.Triad (ray)
open MWZ.ExchangeBox (bridge)
variable {q y e : ℝ} {K : Mom}

def rawAt (p : Model) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) (b x y : ℝ) :=
  ∑ d : Bool,
    (match o with
    | none => Attach.three (fun z => Attach.HB p K true z ![d,a] ![y,x])
    | some s => (if s then bridge p K d a y x (K 0 + K 1)
        else bridge p K a d x y (K 0 + ray q)) * reversedAt p (K 1) d b y)
    * centeredAt p (ray q) a b x

lemma raw_b (ha : p.α≠0) (l : BDOrderBC.OpenLegs K q) (a : Bool) (b : ℝ)
    (hx : x<0) (hy : y<0) :
    rawAt p K q none a b x y =
      bFactor p a * vel (Dyson.leg (mag (K 2)) a).v x * centeredAt p (ray q) a b x *
        ExchangeCharged.vertex p (mag (K 0+K 1)) a x
          (Attach.sourceB p (mag (K 0+K 1)) (mag (K 0)) (mag (K 1))) y := by
  let J : Mom := fun j => if j=2 then K 0+K 1 else K j
  have k : Attach.Shape J (mag (K 0+K 1)) (mag (K 0)) (mag (K 1)) :=
    ⟨rfl,rfl,rfl,rfl,l.d none,l.l,l.m⟩
  rw [rawAt,ExchangeCharged.vertex,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have eq := Attach.charged k p ha d hy
  change Attach.three (fun z => Window.Split.direct p (K 0) (K 1) true z ![d] ![y]) = _ at eq
  have m : prop p (K 0+K 1) ![d,a] ![y,x] 0 1 = Attach.link p (K 0+K 1) a d x y :=
    Attach.backwards _ _ _ _ _
  rw [show Attach.three (fun z => Attach.HB p K true z ![d,a] ![y,x]) =
      Attach.three (fun z => Window.Split.direct p (K 0) (K 1) true z ![d] ![y]) *
      (ins p .current a x * Window.external (K 2) true a x) * Attach.link p (K 0+K 1) a d x y by
        simp only [Attach.three,Attach.HB,m,Matrix.cons_val_zero,Matrix.cons_val_one];ring,
    eq,Attach.current_weight p _ rfl l.r a hx]
  simp only [Attach.current,bFactor,Attach.link,prop,Dline,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

lemma raw_c (p : Model) (q : ℝ) (s a : Bool) (r : ℝ) (hx : x<0) (hy : y<0)
    (h0 : 0 < mag (K 0)) (h2 : 0 < mag (K 2)) :
    rawAt p K q (some s) a r x y =
      cFactor p a * vel (Dyson.leg (mag (K (if s then 2 else 0))) a).v x *
        centeredAt p (ray q) a r x * ExchangeCharged.vertex p (cEdge K q s) a x
          (sourceAt p true (cEdge K q s) (mag (K (if s then 0 else 2))) (K 1) r) y := by
  rw [rawAt,ExchangeCharged.vertex,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hz (i : Vec) (hi : 0<mag i) (d : Bool) (z : ℝ) (h : z<0) :=
    Attach.current_weight p i rfl hi d h
  cases s
  · simp only [Bool.false_eq_true,ite_false,ite_true,bridge,cEdge,sourceAt]
    rw [show ins p .current a x * ins p .current b y * Window.external (K 0) true a x *
      Window.external (K 2) true b y =
        ins p .current a x * Window.external (K 0) true a x *
          (ins p .current b y * Window.external (K 2) true b y) by ring,
      hz _ h0 _ _ hx,hz _ h2 _ _ hy]
    simp only [Attach.current,cFactor,Attach.link,prop,Dline,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  · simp only [ite_true,bridge,cEdge,sourceAt]
    rw [show ins p .current b y * ins p .current a x * Window.external (K 0) true b y *
      Window.external (K 2) true a x =
        ins p .current b y * Window.external (K 0) true b y *
          (ins p .current a x * Window.external (K 2) true a x) by ring,
      hz _ h0 _ _ hy,hz _ h2 _ _ hx]
    simp only [Attach.current,cFactor,Attach.link,prop,Dline,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [reversed]
    ring



theorem raw_at (ha : p.α≠0) (l : BDOrderBC.OpenLegs K q) (o : Option Bool) (a : Bool)
    (b : ℝ) (hx : x<0) (hy : y<0) :
    rawAt p K q o a b x y =
      (if o.isSome then cFactor p a else bFactor p a) * vel (Dyson.leg (currentR K o) a).v x *
      centeredAt p (ray q) a b x * ExchangeCharged.vertex p (ExchangeCharged.diagonal K q o) a x
        (sourceAt p o.isSome (ExchangeCharged.diagonal K q o) (currentT K o) (K 1) b) y := by
  cases o
  · exact raw_b ha l a b hx hy
  exact raw_c p q _ a b hx hy l.l l.r
end MWZ.CommonBC
