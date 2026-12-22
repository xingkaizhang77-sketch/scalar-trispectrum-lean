module
public import MWZ.CommonBCDefect
/-! Uniform transport of diagrams (b) and (c) to the shared late
surface. The strict separation follows from the actual open routes. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.CommonTransport (Vanish Kernel)
open MWZ.BDOrderBC (Admits)
variable {G H : Kernel} {U V : ℝ → Wave} {A W : Wave} {r m : ℝ} {j : Vec}

variable {K : Mom} {q : ℝ}

lemma source_lost (hp : Physical p P) (ha : p.α≠0) (hk : 0<k) (ht : 0<t) (hi : 0<mag i)
    (hs : k<t+mag i) (h : Admits a r W) (w : Regular a W) (d : r<0) (n : r+max 0 (k+-t)<0)
    (hj : 0<mag j) (c : Bool) :
    Lost (fun e b x => outer (fun t' => W t' * limited p k a b (sourceAt p c k t i b) t') e x *
      centeredAt p j a b x)
      (fun e x => outer (fun t' => W t' * hard p k a (source p c k t i) t') e x *
        Triad.centered p a x (mag j)) := by
  have l := prepare hp ha hk ht hi hs a
  have u c := (l.main c).lost hk h w (BDOrderBC.charged_line hp ha c a hk ht hi hs).response.admits
    n d hp ha hj
  cases c
  · exact u false
  have z d' := (l.side d').lost hk h w (extraAdmits hp ha hk ht hi hs a d') n d hp ha hj
  apply (((u true).reduce (loss_zero p hi true) (z true)).reduce
    (loss_zero p hi false) (z false)).congr _ (fun _ _ _ => rfl)
  intro _ _ b hb x hx
  simp only [outer]
  rw [show limited p k a b (sourceAt p true k t i b) x = _ from
    (l.eval hp hi true hx hb).limit.limUnder_eq]
  simp only [value,↓reduceIte]
  ring

theorem current_lost (hp : Physical p P) (ha : p.α≠0) (l : BDOrderBC.OpenLegs K q) (hq : 0<q)
    (o : Option Bool) (a : Bool) :
    Lost (commonCurrent p K q o a) (Orders.B.kernel p K q o a) := by
  have m := prepare hp ha (l.d o) (l.tpos o) l.m (l.ineq o) a
  have w := (regular_leg a (l.rpos o)).scale (amplitude p o.isSome a (currentR K o))
  have t := (BDOrderBC.exponential a (l.rpos o)).scale (amplitude p o.isSome a (currentR K o))
  have d : 0<mag (Triad.ray q) := by rwa [Triad.radial hq]
  have s : max 0 (ExchangeCharged.diagonal K q o + -currentT K o) < currentR K o :=
    max_lt (l.rpos o) (by linarith [l.out o])
  apply (source_lost hp ha (l.d o) (l.tpos o) l.m (l.ineq o) t w (neg_lt_zero.mpr (l.rpos o))
    (by linarith) d o.isSome).congr
  · intro e _ b hb x hx
    rw [commonCurrent,(read_at hp ha l m e hx hb).2.limUnder_eq]
    rfl
  intro e x _
  rw [Triad.radial hq]
  simp only [outer,Orders.B.kernel,ExchangeCharged.physical,ExchangeCharged.weight,mul_assoc]

theorem vanish (hp : Physical p P) (ha : p.α≠0) (l : BDOrderBC.OpenLegs K q) (hq : 0<q)
    (o : Option Bool) (a : Bool) :
    Vanish (fun e b x => Orders.B.kernel p K q o a e x - commonCurrent p K q o a e b x) :=
  (current_lost hp ha l hq o a).change

end MWZ.CommonBC
