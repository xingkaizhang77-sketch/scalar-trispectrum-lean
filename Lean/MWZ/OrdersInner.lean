module
public import MWZ.OrdersLine
public import MWZ.ExchangeSurfaceCWick
public import MWZ.ExchangeSurfaceEWick

open Complex Filter MeasureTheory Set Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum MWZ.Triad MWZ.Window MWZ.External SoftRetarded
open MWZ.ExchangeBox MWZ.ExchangeSurface

variable {p : Model} {P : Bool → Wave} {i : Vec} {x : ℝ}

lemma separate_all (hi : 0<mag i) (p : Model) (q a : Bool) :
    Separate (fun w => lineAt w p i q a x) x := by
  cases q
  · exact separate_line hi _ _
  have o : (fun w => lineAt w p i true a x) = (fun w => conj (lineAt w p i false (!a) x)) := by
    funext w
    simpa using (line_flip p i (!a) false x w).symm
  rw [o]
  exact (separate_line hi p (!a)).flip

lemma separated {W : Bool → Bool → Wave} {A : ℂ} {a : Bool}
    (hi : 0<mag i) (c : HardRead p i a x W A) :
    Separate (fun w => Attach.rawHard w W true) x := by
  have z := (separate_all (x:=x) hi p true a).scale A
  have v := funext c.1
  rwa [v]

lemma arm {W : Bool → Bool → Wave} {A : ℂ} {a : Bool}
    (hi : 0<mag i) (hx : x<0) (c : HardRead p i a x W A) :
    Ribbon (fun w => Attach.rawHard w W true) (A * rawLimit p i a x) :=
  (separated hi c).complete hx c.2.1

def Branches (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop :=
  (∀ a s x, x<0 → Ribbon (innerE p B K a s q x)
    (limUnder endFilter (innerE p B K a s q x))) ∧
  ∀ s a x y, x<0 → y<0 → Ribbon (innerC p B K q s a x y)
    (ExchangeCharged.cWick p K q s a x y)

theorem inner {B : ℂ} {K : Mom} {q : ℝ} (a : InnerAt p B K q)
    (hi : 0<mag (K 1)) (hj : 0<mag (K 2)) : Branches p B K q := by
  have := path_limit.neBot
  constructor
  · intro b s x hx
    rw [(endpointE a b s hx).limUnder_eq]
    exact arm hj hx (a.1 s b x hx)
  intro s b x y hx hy
  apply Separate.complete _ hy (innerC_at a s b hx hy)
  unfold innerC
  simp only [Fintype.sum_bool]
  cases s
  · simp only [Bool.false_eq_true,ite_false]
    exact (separated hi (a.2 b true x y hx hy).2).add (separated hi (a.2 b false x y hx hy).2)
  · simp only [ite_true]
    exact (separated hi (a.2 true b y x hy hx).1).add (separated hi (a.2 false b y x hy hx).1)
end MWZ.Orders
