module
public import MWZ.AttachBoth
/-! The two hard currents may be interchanged. Their neutral line
then carries a different momentum even at leading soft order. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External
variable {p : Model} {K : Mom} {g : Action.Grad} {pot f u₀ : Wave} {P : Bool → Wave}
    {r t u v x y : ℝ} {c : Cutoffs}
    (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
    (k : Shape K t u r)

def edge (K : Mom) (s : Bool) := if s then K 0 else K 0+K 1
def out (t u : ℝ) (s : Bool) := if s then u else t

def rawTermC (p : Model) (B₀ : ℂ) (K : Mom) (v : ℝ) (s a : Bool) (x : ℝ)
    (b : Bool) (y : ℝ) (j e : Bool) (z : ℝ) :=
  norm p * (if s then otherPath p B₀ K v j ![a,b,e] ![x,y,z]
            else onePath p B₀ K v j ![b,a,e] ![y,x,z])

def outerC (p : Model) (B₀ : ℂ) (K : Mom) (v : ℝ) (s : Bool) (c : Cutoffs) (a : Bool) (x : ℝ) :=
  integrate c (fun b y => adjusted p c (rawTermC p B₀ K v s a x b y))

def integralC (p : Model) (B₀ : ℂ) (K : Mom) (v : ℝ) (c : Cutoffs) :=
  sweep c (outerC p B₀ K v false c) + sweep c (outerC p B₀ K v true c)

def currents (p : Model) (K : Mom) (t u v : ℝ) (s a : Bool) (x : ℝ) (b : Bool) (y : ℝ) :=
  current p (out t u s) a x * current p (out u t s) b y *
    wave p v x * link p (edge K s) a b x y

include h hp ha hv k
set_option maxHeartbeats 950000 in
theorem densityC (s a b : Bool) (hx : x<0) (hy : y<0) (j e : Bool) {z : ℝ} (hz : z<0) :
    rawTermC p (f 0) K v s a x b y j e z =
      currents p K t u v s a x b y * (weight p (K 1) j e z * link p (K 1) b e y z) := by
  have i : 0<mag (K 0) := by rw [k.T];exact k.pt
  have m : 0<mag (K 1) := by rw [k.U];exact k.pu
  have w := plus_mom k
  have n := ofReal_ne_zero.mpr ha
  have l := ofReal_ne_zero.mpr p.scale_pos.ne'
  have g : Triad.ray 0 = 0 := by funext n;fin_cases n <;> rfl
  have e' : prop p (K 0+K 1) ![b,a,e] ![y,x,z] 0 1 = link p (K 0+K 1) a b x y :=
    backwards _ _ _ _ _
  have e₁ : prop p (K 1) ![b,a,e] ![y,x,z] 0 2 = link p (K 1) b e y z := rfl
  have e₂ : prop p (K 1) ![a,b,e] ![x,y,z] 1 2 = link p (K 1) b e y z := rfl
  have e₃ : prop p (K 0) ![a,b,e] ![x,y,z] 0 1 = link p (K 0) a b x y := rfl
  have h₀ : ∀ i : Fin 3, ![x,y,z] i < 0 := by
    intro j;fin_cases j
    · exact hx
    · exact hy
    · exact hz
  cases s
  · rw [rawTermC,ite_eq_right Bool.false_ne_true,split1 h hp ha hv w m j _ _ hx]
    simp [leftC,HC,e',e₁,currents,out,edge]
    rw [(div_eq_iff l).mp (current_weight p _ k.T k.pt b hy).symm]
    rw [(div_eq_iff l).mp (current_weight p _ k.R k.pr a hx).symm]
    simp only [weight,pref,norm]
    field_simp
  · rw [rawTermC,ite_eq_left rfl,split2 h hp ha hv w m i j _ _ h₀]
    simp [rightC,HC,Attach.route,g,e₂,e₃,currents,out,edge]
    have s₀ := (div_eq_iff l).mp (current_weight p _ k.T k.pt a hx).symm
    have s₁ := (div_eq_iff l).mp (current_weight p _ k.R k.pr b hy).symm
    rw [s₀,s₁]
    simp only [weight,pref,norm]
    field_simp
end MWZ.Attach
