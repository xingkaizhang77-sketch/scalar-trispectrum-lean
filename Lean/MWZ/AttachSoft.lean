module
public import MWZ.TriadTotal
/-! The remaining times are fixed. Both soft vertices and both contour
labels are included before either soft endpoint is removed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External
variable {p : Model} {k : Mom} {g : Action.Grad} {pot f v : Wave}
  (h : EOM p g pot f v) (hs : 0<mag (k 3)) (q : Bool)

def HD (p : Model) (k : Mom) (q : Bool) (a : Signs 1) (t : Times 1) :=
  6 * ins p (.contact q) (a 0) (t 0) *
    Window.external (k 0) false (a 0) (t 0) *
    Window.external (k 1) false (a 0) (t 0) *
    Window.external (k 2) false (a 0) (t 0)

def rawD (p : Model) (B₀ : ℂ) (k : Mom) (q : Bool) (a : Signs 1) (t : Times 1) (w : Cutoffs) :=
  ∑ b : Bool, ∫ x, ∑ y : Bool, wickAt p B₀ D (specD k q y) ![a 0,b] ![t 0,x] ∂window w

include h hs in
theorem reduceD  (a : Signs 1) (t : Times 1) (w : Cutoffs) :
    rawD p (f 0) k q a t w = HD p k q a t * lineAt w p (k 3) (!q) (a 0) (t 0) := by
  have z' (y b : Bool) (x : ℝ) : wickAt p (f 0) D (specD k q y)
      ![a 0,b] ![t 0,x] = rhsD p k q y ![a 0,b] ![t 0,x] :=
    (Window.diagramD h w k q y hs).each (Equiv.refl _) ![a 0,b] ![t 0,x]
  have e (b : Bool) (x : ℝ) :
      (∑ y : Bool, wickAt p (f 0) D (specD k q y) ![a 0,b] ![t 0,x]) =
      HD p k q a t * (rawVertex p (k 3) (!q) b x * prop p (k 3) ![a 0,b] ![t 0,x] 0 1) := by
    rw [Fintype.sum_bool,z',z']
    simp [HD,rhsD,rawVertex,prop,Dline]
    ring
  simp_rw [rawD,e,integral_const_mul,Fintype.sum_bool,lineAt,rawIntegral,mul_add]

def HB (p : Model) (k : Mom) (q : Bool) (z : Option Bool) (a : Signs 2) (t : Times 2) :=
  Window.Split.direct p (k 0) (k 1) q z ![a 0] ![t 0] *
    ins p .current (a 1) (t 1) * Window.external (k 2) true (a 1) (t 1) *
    prop p (k 0+k 1) a t 0 1

def rawB (p : Model) (B₀ : ℂ) (k : Mom) (q : Bool) (z : Option Bool) (a : Signs 2) (t : Times 2) (w : Cutoffs) :=
  ∑ b : Bool, ∫ x, ∑ y : Bool, wickAt p B₀ B (specB k q z y) ![a 0,a 1,b] ![t 0,t 1,x] ∂window w

include h hs in
theorem reduceB (hk : 0<mag (k 0+k 1)) (z : Option Bool) (a : Signs 2) (t : Times 2) (w : Cutoffs) :
    rawB p (f 0) k q z a t w = HB p k q z a t * lineAt w p (k 3) (!q) (a 1) (t 1) := by
  have z' (y b : Bool) (x : ℝ) : wickAt p (f 0) B (specB k q z y)
      ![a 0,a 1,b] ![t 0,t 1,x] = rhsB p k q z y ![a 0,a 1,b] ![t 0,t 1,x] :=
    (diagramB h w k q z y ⟨hk,hs⟩).each (Equiv.refl _) ![a 0,a 1,b] ![t 0,t 1,x]
  have e (b : Bool) (x : ℝ) :
      (∑ y : Bool, wickAt p (f 0) B (specB k q z y) ![a 0,a 1,b] ![t 0,t 1,x]) =
      HB p k q z a t * (rawVertex p (k 3) (!q) b x * prop p (k 3) ![a 1,b] ![t 1,x] 0 1) := by
    rw [Fintype.sum_bool,z',z']
    simp [HB,rhsB,rawVertex,prop,Dline,Window.Split.direct]
    ring
  simp_rw [rawB,e,integral_const_mul,Fintype.sum_bool,lineAt,rawIntegral,mul_add]

def HE (p : Model) (k : Mom) (q : Bool) (s d : Bool) (a : Signs 2) (t : Times 2) :=
  2 * ins p (.neutral s (k 0) (k 1)) (a 0) (t 0) *
    ins p (.mixing q d) (a 1) (t 1) *
    Window.external (k 0) (!s) (a 0) (t 0) *
    Window.external (k 1) (!s) (a 0) (t 0) *
    Window.external (k 2) d (a 1) (t 1) * prop p (k 2) a t 0 1

def rawE (p : Model) (B₀ : ℂ) (k : Mom) (q : Bool) (s d : Bool) (a : Signs 2) (t : Times 2) (w : Cutoffs) :=
  ∑ b : Bool, ∫ x, ∑ y : Bool, wickAt p B₀ E (specE k q s d y) ![a 0,a 1,b] ![t 0,t 1,x] ∂window w

include h hs in
theorem reduceE (hk : 0<mag (k 2)) (s d : Bool) (a : Signs 2) (t : Times 2) (w : Cutoffs) :
    rawE p (f 0) k q s d a t w = HE p k q s d a t * lineAt w p (k 3) (!q) (a 0) (t 0) := by
  have z' (y b : Bool) (x : ℝ) : wickAt p (f 0) E (specE k q s d y)
      ![a 0,a 1,b] ![t 0,t 1,x] = rhsE p k q s d y ![a 0,a 1,b] ![t 0,t 1,x] :=
    (diagramE h w k q s d y ⟨hk,hs⟩).each (Equiv.refl _) ![a 0,a 1,b] ![t 0,t 1,x]
  have e (b : Bool) (x : ℝ) :
      (∑ y : Bool, wickAt p (f 0) E (specE k q s d y) ![a 0,a 1,b] ![t 0,t 1,x]) =
      HE p k q s d a t * (rawVertex p (k 3) (!q) b x * prop p (k 3) ![a 0,b] ![t 0,x] 0 1) := by
    rw [Fintype.sum_bool,z',z']
    simp [HE,rhsE,rawVertex,prop,Dline]
    ring
  simp_rw [rawE,e,integral_const_mul,Fintype.sum_bool,lineAt,rawIntegral,mul_add]
end MWZ.Attach
