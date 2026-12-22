module
public import MWZ.LineCharge
public import MWZ.WindowSection
/-! Section 6.2 Wick entries, integrated over the time of the soft
mixing first. The two insertions are added inside the integral. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded
variable {p : Model} {j i s : Vec} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
  (hs : 0<mag s) (hj : 0<mag j) (q : Bool)

def route (i j s : Vec) : Mom := fun n => if n=0 then i else if n=1 then j else s

def wickAt {n : ℕ} (p : Model) (B : ℂ) (L : Layout n) (S : Spec n) (a : Signs n) (t : Times n) :=
  entry L (input p B S) id (fun r => ⟨a r⟩) t

def rawT (p : Model) (B : ℂ) (i j s : Vec) (q : Bool) (z : Option Bool)
    (a : Signs 1) (t : Times 1) (w : Cutoffs) :=
  ∑ b : Bool, ∫ x, ∑ y : Bool, wickAt p B T (specT (route i j s) q z y)
    ![a 0,b] ![t 0,x] ∂window w

def rawU (p : Model) (B : ℂ) (i j s : Vec) (q d : Bool)
    (a : Signs 2) (t : Times 2) (w : Cutoffs) :=
  ∑ b : Bool, ∫ x, ∑ y : Bool, wickAt p B U (specU (route i j s) q d y)
    ![a 0,a 1,b] ![t 0,t 1,x] ∂window w

include h hs
theorem reduceT (i : Vec) (z : Option Bool) (a : Signs 1) (t : Times 1) (w : Cutoffs) :
    rawT p (f 0) i j s q z a t w =
      Split.direct p i j q z a t * lineAt w p s (!q) (a 0) (t 0) := by
  have v (y b : Bool) (x : ℝ) : wickAt p (f 0) T (specT (route i j s) q z y)
      ![a 0,b] ![t 0,x] = rhsT p (route i j s) q z y ![a 0,b] ![t 0,x] :=
    (diagramT h w (route i j s) q z y hs).each (Equiv.refl _) ![a 0,b] ![t 0,x]
  have e (b : Bool) (x : ℝ) :
      (∑ y : Bool, wickAt p (f 0) T (specT (route i j s) q z y) ![a 0,b] ![t 0,x]) =
      Split.direct p i j q z a t * (rawVertex p s (!q) b x * prop p s ![a 0,b] ![t 0,x] 0 1) := by
    rw [Fintype.sum_bool,v,v]
    simp [Split.direct,rhsT,route,rawVertex]
    ring
  simp_rw [rawT,e,integral_const_mul,Fintype.sum_bool,lineAt,rawIntegral,mul_add]

include hj in
theorem reduceU (i : Vec) (d : Bool) (a : Signs 2) (t : Times 2) (w : Cutoffs) :
    rawU p (f 0) i j s q d a t w =
      Split.mixed p i j q d a t * lineAt w p s (!q) (a 0) (t 0) := by
  have v (y b : Bool) (x : ℝ) : wickAt p (f 0) U (specU (route i j s) q d y)
      ![a 0,a 1,b] ![t 0,t 1,x] = rhsU p (route i j s) q d y ![a 0,a 1,b] ![t 0,t 1,x] :=
    (diagramU h w (route i j s) q d y ⟨hj,hs⟩).each (Equiv.refl _) ![a 0,a 1,b] ![t 0,t 1,x]
  have e (b : Bool) (x : ℝ) :
      (∑ y : Bool, wickAt p (f 0) U (specU (route i j s) q d y) ![a 0,a 1,b] ![t 0,t 1,x]) =
      Split.mixed p i j q d a t * (rawVertex p s (!q) b x * prop p s ![a 0,b] ![t 0,x] 0 1) := by
    rw [Fintype.sum_bool,v,v]
    simp [Split.mixed,rhsU,route,rawVertex,prop,Dline]
    ring
  simp_rw [rawU,e,integral_const_mul,Fintype.sum_bool,lineAt,rawIntegral,mul_add]
end MWZ.External
