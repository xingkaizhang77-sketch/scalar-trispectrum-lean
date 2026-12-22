module
public import MWZ.AttachE
/-! Separate the two Wick paths by comparing the full contraction
with the contraction in which only the first line is allowed. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External MWZ.Spectrum
variable {p : Model} {K : Mom} {g : Action.Grad} {pot f u₀ : Wave} {P : Bool → Wave}
    {r t u v : ℝ} (h : EOM p g pot f u₀) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
    (hk : 0<mag (K 0+K 1)) (hj : 0<mag (K 1)) (hi : 0<mag (K 0))

def rawOne (p : Model) (B₀ : ℂ) (K : Mom) (j : Bool) (a : Signs 3) (t : Times 3) (w : Cutoffs) :=
  ∑ b : Bool, ∫ x, ∑ y : Bool, wickAt p B₀ C (specC K true j y false)
    ![a 0,a 1,a 2,b] ![t 0,t 1,t 2,x] ∂window w

def onePath (p : Model) (B₀ : ℂ) (K : Mom) (v : ℝ) (j : Bool) (a : Signs 3) (t : Times 3) :=
  Triad.read v (extract p (fun k => rawOne p B₀ (Attach.route K k) j a t)
    (fun _ => leftC p K true j a t * initial p (a 1) (t 1)))

def otherPath (p : Model) (B₀ : ℂ) (K : Mom) (v : ℝ) (j : Bool) (a : Signs 3) (t : Times 3) :=
  Triad.read v (extract p (fun k => rawC p B₀ (Attach.route K k) true j a t)
    (background p K j a t)) - onePath p B₀ K v j a t

include h hk hj
lemma single (hs : 0<mag (K 3)) (j : Bool) (a : Signs 3) (t : Times 3) (w : Cutoffs) :
    rawOne p (f 0) K j a t w = leftC p K true j a t * lineAt w p (K 3) false (a 1) (t 1) := by
  have z (y b : Bool) (x : ℝ) : wickAt p (f 0) C (specC K true j y false)
      ![a 0,a 1,a 2,b] ![t 0,t 1,t 2,x] = rhsC p K true j y false ![a 0,a 1,a 2,b] ![t 0,t 1,t 2,x] :=
    (diagramC h w K true j y false ⟨hk,hj,hs,by simp⟩).each
      (Equiv.refl _) ![a 0,a 1,a 2,b] ![t 0,t 1,t 2,x]
  have e (b : Bool) (x : ℝ) :
      (∑ y : Bool, wickAt p (f 0) C (specC K true j y false) ![a 0,a 1,a 2,b] ![t 0,t 1,t 2,x]) =
      leftC p K true j a t * (rawVertex p (K 3) false b x * prop p (K 3) ![a 1,b] ![t 1,x] 0 1) := by
    rw [Fintype.sum_bool,z,z]
    simp [leftC,HC,rhsC,rawVertex,prop,Dline]
    ring
  simp_rw [rawOne,e,integral_const_mul,Fintype.sum_bool,lineAt,rawIntegral,mul_add]

include hp ha hv
lemma split1 (j : Bool) (a : Signs 3) (t : Times 3) (ht : t 1<0) :
    onePath p (f 0) K v j a t = leftC p K true j a t * wave p v (t 1) := by
  apply Tendsto.limUnder_eq
  refine simple hp ha hv ht _ _ ?_
  intro s hs w
  exact single h (K := Attach.route K s) hk hj (by change 0<mag (Triad.ray s);rwa [Triad.radial hs]) j a t w

include hi in
lemma split2 (j : Bool) (a : Signs 3) (t : Times 3) (ht : ∀ i, t i<0) :
    otherPath p (f 0) K v j a t =
    rightC p (Attach.route K 0) true j a t * wave p v (t 0) := by
  unfold otherPath Triad.read
  rw [(readC h hp ha hv hk hj hi j a t ht).limUnder_eq,split1 h hp ha hv hk hj j a t (ht 1),
    firstC,add_sub_cancel_left]
end MWZ.Attach
