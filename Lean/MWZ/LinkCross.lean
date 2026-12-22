module
public import MWZ.LinkLedger
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
variable {M : Model} {g : Action.Grad} {pot f v₀ : Wave}
def mixPerm : Equiv.Perm (Fin 4) := Equiv.swap 2 3

lemma relabelMix (μ : Measure ℝ) [IsFiniteMeasure μ] (F : KernelF 4) :
    Window.sk μ (fun a t => F (a ∘ mixPerm) (t ∘ mixPerm)) = Window.sk μ F := by
  unfold Window.sk
  have e : ∀ a : Signs 4, (∫ t, F (a ∘ mixPerm) (t ∘ mixPerm) ∂base μ 4) =
      ∫ t, F (a ∘ mixPerm) t ∂base μ 4 := fun a => reorder μ mixPerm (F (a ∘ mixPerm))
  simp_rw [e]
  exact Equiv.sum_comp (mixPerm.symm.arrowCongr (Equiv.refl Bool)) (fun a => ∫ t, F a t ∂base μ 4)

lemma splitC (M : Model) (i j k l : Vec) (q x y : Bool) (a : Signs 4) (t : Times 4) :
    rhsC M (mom i j k l) q x y true a t =
      rhsC M (mom i j k l) q x y false a t +
      rhsC M (mom i l k j) (!q) y x false (a ∘ mixPerm) (t ∘ mixPerm) := by
  simp only [rhsC,mom,prop,Dline,Function.comp_apply,Bool.not_not,
    show mixPerm 0 = 0 by decide +kernel,show mixPerm 1 = 1 by decide +kernel,
    show mixPerm 2 = 3 by decide +kernel,show mixPerm 3 = 2 by decide +kernel,
    Bool.false_eq_true,ite_true,ite_false]
  ring

theorem bothC (h : EOM M g pot f v₀) (w : Cutoffs) (i j k l : Vec)
    (hj : 0 < mag j) (hl : 0 < mag l) (hij : 0 < mag (i+j)) (hil : 0 < mag (i+l))
    (q x y : Bool) :
    (Pick.c x y true).start w M (f 0) (mom i j k l) q =
    (Pick.c x y false).start w M (f 0) (mom i j k l) q +
    (Pick.c y x false).start w M (f 0) (mom i l k j) (!q) := by
  have u := diagramC h w (mom i j k l) q x y true ⟨hij,hj,hl,fun _ => hil⟩
  have v := diagramC h w (mom i j k l) q x y false ⟨hij,hj,hl,by simp⟩
  have r := diagramC h w (mom i l k j) (!q) y x false ⟨hil,hl,hj,by simp⟩
  rw [Pick.start,Pick.start,Pick.start,u.equality,v.equality,r.equality,
    ← relabelMix (window w) (rhsC M (mom i l k j) (!q) y x false)]
  unfold Window.sk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  let d := fun t => rhsC M (mom i l k j) (!q) y x false (a ∘ mixPerm) (t ∘ mixPerm)
  have hd : d = rhsC M (mom i j k l) q x y true a - rhsC M (mom i j k l) q x y false a := by
    funext t
    rw [Pi.sub_apply,splitC,add_sub_cancel_left]
  have idd : Integrable d (base (window w) 4) := hd.symm ▸ ((u.terms a).sub (v.terms a))
  rw [← integral_add (v.terms a) idd]
  exact integral_congr_ae (Eventually.of_forall fun t => splitC M i j k l q x y a t)

def twoC (w : Cutoffs) (M : Model) (B : ℂ) (q : Bool) (i j k l : Vec) :=
  ∑ z : Bool × Bool, (Pick.c z.1 z.2 true).start w M B (mom i j k l) q

lemma crossedC (h : EOM M g pot f v₀) (w : Cutoffs) (i j k l : Vec)
    (hj : 0 < mag j) (hl : 0 < mag l) (hij : 0 < mag (i+j)) (hil : 0 < mag (i+l))
    (q : Bool) :
    twoC w M (f 0) q i j k l =
      startC w M (f 0) q i j k l + startC w M (f 0) (!q) i l k j := by
  simp only [twoC,bothC h w i j k l hj hl hij hil,Finset.sum_add_distrib,startC]
  exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.prodComm Bool Bool)
    (fun z => (Pick.c z.1 z.2 false).start w M (f 0) (mom i l k j) (!q)))
end MWZ.Link
