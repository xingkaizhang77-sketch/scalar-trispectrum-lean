module
public import MWZ.OpenSample
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The two mixing species and both placements of the external legs, with the current branch kept fixed throughout. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable {ι : Type} {l₀ : Filter ι} {E B : ι → ℝ} {b : ℝ}
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)
variable (H : Path l₀ E B b) (o : Bool)

def bundle (k l : Vec) (e b : ℝ) :=
  sample p q true a₀ v k l e b + sample p q false a₀ v k l e b +
    (sample p q true a₀ v l k e b + sample p q false a₀ v l k e b)

def strip4 (b : ℝ) :=
  edge (b:=b) p hl eq q true a₀ v false 0 + edge (b:=b) p hl eq q false a₀ v false 0 +
  (edge (b:=b) p (eq.symm ▸ hl) eq.symm q true a₀ v false 0 +
   edge (b:=b) p (eq.symm ▸ hl) eq.symm q false a₀ v false 0)

lemma strip4_zero : strip4 p hl eq q a₀ v 0 = 0 := by simp [strip4,edge_zero]

def mixedBlock (b : ℝ) : Block :=
  fun a w => (out p l q - Flux.residue p (mag l) q) a w -
    Branch.fixed p l q a w - strip4 p hl eq q a w b

variable (hz : k+l=0) (hp : 0<p.l) (u : Bool)
include hl eq hz hp in
theorem all_four [l₀.IsCountablyGenerated] (P : Path l₀ E B b) :
    Tendsto (fun x => bundle p q a₀ (index p.m u) k l (E x) (B x)) l₀
      (𝓝 (mixedBlock p hl eq q b a₀ (index p.m u))) := by
  let w := index p.m u
  have A := Surface.limit p hl q a₀ eq hz hp u
  have D := Branch.direct_value p q a₀ w l
  have j : Tendsto (fun x => (2 * E x)⁻¹) l₀ atTop := tendsto_inv_nhdsGT_zero.comp P.doubled.shrinks
  have L := sample_diff (E:=E) (B:=B) (l₀:=l₀) (b:=b) p hl eq q
  have R := sample_diff (E:=E) (B:=B) (l₀:=l₀) (b:=b) p (eq.symm ▸ hl) eq.symm q
  have C := ((L true a₀ w P).add (L false a₀ w P)).add ((R true a₀ w P).add (R false a₀ w P))
  apply (((A.sub D).comp j).sub C).congr'
  filter_upwards with x
  simp only [Function.comp_apply,Surface.bare,Branch.sum4,Pi.add_apply,bundle,w]
  ring

include hl eq hz hp in
theorem simultaneous [l₀.IsCountablyGenerated] (h : Tendsto E l₀ pos0) (g : Tendsto B l₀ (𝓝 0)) :
    Tendsto (fun x => bundle p q a₀ (index p.m u) k l (E x) (B x)) l₀
      (𝓝 ((out p l q - Flux.residue p (mag l) q) a₀ (index p.m u) -
        Branch.fixed p l q a₀ (index p.m u))) := by
  simpa only [mixedBlock,strip4_zero,sub_zero] using all_four p hl eq q a₀ hz hp u (joint h g)
end MWZ.OpenEnd
