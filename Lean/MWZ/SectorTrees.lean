module
public import MWZ.SectorLines
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Absolute convergence on the entire past orthant, without dropping any time ordering. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Sector
open MWZ.LogPlane MWZ.Window

theorem two (w : Cutoffs) (a b : Bool) {s m : ℝ} {F G : SourceFn}
    (hF : Cost w.b F (amp s m))
    (hG : Cost w.b G (amp s m)) :
    ∀ᶠ θ : ℝ in 𝓝 0, Limit (n:=2) w θ (fun {_} g y => twoBody g a b s m F G (y 0) (y 1)) := by
  filter_upwards [hF.bound a,hG.bound b] with θ ha hb
  obtain ⟨A,nA,uA⟩ := ha
  obtain ⟨B,nB,uB⟩ := hb
  apply lift (C:=A*B) _ _ _ _ _ (by positivity)
  · intro u hu i y hy
    apply (est2 (path u θ i) a b s m F G (y 0) (y 1)).trans
    gcongr <;> first
      | unfold charge; positivity
      | exact uA u hu i _ (hy 0 (mem_univ _))
      | exact uB u hu i _ (hy 1 (mem_univ _))
  · intro u g
    exact two_reg g a b s m F G 0 1
  · intro i y
    exact double w θ i a b s m F G (y 0) (y 1)

theorem three (w : Cutoffs) (a b c : Bool) {s m r : ℝ} {F G J : SourceFn}
    (hF : Cost w.b F (amp s m))
    (hG : Cost w.b G (fun z => amp s m z * amp r m z))
    (hJ : Cost w.b J (amp r m)) :
    ∀ᶠ θ : ℝ in 𝓝 0, Limit (n:=3) w θ (fun {_} g y => threeBody g a b c s m r F G J y) := by
  filter_upwards [hF.bound a,hG.bound b,hJ.bound c] with θ ha hb hc
  obtain ⟨A,nA,uA⟩ := ha
  obtain ⟨B,nB,uB⟩ := hb
  obtain ⟨D,nD,uD⟩ := hc
  apply lift (C:=A*B*D) _ _ _ _ _ (by positivity)
  · intro u hu i y hy
    apply (est3 (path u θ i) a b c s m r F G J y).trans
    gcongr <;> first
      | unfold charge; positivity
      | exact uA u hu i _ (hy 0 (mem_univ _))
      | exact uB u hu i _ (hy 1 (mem_univ _))
      | exact uD u hu i _ (hy 2 (mem_univ _))
  · intro u g
    exact ((node_reg g a F 0).mul (two_reg g b c r m G J 1 2)).mul (bond_reg g a b s m 0 1)
  · intro i y
    exact ((single w θ i a F (y 0)).mul (double w θ i b c r m G J (y 1) (y 2))).mul
      (line w θ i a b s m (y 0) (y 1))

theorem four (w : Cutoffs) (a b c d : Bool) {s m k r : ℝ} {F G J K : SourceFn}
    (hF : Cost w.b F (fun z => amp s m z * amp k m z))
    (hG : Cost w.b G (fun z => amp s m z * amp r m z))
    (hJ : Cost w.b J (amp k m))
    (hK : Cost w.b K (amp r m)) :
    ∀ᶠ θ : ℝ in 𝓝 0, Limit (n:=4) w θ (fun {_} g y => fourBody g a b c d s m k r F G J K y) := by
  filter_upwards [hF.bound a,hG.bound b,hJ.bound c,hK.bound d] with θ ha hb hc hd
  obtain ⟨A,nA,uA⟩ := ha
  obtain ⟨B,nB,uB⟩ := hb
  obtain ⟨D,nD,uD⟩ := hc
  obtain ⟨E,nE,uE⟩ := hd
  apply lift (C:=A*B*D*E) _ _ _ _ _ (by positivity)
  · intro u hu i y hy
    apply (est4 (path u θ i) a b c d s m k r F G J K y).trans
    gcongr <;> first
      | unfold charge; positivity
      | exact uA u hu i _ (hy 0 (mem_univ _))
      | exact uB u hu i _ (hy 1 (mem_univ _))
      | exact uD u hu i _ (hy 2 (mem_univ _))
      | exact uE u hu i _ (hy 3 (mem_univ _))
  · intro u g
    exact ((two_reg g a c k m F J 0 2).mul (two_reg g b d r m G K 1 3)).mul (bond_reg g a b s m 0 1)
  · intro i y
    exact ((double w θ i a c k m F J (y 0) (y 2)).mul (double w θ i b d r m G K (y 1) (y 3))).mul
      (line w θ i a b s m (y 0) (y 1))

end MWZ.Sector
