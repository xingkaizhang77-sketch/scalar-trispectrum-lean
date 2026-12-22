module
public import MWZ.TieEarly
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Compute the products for equal labels without any extra assumptions on the relative magnitudes of the two frequencies. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (W : Cutoffs) (hb : -1 ≤ W.b) (p : Model) (hp : 0<p.l) {k l : Vec}
  (hl : 0<mag l) (eq : mag k=mag l) (hz : k+l=0) (q i : Bool)
  {δ : ℝ} (hd : 0<δ)
variable {m n : Vec} (hm : 0<mag m) (hn : 0<mag n)

include hl eq hm hn hd in
lemma change_product :
    Rate.MatchesRate W (fun d X z => early X p k l q i d z *
      Switch.fold X p (d+δ) m n (!q) i) := by
  simp only [Switch.fold,Finset.mul_sum]
  apply Rate.sums
  intro t
  rcases t with x|⟨_|_,y⟩
  · exact test_change W p hl eq q i hd (fun X => direct_reg X p _ _ _ _)
      (direct_growth p hn hm _ _) 0 _
  · exact test_change W p hl eq q i hd (fun X => mix_reg X p _ _ hn _ _)
      (mixed_growth p hn hm _ _) 0 _
  exact test_change W p hl eq q i hd (fun X => mix_reg X p _ _ hm _ _)
      (mixed_growth p hm hn _ _) 0 _

include hl eq hz hp hb hm hn hd in
lemma product :
    Tendsto (fun t : ℝ × ℝ =>
      Switch.fold (Sector.clip W t.2) p t.1 k l q i *
      Switch.fold (Sector.clip W t.2) p (t.1+δ) m n (!q) i)
      scan (𝓝 (current p hl eq q i W.b * latter p (!q) i W.b δ m n)) := by
  obtain ⟨f,a,c⟩ := change_product W p hl eq q i hd hm hn
  have j := (early_lim W hb p hp hl eq hz q i).mul (latter_limit W hd p hm hn (!q) i)
  have v : Tendsto (fun t : ℝ × ℝ =>
      early (Sector.clip W t.2) p k l q i t.1 false * Switch.fold (Sector.clip W t.2) p (t.1+δ) m n (!q) i -
      early (Sector.clip W t.2) p k l q i t.1 true * Switch.fold (Sector.clip W t.2) p (t.1+δ) m n (!q) i)
      scan (𝓝 0) := Spectrum.cascade a c
  simpa only [early_eq,sub_add_cancel,zero_add] using v.add j

section All
variable (K : Mom) (hl₁ : 0<mag (K 1)) (eq₁ : mag (K 0)=mag (K 1))
  (hz₁ : K 0+K 1=0) (h₂ : 0<mag (K 2)) (h₃ : 0<mag (K 3)) (s : ℝ)
def together (b δ : ℝ) :=
  ∑ i : Bool, ∑ q : Bool, (amp s p.m true i * amp s p.m false i) *
    (current p hl₁ eq₁ q i b * latter p (!q) i b δ (K 2) (K 3))

include hp hb hz₁ h₂ h₃ hd in
theorem products (ord : mag (K 0)+mag (K 1)<mag (K 2)+mag (K 3)) :
    Tendsto (fun d : ℝ × ℝ => Sample.bothSoft (Sector.clip W d.2) p d.1 δ K s)
      scan (𝓝 (together p K hl₁ eq₁ s W.b δ)) := by
  simp only [fold_all _ p K _ _ _ ord,bothEnds,together]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun q _ =>
    (product W hb p hp hl₁ eq₁ hz₁ q i hd h₂ h₃).const_mul _
end All

end MWZ.Tie

