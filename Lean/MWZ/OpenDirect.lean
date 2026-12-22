module
public import MWZ.OpenPole
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The remaining three times seven diagrams in each orientation. Includes the direct ordered terms as well as the products. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

variable (W : Cutoffs) (hb : -1 ≤ W.b) (p : Model)
section
variable {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q : Bool) (hz : k+l=0) (u : Bool)

def directBlock (b : ℝ) (k l : Vec) : Block := fun a v => contactAt v a p q b k l

include hl eq hz hb in
lemma direct_weighted :
    Tendsto (fun d : ℝ × ℝ => ∑ z : Option Bool,
      Rate.left (Sector.clip W d.2) p d.1 u true k l q (.inl z))
      scan (𝓝 (Join.packet p u (directBlock p q W.b k l))) := by
  have h := tendsto_finsetSum Finset.univ (fun a _ =>
    (direct_open (index p.m u) (!a) W hb p hl eq q hz (Moving.ne p (Flux.index_sq u p))).const_mul
      (amp 1 p.m a u * amp 1 p.m (!a) (!u)))
  apply h.congr'
  filter_upwards with d
  simp only [Rate.left,Tilt.sumEnd,Join.packet,Bool.not_not,Finset.mul_sum]
  rw [Finset.sum_comm]
end

variable (K : Mom) (hl : 0<mag (K 1)) (eq : mag (K 0) = mag (K 1))
  (hz : K 0+K 1=0) (hm : 0<mag (K 2)) (hn : 0<mag (K 3)) {δ : ℝ} (hδ : 0<δ)

def directSum (W : Cutoffs) (K : Mom) (e δ : ℝ) :=
  (∑ q : Bool, ∑ u : Bool, (∑ z : Option Bool, Rate.left W p e u true (K 0) (K 1) q (.inl z)) *
    Switch.fold W p (e+δ) (K 2) (K 3) (!q) (!u)) +
  ∑ q : Bool, ∑ z : Order.Tag, Tilt.sumEnd p q (K 2) (K 3)
    (fun _ G j => ∑ x : Option Bool, Order.against W (Tilt.tilt (e+δ) G) j
      (Rate.prior W p e true (K 0) (K 1) q (.inl x))) z

def directLimit (b δ : ℝ) :=
  (∑ q : Bool, ∑ u : Bool, Join.packet p u (directBlock p q b (K 0) (K 1)) *
    latter p (!q) (!u) b δ (K 2) (K 3)) +
  ∑ q : Bool, ∑ z : Order.Tag, Tilt.sumEnd p q (K 2) (K 3)
    (fun _ G j => ∑ x : Option Bool, orderedDirect p b δ (Split.direct p (K 0) (K 1) q x) G j) z

include hl eq hz hm hn hδ hb in
theorem direct_sum :
    Tendsto (fun d : ℝ × ℝ => directSum p (Sector.clip W d.2) K d.1 δ)
      scan (𝓝 (directLimit p K W.b δ)) := by
  unfold directSum directLimit
  apply Tendsto.add
  · exact tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun i _ =>
      (direct_weighted W hb p hl eq q hz i).mul (latter_limit W hδ p hm hn (!q) (!i))
  apply tendsto_finsetSum
  intro q _
  apply tendsto_finsetSum
  intro z _
  have hk : 0<mag (K 0) := eq.symm ▸ hl
  have g (x : Option Bool) := fun X => direct_reg X p (K 0) (K 1) q x
  have t (x : Option Bool) := direct_growth p hl hk q x
  rcases z with m|⟨_|_,y⟩ <;> simp only [Tilt.sumEnd,Rate.prior] <;> apply tendsto_finsetSum <;> intro x _
  · exact direct_order W (g x) (t x) (fun X => direct_reg X p _ _ _ _) (direct_growth p hn hm _ _)
      0 hδ p
  · exact direct_order W (g x) (t x) (fun X => mix_reg X p _ _ hn _ _) (mixed_growth p hn hm _ _)
      0 hδ p
  exact direct_order W (g x) (t x) (fun X => mix_reg X p _ _ hm _ _) (mixed_growth p hm hn _ _)
      0 hδ p
end MWZ.OpenEnd
