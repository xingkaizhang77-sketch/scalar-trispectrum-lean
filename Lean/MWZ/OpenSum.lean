module
public import MWZ.OpenRight
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The full contribution with a mixing on the earlier side. The product and ordered pieces use the same initial and final surfaces. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

section
variable (W : Cutoffs) (hb : -1 ≤ W.b) (p : Model) {k l : Vec} (hl : 0<mag l)
  (eq : mag k = mag l) (q a₀ : Bool) (v : ℝ) (hz : k+l=0) (hp : 0<p.l) (u : Bool)

def allMix (W : Cutoffs) (k l : Vec) (e : ℝ) (q : Bool) (a : Bool) (v : ℝ) :=
  let f := fun i j y => Rate.moment W e true (Split.mixed p i j q y) 0 a v
  f k l true + f k l false + (f l k true + f l k false)

include hl eq hz hp hb in
lemma to_block :
    Tendsto (fun d : ℝ × ℝ => allMix p (Sector.clip W d.2) k l d.1 q a₀ (index p.m u))
      scan (𝓝 (mixedBlock p hl eq q W.b a₀ (index p.m u))) := by
  apply cascade (all_four p hl eq q a₀ hz hp u (fixed hb))
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  have L (y : Bool) := sample_past p hl eq q y a₀ (index p.m u) W he.1 he.2.le
  have R (y : Bool) := sample_past p (eq.symm ▸ hl) eq.symm q y a₀ (index p.m u) W he.1 he.2.le
  exact ((L true).add (L false)).add ((R true).add (R false))

include hz hp hb in
lemma weighted :
    Tendsto (fun d : ℝ × ℝ => ∑ z : Bool × Bool,
      Rate.left (Sector.clip W d.2) p d.1 u true k l q (.inr z))
      scan (𝓝 (Join.packet p u (mixedBlock p hl eq q W.b))) := by
  have h := tendsto_finsetSum Finset.univ (fun a _ =>
    (to_block W hb p hl eq q (!a) hz hp u).const_mul (amp 1 p.m a u * amp 1 p.m (!a) (!u)))
  apply h.congr'
  filter_upwards with d
  simp only [allMix,Rate.left,Tilt.sumEnd,Join.packet,Fintype.sum_prod_type,
    Fintype.sum_bool,Bool.not_not,Bool.not_true,Bool.not_false,mul_add]
  ac_rfl

end
variable (W : Cutoffs) (hb : -1 ≤ W.b) (p : Model) (hp : 0<p.l)
variable (K : Mom) (hl : 0<mag (K 1)) (eq : mag (K 0) = mag (K 1))
  (hz : K 0+K 1=0) (hm : 0<mag (K 2)) (hn : 0<mag (K 3)) {δ : ℝ} (hδ : 0<δ)

def mixedSum (W : Cutoffs) (K : Mom) (e δ : ℝ) :=
  (∑ q : Bool, ∑ u : Bool, (∑ z : Bool × Bool, Rate.left W p e u true (K 0) (K 1) q (.inr z)) *
    Switch.fold W p (e+δ) (K 2) (K 3) (!q) (!u)) +
  ∑ q : Bool, ∑ z : Order.Tag, Tilt.sumEnd p q (K 2) (K 3)
    (fun _ G j => pairTime p q W (K 0) (K 1) e δ G j) z

def mixedLimit (b δ : ℝ) :=
  (∑ q : Bool, ∑ u : Bool, Join.packet p u (mixedBlock p hl eq q b) *
    latter p (!q) (!u) b δ (K 2) (K 3)) +
  ∑ q : Bool, ∑ z : Order.Tag, Tilt.sumEnd p q (K 2) (K 3)
    (fun _ G j => pairEnd p hl eq q b δ G j) z

include hz hp hm hn hδ hb in
theorem mixed_sum :
    Tendsto (fun d : ℝ × ℝ => mixedSum p (Sector.clip W d.2) K d.1 δ)
      scan (𝓝 (mixedLimit p K hl eq W.b δ)) := by
  unfold mixedSum mixedLimit
  apply Tendsto.add
  · exact tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun i _ =>
      (weighted W hb p hl eq q hz hp i).mul (latter_limit W hδ p hm hn (!q) (!i))
  apply tendsto_finsetSum
  intro q _
  apply tendsto_finsetSum
  intro z _
  rcases z with m|⟨_|_,y⟩ <;> simp only [Tilt.sumEnd]
  · exact pair_order_all W hb (fun X => direct_reg X p _ _ _ _) (direct_growth p hn hm _ _)
      0 hδ p hl eq q
  · exact pair_order_all W hb (fun X => mix_reg X p _ _ hn _ _) (mixed_growth p hn hm _ _)
      0 hδ p hl eq q
  exact pair_order_all W hb (fun X => mix_reg X p _ _ hm _ _) (mixed_growth p hm hn _ _)
      0 hδ p hl eq q
end MWZ.OpenEnd
