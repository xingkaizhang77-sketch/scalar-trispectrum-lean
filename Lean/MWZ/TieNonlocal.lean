module
public import MWZ.TieSimultaneous
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! The final powers cancel in the sign sum. The two nonlocal phases use the same residual damping as the ordered calculation. -/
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
include hl eq hz hp in
lemma current_limit :
    Tendsto (fun x => current p hl eq q i (frame (-1) x).b) pos0
      (𝓝 (sumAt (index p.m i) (out p l q))) := by
  have v (a : Bool) := (earlier_future p hl eq q a hz hp i).comp
    (Mean.towards (by norm_num : (-1:ℝ)<0))
  have t := (v true).add (v false)
  simp only [Common.arm,Pi.sub_apply,Flux.neg] at t
  rw [show ∀ x y z : ℂ, x - z + (y - -z) = x+y by intros;abel] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<x from ⟨by norm_num,hx⟩)]
  simp only [Function.comp_apply,mul_neg_one,restrictTo,current,sumAt]

include hl hd in
lemma last_limit (hk : 0<mag k) (small : δ≤1) :
    Tendsto (fun x => latter p q i (frame (-1) x).b δ k l) pos0
      (𝓝 (Switch.arm p k l q i δ)) := by
  have v := tendsto_finsetSum Finset.univ fun z _ =>
    Tilt.value_at p hk hl (!q) (!i) hd small (by norm_num : (-1:ℝ)<0) z
  apply v.congr'
  filter_upwards with x
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases z with m|⟨_|_,y⟩ <;>
    simp only [Tilt.osc,Tilt.sumEnd,Bool.not_not,OpenEnd.right,OpenEnd.final,mul_one,Tilt.second]

section Actual
variable {k r s d : ℝ} (hk : 0<k) (kr : k<r) (hs : 0<s) (hd₀ : 0<d)

def pairRead (p : Model) (k r s d x : ℝ) (z : Bool) :=
  limUnder pathFilter (sampleAt (frame (-1) x) p k r s d z)

def paired (p : Model) (k r s d : ℝ) := limUnder pos0 fun x => pairRead p k r s d x true

def damped (p : Model) (K : Mom) (s d : ℝ) :=
  ∑ i : Bool, ∑ q : Bool, (amp s p.m true i * amp s p.m false i) *
    (sumAt (index p.m i) (out p (K 1) q) * Switch.arm p (K 2) (K 3) (!q) i d)

include hp hk kr hs hd₀ in
theorem pairs_end (small : d≤1) :
    Tendsto (fun x => pairRead p k r s d x true) pos0
      (𝓝 (damped p (Geometry.quad k r 0) s d)) := by
  have ne := well
  obtain ⟨a,b,c,f,g⟩ := shape hk kr
  have t := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun q _ =>
    ((current_limit p hp a b c q i).mul (last_limit p g (!q) i hd₀ f small)).const_mul
      (amp s p.m true i * amp s p.m false i)
  apply t.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  have h : -1 ≤ (frame (-1) x).b := by
    rw [frame,dite_eq_left (show (-1:ℝ)<0 ∧ 0<x from ⟨by norm_num,hx.1⟩)]
    exact neg_le_neg hx.2.le
  have r' := joint (frame (-1) x) h p hp hk kr hs hd₀
  rw [nhds_prod_eq] at r'
  have e := r'.snd
  exact e.limUnder_eq.symm

include hp hk kr hs in
theorem equals_a24 (ha : p.α≠0) :
    Tendsto (paired p k r s) pos0 (𝓝 (a24 p.α p.Λ p.c p.l p.m k r s : ℂ)) := by
  obtain ⟨l,_,_,_,n,d,f,a,b⟩ := quad hk (hk.trans kr)
  let K := Geometry.quad k r 0
  have m := Moving.both p (K 1) (K 3) l n ha hs
  dsimp only [K] at m
  rw [a,b] at m
  rw [← m]
  have t := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun q _ =>
    ((Switch.arm_limit p n d f (!q) i).const_mul
      (sumAt (index p.m i) (out p (K 1) q))).const_mul (amp s p.m true i * amp s p.m false i)
  apply t.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  exact (pairs_end p hp hk kr hs he.1 he.2.le).limUnder_eq.symm
end Actual


end MWZ.Tie

