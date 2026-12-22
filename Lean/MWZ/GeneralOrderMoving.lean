module
public import MWZ.GeneralOrderAngular
/-! Endpoint-first evaluation of the separate ordered reference. Use the
actual two hard energy sums, without imposing pairwise equality at
nonzero s. Restore the individual hard leg normalizations. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving
open MWZ.Spectrum

open Clock.InIn MWZ.Original.Bridge MWZ.Probe.Geometry

def scaleRatio (K : Mom) :=
  let L := mag (K 0) + mag (K 1)
  let H := mag (K 2) + mag (K 3)
  min L H / max L H

def normalization (K : Mom) :=
  (↑(hardScale (mag (K 0)) (mag (K 1)) * hardScale (mag (K 2)) (mag (K 3))) : ℂ)

def pack (K : Mom) (V : Bool → ℂ) :=
  normalization K / Central.factor (scaleRatio K) * Central.plusConjugate V

def observed (p : Model) (K : Mom) (n : ℕ) : InIn.Reg := fun e r =>
  pack K (fun u => Central.truncated p n u (scaleRatio K) e r)

def evaluated (p : Model) (K : Mom) (n : ℕ) :=
  pack K (fun u => Central.regularValue p n u (scaleRatio K))

lemma at_ratio (p : Model) (n : ℕ) {K : Mom} (hh : 0<scaleRatio K) :
    Evaluates (observed p K n) (evaluated p K n) := by
  have h (u : Bool) := Central.evaluate p n u hh
  have y := ((h true).add (h true).bar).add ((h false).add (h false).bar)
  unfold observed
  simp only [evaluated,pack,Central.plusConjugate,Fintype.sum_bool]
  exact y.scale _

lemma reference_ratio {K : Mom}
    (a : mag (K 0)=mag (K 1)) (b : mag (K 2)=mag (K 3)) :
    scaleRatio K = Central.ratio K := by
  unfold scaleRatio Central.ratio Central.low Central.high sortedMom flipAt
  dsimp only
  rw [a,b]
  by_cases h : mag (K 3)+mag (K 3) < mag (K 1)+mag (K 1)
  · rw [min_eq_right h.le,max_eq_left h.le,decide_eq_true h]
    change (mag (K 3)+mag (K 3)) / (mag (K 1)+mag (K 1)) = mag (K 3)/mag (K 1)
    rw [← two_mul,← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]
  · rw [min_eq_left (not_lt.mp h),max_eq_right (not_lt.mp h),decide_eq_false h]
    simp only [Bool.false_eq_true,ite_false,← two_mul]
    exact mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)

lemma reference_normalization {K : Mom}
    (a : mag (K 0)=mag (K 1)) (b : mag (K 2)=mag (K 3)) :
    normalization K = Central.units (Central.low K) (Central.high K) := by
  rw [Central.units_order,normalization,a,b]
  rfl

lemma hard_limit {K : ℝ} {i j : ℝ → Vec} {x : Vec} (hk : 0<K) (hx : mag x=K)
    (a : Tendsto (fun s => mag (i s)) pos0 (𝓝 K))
    (b : Tendsto (fun s => mag (j s)) pos0 (𝓝 K)) :
    Tendsto (fun s => hardScale (mag (i s)) (mag (j s))) pos0 (𝓝 (hardScale K K)) := by
  have hp := add_pos hk hk
  have u : Tendsto (fun s => extNorm (mag (i s))) pos0 (𝓝 (extNorm K)) := by
    rw [←hx] at hk a ⊢
    exact ext_limit hk a
  have v : Tendsto (fun s => extNorm (mag (j s))) pos0 (𝓝 (extNorm K)) := by
    rw [←hx] at hk b ⊢
    exact ext_limit hk b
  exact ((continuous_re.continuousAt.tendsto.comp u).mul (continuous_re.continuousAt.tendsto.comp v)).mul (((a.add b).pow 3).div
    ((a.add b).rpow_const (p:=(3/2:ℝ)) (.inr (by norm_num)))
      (Real.rpow_pos_of_pos hp _).ne')

variable (p : Model) {X : ℝ → Mom} {k l : ℝ}
  (hk : 0<k) (hl : 0<l) (g : General.Path k l X)
include hk hl g

lemma path_data :
    Tendsto (fun s => scaleRatio (X s)) pos0 (𝓝 (Central.ratio (quad k l 0))) ∧
    Tendsto (fun s => normalization (X s)) pos0
      (𝓝 (Central.units (Central.low (quad k l 0)) (Central.high (quad k l 0)))) := by
  obtain ⟨_,H⟩ := realizable hk hl
  let K := quad k l 0
  have h : mag (K 0)=k ∧ mag (K 1)=k ∧ mag (K 2)=l ∧ mag (K 3)=l :=
    lengths hk hl (left_mem_Icc.mpr (lt_min hk hl).le)
  obtain ⟨i,j,r,z⟩ := h
  obtain ⟨u,v,w,t⟩ := g.arms
  rw [← reference_ratio H.pairs.1 H.pairs.2,← reference_normalization H.pairs.1 H.pairs.2]
  constructor
  · have h : scaleRatio K = min (k+k) (l+l) / max (k+k) (l+l) := by
      simp only [scaleRatio,i,j,r,z]
    rw [h]
    exact (g.left.min g.right).div (g.left.max g.right)
      (lt_of_lt_of_le (add_pos hk hk) (le_max_left _ _)).ne'
  · have h : normalization K = (↑(hardScale k k*hardScale l l) : ℂ) := by
      rw [normalization,i,j,r,z]
    rw [h]
    exact continuous_ofReal.continuousAt.tendsto.comp
      ((hard_limit hk i u v).mul (hard_limit hl r w t))

structure MovingReference (p : Model) (X : ℝ → Mom) (K : Mom) : Prop where
  reference : ∀ n, observed p K n = Central.orderedPart p K n
  released : ∀ᶠ s in pos0, 0 < scaleRatio (X s) ∧ scaleRatio (X s) ≤ 1 ∧
    ∀ n, Evaluates (observed p (X s) n) (evaluated p (X s) n) ∧
      ∀ u, Central.RatioRead p n u (scaleRatio (X s))
        (Central.regularValue p n u (scaleRatio (X s)))
  soft : ∀ n, Tendsto (fun s => SK.abel (observed p (X s) n)) pos0 (𝓝 (Central.tailValue p K n))

theorem moving : MovingReference p X (quad k l 0) := by
  obtain ⟨_,H⟩ := realizable hk hl
  let K := quad k l 0
  have hr : 0 < Central.ratio K := (Central.sorted H).1
  obtain ⟨d,b⟩ := path_data hk hl g
  have h := d.eventually (lt_mem_nhds hr)
  refine ⟨?_,?_,?_⟩
  · intro n
    funext e r
    simp only [observed,pack,Central.orderedPart,Central.pack,reference_ratio H.pairs.1 H.pairs.2,
      reference_normalization H.pairs.1 H.pairs.2]
  · filter_upwards [h,g.left.eventually (lt_mem_nhds (add_pos hk hk))] with s e a
    refine ⟨e,?_,fun n => ⟨at_ratio p n e,fun u => Central.exact_ratio p n u e⟩⟩
    exact (div_le_one (lt_of_lt_of_le a (le_max_left _ _))).mpr (min_le_max)
  · intro n
    have r (u : Bool) :
        Tendsto (fun s => Central.regularValue p n u (scaleRatio (X s))) pos0
          (𝓝 (Central.regularValue p n u (Central.ratio K))) :=
      ((regular_cont p n u).continuousAt (isOpen_Ioi.mem_nhds hr)).tendsto.comp d
    have f := b.div (continuous_ofReal.continuousAt.tendsto.comp
      (d.rpow_const (p:=(3/2:ℝ)) (.inr (by norm_num)))) (Central.factor_ne hr)
    have v : Tendsto (fun s => evaluated p (X s) n) pos0 (𝓝 (Central.tailValue p K n)) :=
      f.mul (tendsto_finsetSum _ fun u _ => (r u).add (r u).star)
    exact v.congr' (h.mono fun _ e => (SK.abel_eq (at_ratio p n e)).symm)

end MWZ.GeneralOrder
