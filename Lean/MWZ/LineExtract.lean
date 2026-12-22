module
public import MWZ.LineRaw
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed MWZ.Spectrum MWZ.Span MWZ.Order
variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f v : Wave} (h : EOM p g pot f v)
  {i j : Vec} {s : ℝ → Vec} {e x : ℝ} (hp : Physical p P)
  (hi : 0<mag i) (hj : 0<mag j) (hs : ∀ k, 0<k → mag (s k) = k) (he : 0<e) (hx : 0<x)

def cube (p : Model) (B : ℂ) (i j : Vec) (s : ℝ → Vec) (e x k : ℝ) := ledger p B i j (s k) e x

def extracted (p : Model) (B : ℂ) (i j : Vec) (s : ℝ → Vec) (e x k : ℝ) :=
  (cube p B i j s e x k - limUnder pos0 (cube p B i j s e x)) / (↑(k^(3/2:ℝ)):ℂ)

lemma vanish_power :
    Tendsto (fun k : ℝ => (↑(k^(3/2:ℝ)):ℂ)) pos0 (𝓝 0) := by
  have c : Continuous (fun k : ℝ => (↑(k^(3/2:ℝ)):ℂ)) := by fun_prop (disch := norm_num)
  simpa [Real.zero_rpow (by norm_num : (3/2:ℝ)≠0)] using c.continuousAt.continuousWithinAt
    (x := 0) (s := Ioi 0) |>.tendsto

lemma vanishes {F : ℝ → ℂ} (l : ℝ) (a : Tendsto F pos0 (𝓝 0)) :
    Tendsto (fun k : ℝ => (k:ℂ)^ix l * F k) pos0 (𝓝 0) := by
  have j := a.norm
  rw [norm_zero] at j
  apply squeeze_zero_norm' _ j
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [norm_mul,amp_unit l hk,one_mul]

include hp hi hj he hx in
lemma vanishing :
    Tendsto (fun k : ℝ => (↑(k^(3/2:ℝ)):ℂ) * posArm p P i j e x k) pos0 (𝓝 0) := by
  have y := vanish_power.mul (soft_sum hp hi hj he hx)
  rw [mul_zero] at y
  have a (b : Bool) : Tendsto (fun k : ℝ => (↑(k^(3/2:ℝ)):ℂ) *
      (channel p k (index p.m b) * Spectrum.right p i j true (index p.m b) e x)) pos0 (𝓝 0) := by
    have z := vanishes (index p.m b) vanish_power
    have u := z.mul_const (pref p * p.c * BD.g p.l p.m (index p.m b) *
      Spectrum.right p i j true (index p.m b) e x)
    rw [zero_mul] at u
    exact u.congr' (.of_forall fun k => by simp only [channel];ring)
  have b := y.add (tendsto_finsetSum Finset.univ fun b _ => a b)
  simp only [Finset.sum_const_zero,zero_add,← Finset.mul_sum,← mul_add,sub_add_cancel] at b
  exact (vanishes p.l b).congr' (.of_forall fun k => by simp only [posArm];ring)

include hp hi hj hs he hx h
lemma value (k : ℝ) (hk : 0<k) :
    cube p (f 0) i j s e x k = baseline p i j e x +
      (↑(k^(3/2:ℝ)):ℂ) * (posArm p P i j e x k + conj (posArm p P i j e x k)) := by
  have d : 0 < mag (s k) := (hs k hk).symm ▸ hk
  rw [cube,exact_split h hp hi hj d he hx,hs k hk]

theorem leading : Tendsto (cube p (f 0) i j s e x) pos0 (𝓝 (baseline p i j e x)) := by
  have a := vanishing hp hi hj he hx
  have b := (a.add (Complex.continuous_conj.continuousAt.tendsto.comp a)).const_add (baseline p i j e x)
  rw [map_zero,zero_add,add_zero] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  simp only [Function.comp_apply,map_mul,conj_ofReal,← mul_add]
  exact (value h hp hi hj hs he hx k hk).symm

lemma extract {k : ℝ} (hk : 0<k) :
    extracted p (f 0) i j s e x k = posArm p P i j e x k + conj (posArm p P i j e x k) := by
  have d := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hk (3/2:ℝ)).ne'
  rw [extracted,(leading h hp hi hj hs he hx).limUnder_eq,value h hp hi hj hs he hx _ hk,
    add_sub_cancel_left,mul_div_cancel_left₀ _ d]
end MWZ.External
