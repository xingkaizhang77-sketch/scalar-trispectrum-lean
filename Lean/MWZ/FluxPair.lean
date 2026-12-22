module
public import MWZ.FluxRight
/-! The reverse orientation yields the conjugate. -/
open Complex Clock Clock.Bulk Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.Local MWZ.FiniteCollapsed
variable (p : Model) {i j : Vec} {k : ℝ}

lemma size_flip (hk : 0 < k) (w : ℝ) :
    size k (-w) = conj (size k w) := by
  have a : (2*(k:ℂ)).arg ≠ Real.pi :=
    slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (.inl (by simp [hk])))
  unfold Moving.size
  rw [show -s (-w) = conj (-s w) by simp [s,ix,map_ofNat],cpow_conj _ _ a]
  simp [extNorm,map_ofNat]

lemma out_flip (hj : 0 < mag j) (v : ℝ) (b : Bool) :
    out p j false (!b) (-v) = conj (out p j true b v) := by
  have hb : Moving.phase (!b) = conj (Moving.phase b) := by cases b <;> simp [Moving.phase,MWZ.sign]
  let E := Split.endpoint p true v
  have z : (Ray.reflected E).answer (Moving.phase (!b)) = conj (E.answer (Moving.phase b)) := by
    apply unique_value (Ray.evaluate _ (iphase (!b)))
    apply (Ray.evaluate E (iphase b)).bar.congr
    intro e r hr hs
    rw [hb]
    exact (Ray.raw_reflected e E (iphase b) hr hs).symm
  rw [out,Ray.reverse_end]
  change Moving.phase (!b) * size (mag j) (-E.w) * (Ray.reflected E).answer _ = _
  rw [size_flip hj,z,hb,out,map_mul,map_mul]

lemma y_flip (hj : 0 < mag j) (v : ℝ) :
    sumAt (-v) (out p j false) = conj (sumAt v (out p j true)) := by
  have a := out_flip p hj v false
  have b := out_flip p hj v true
  simp only [Bool.not_false,Bool.not_true] at a b
  rw [sumAt,sumAt,a,b,map_add,add_comm]

lemma final_flip (hk : 0 < k) (v : ℝ) :
    final p k true (-v) = conj (final p k false v) := by
  have b : -(3/2:ℂ)+ix (chem p true - -v) = conj (-(3/2:ℂ)+ix (chem p false - v)) := by
    simp [chem,Split.freq,ix,map_ofNat]
    ring
  rw [final,final,b,cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hk.le];exact Real.pi_ne_zero.symm)]
  simp [signed,extNorm,map_ofNat,ix]

lemma flip (hk : 0 < k) (v : ℝ) :
    residue p k true true (-v) = -conj (residue p k false true v) := by
  simp [residue,spread,pinch,Moving.phase,MWZ.sign,final_flip p hk,Δ,ix,multiplier,map_ofNat]

theorem reverse (hi : 0 < mag i) (hj : 0 < mag j) (u : Bool) :
    one p.m (!u) (residue p (mag i) true) (out p j false) = conj (amplitude p i j u) := by
  rw [amplitude,join,join,index_not,flip p hi,y_flip p hj (-index p.m u)]
  simp [map_ofNat]
  ring

def total (i j : Vec) :=
  ∑ q : Bool, products p.m (residue p (mag i) q) (out p j (!q)) false

theorem pair (hi : 0 < mag i) (hj : 0 < mag j) :
    total p i j = ∑ u : Bool, (amplitude p i j u + conj (amplitude p i j u)) := by
  have a := reverse p hi hj true
  have b := reverse p hi hj false
  rw [total,Fintype.sum_bool]
  simp only [Bool.not_true,Bool.not_false] at a b ⊢
  change (∑ u : Bool, one _ u _ _) + (∑ u : Bool, one _ u _ _) = _
  simp only [Fintype.sum_bool,a,b]
  unfold amplitude
  ring
end MWZ.Flux
