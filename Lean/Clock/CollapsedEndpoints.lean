module
public import Clock.CommonLate
open Complex Filter
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.AppendixA
open InIn Bulk.SK

/-- The equal hard pair has unit total energy after rescaling. Its direct
integral never vanishes, even for w = 0. -/
theorem contact_ne (w : ℝ) : PairFlux.contact w (1/2) ≠ 0 := by
  have v : sk w*J w ≠ 0 := by
    rw [ne_eq,← normSq_eq_zero,BD.mod_sk,ratio]
    positivity
  intro h
  apply v
  rw [PairFlux.contact,show (1:ℝ)/2+1/2=1 by norm_num,ofReal_one,one_cpow,mul_one] at h
  change -2*I*Complex.sinh (angle w)*J w = 0
  linear_combination I*h

/-- Both unshifted sources enter the ordered hard-line convolution
with a common future cutoff and both placements of the external leg. The uncontracted derivative vertex is still in End.v. -/
def pairGraphs (α c l y : ℝ) : Bulk.Cutoffs → Bulk.Four :=
  if h : α ≠ 0 ∧ y ≠ 0 then
    let D : ℂ := ↑(1-c:ℝ)
    let H := conj (χ α l y)/α
    let V := BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) h.2
    let A := PairFlux.stripped l V.kernel
    fun k => (A PairFlux.direct k, -Bulk.quartic D*H*A PairFlux.contraction k,
      -Bulk.cubic D l*(CommonLate.commonBare l V k + CommonLate.commonBare l V k),
      -Bulk.cubic D l*(CommonLate.commonDerivative l V D H k+CommonLate.commonDerivative l V D H k))
  else 0

theorem readPair (α c l m y : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hy : y^2=m^2) :
    ReadsFour (pairGraphs α c l y)
      (Bulk.scale (PairFlux.contact (l+y) (1/2)) (Paper.rules α c l m y)) := by
  have hn : y ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hy; nlinarith
  have ch : χ α l m = χ α l y := by unfold χ; rw [← ofReal_pow,← ofReal_pow y,hy]
  let d : ℂ := ↑(1-c:ℝ)
  let h := conj (χ α l y)/α
  let V := BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn
  rw [Paper.vertices_match α c l m y]
  simp only [ch,pairGraphs,dite_eq_left (And.intro ha hn)]
  refine ⟨?_,PairFlux.read_C l V d h,CommonLate.read_common_M l V hn d,CommonLate.read_common_N l V hn d h⟩
  simpa only [Bulk.scale,one_mul] using PairFlux.read_direct l V

-- A separate comparison. No printed coefficients are used as graph inputs.
theorem compare_pair (α c l m y : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hy : y^2=m^2) :
    ReadsFour (pairGraphs α c l y)
      (Bulk.scale (PairFlux.contact (l+y) (1/2)) (Paper.printed α c l m y)) := by
  rw [Paper.printed_match _ _ _ _ _ ha hy,← Paper.vertices_match]
  exact readPair _ _ _ _ _ ha hm hy

/-- Divide the two integrated mixing contributions by the direct
contact integral. Only that denominator needs to be nonzero. The
derivative contact term is integrated by the outer SK kernel. -/
def endFromGraphs (α c l m y : ℝ) : End :=
  let a := Paper.readGraphs (pairGraphs α c l y)
  ⟨l+y,(a.1+a.2.2.1+a.2.2.2)/a.1,-Bulk.quartic (↑(1-c:ℝ))*(conj (χ α l m)/α)⟩

theorem end_match (α c l m y : ℝ) (ha : α ≠ 0) (hm : 0 < m) (hy : y^2=m^2) :
    endFromGraphs α c l m y = line α (1-c) l m y := by
  have h := readPair α c l m y ha hm hy
  have hh : Paper.readGraphs (pairGraphs α c l y) =
      Bulk.scale (PairFlux.contact (l+y) (1/2)) (Paper.rules α c l m y) := by
    unfold Paper.readGraphs
    rw [abel_eq h.1.2,abel_eq h.2.1.2,abel_eq h.2.2.1.2,abel_eq h.2.2.2.2]
  simp only [endFromGraphs,hh,Paper.vertices_match α c l m y,Bulk.scale,one_mul,
    line,Bulk.quartic,neg_mul,End.mk.injEq]
  have hne := contact_ne (l+y)
  refine ⟨trivial,?_,trivial⟩
  field_simp

/-- Both signed endpoints are read from the regulated graphs. The
four Wightman products use the same external phases as the reduced sum. -/
def exchangeFromGraphs (α c l m L : ℝ) (X : ℂ) : Reg :=
  BD.exchangeEnds (endFromGraphs α c l m (-m)) (endFromGraphs α c l m m) l m L X

theorem exchangeFromGraphs_eq (α c l m L : ℝ) (X : ℂ) (ha : α ≠ 0) (hm : 0 < m) :
    exchangeFromGraphs α c l m L X = BD.exchangeSK α (1-c) l m L X := by
  rw [exchangeFromGraphs,end_match α c l m (-m) ha hm (neg_sq m),
    end_match α c l m m ha hm rfl,BD.exchangeSK]

end Clock.AppendixA
