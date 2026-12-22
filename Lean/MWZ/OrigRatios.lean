module
public import MWZ.OrigPlain
public import Clock.Leading

/-! Original hard-end ratios, without input of the two printed weights.
The constant background and common coupling are stripped from BOTH
integrals, including at c = 0. The only division is by a nonzero
derivative integral. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge
variable {r m : ℝ}

def singleDirect (b : Cutoffs) (U : Leg) (l m : ℝ) :=
  ∫ x in b.a..b.b, measureVertex (direct (-U.k^2) (lightMode U)
    (lightMode U) (softLeg (Δ m) (ix l))) x

def directSK (r l m : ℝ) (b : Cutoffs) :=
  (4*(r:ℂ)^6) * (singleDirect b (external r 1 (by norm_num)) l m -
    singleDirect b (external r (-1) (by norm_num)) l m)

lemma read_direct (V : Vacuum r m) (l : ℝ) :
    Reads (directSK r l m) (Bulk.current (Δ m) (ix l) (PairFlux.contact (l+m) r)) := by
  apply reads_window (PairFlux.read_contraction l V)
  intro b _
  have e (U : Leg) : singleDirect b U l m =
      (b.window l m).avg (Bulk.cross U U (-U.k^2)) :=
    intervalIntegral.integral_congr fun _ hx =>
      direct_density U _ (Clock.InIn.negInterval b.ha b.hb hx)
  rw [directSK,e,e]
  rfl

lemma read_hard (V : Vacuum r m) (hm : m ≠ 0) (c l : ℝ) (hl : l ≠ 0) :
    Reads (hard V c l) (factor (Δ m) c l *
      ((l:ℂ)*(3-Δ m-ix l)/(4*Δ m) * PairFlux.contact (l+m) r)) := by
  have j := (CommonLate.read_common_N l V hm 1 (-1/2)).scale (factor (Δ m) c l / (4*l))
  have n := ofReal_ne_zero.mpr hl
  have nz : Δ m ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have eq : factor (Δ m) c l / (4*l) * (N 1 (ix l) (Δ m) (-1/2)*PairFlux.contact (l+m) r) =
      factor (Δ m) c l * ((l:ℂ)*(3-Δ m-ix l)/(4*Δ m) * PairFlux.contact (l+m) r) := by
    unfold N ix
    field_simp
    simp only [I_sq]
    ring
  rw [eq] at j
  apply reads_window j
  intro b h
  rw [hard_eval V hm c l b h]
  simp only [Pi.smul_apply,smul_eq_mul,Bulk.cubic]
  field_simp
  ring

def readValue (f : Cutoffs → ℂ) := abel (observation f)

def exchange (c l m : ℝ) :=
  if hm : m ≠ 0 then
    let V := BD.Schlafli.vacuum (show (0:ℝ) < 1/2 by norm_num) hm
    (-2:ℂ)*readValue (endpoint V c l)/readValue (directSK (1/2) l m)
  else 0

theorem exchange_eq (c l : ℝ) (hl : l ≠ 0) (hm : m ≠ 0) :
    exchange c l m = -2*I*l/Δ m - 2*c*(l:ℂ)^2/(Δ m*(Δ m+ix l)) := by
  let V := BD.Schlafli.vacuum (show (0:ℝ) < 1/2 by norm_num) hm
  have d := abel_eq (read_direct V l).2
  have h := abel_eq (raw_reads V hm c l (read_hard V hm c l hl)).2
  have nz : Δ m ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have nw : Δ m+ix l ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have nd : 3-Δ m-ix l ≠ 0 := ne_of_apply_ne Complex.re (by norm_num [Δ,ix])
  have nj := AppendixA.contact_ne (l+m)
  have e (a : ℂ) : Bulk.current (Δ m) (ix l) a = (Δ m+ix l)*(3-Δ m-ix l)*a/2 := by
    unfold Bulk.current move
    ring
  rw [exchange,dite_eq_left hm]
  change (-2:ℂ)*readValue (endpoint V c l)/readValue (directSK (1/2) l m) = _
  rw [readValue,readValue,h,d,e,factor]
  field_simp
  ring

/-- The two interactions are separated by linearity in the coefficient
of the cubic dot vertex. The quadratic source in both integrals is
the same stripped λ times the light velocity. -/
def weights (c l m : ℝ) := (exchange 0 l (-m),exchange c l (-m)-exchange 0 l (-m))

theorem weights_eq (c l : ℝ) (hl : l ≠ 0) (hm : 0 < m) :
    weights c l m = (-2*I*l/Δ (-m),-2*c*(l:ℂ)^2/(Δ (-m)*(Δ (-m)+ix l))) := by
  rw [weights,exchange_eq _ _ hl (neg_ne_zero.mpr hm.ne'),exchange_eq _ _ hl (neg_ne_zero.mpr hm.ne')]
  rw [ofReal_zero]
  congr 1 <;> ring

end MWZ.Original.Bridge
