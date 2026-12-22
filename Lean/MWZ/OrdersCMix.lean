module
public import MWZ.OrdersCPair
import all Clock.CommonLate
/-! The mixed pair at fixed frequency. The unit normalization merely
specializes the existing linear source lemmas to the stripped charge. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders.CPair
open MWZ.Spectrum (pos0)
variable {r m l : ℝ} {F G : Wave}

open MWZ.Window MWZ.Window.Split
def unitCharge (l : ℝ) : Model := ⟨1,1,1,l,3,by norm_num,by norm_num⟩

variable (l : ℝ) (V : Vacuum r m) (hm : m≠0)
include hm

lemma latePair :
    Stable (CommonLate.edge V.kernel (phaseSource l r (-1) (by norm_num))
      (phaseSource l r 1 (by norm_num))) 0 := by
  have u := free_control V.free hm (-1)
  have z := free_control V.negative hm (-1)
  have t := CommonLate.decay r m
  obtain ⟨_,f⟩ := source_start (unitCharge l) true false true V.negative V.negData
  obtain ⟨_,g⟩ := source_start (unitCharge l) true false false V.free V.posData
  simp [unitCharge,Split.source,Split.srcCoef,Window.charge,Split.freq,Dyson.leg,Dyson.branchSign,-neg_smul] at f g
  have a := CommonLate.charge_ok l r (-1) (by norm_num)
  have b := CommonLate.charge_ok l r 1 (by norm_num)
  have gain := (moving_turn V.negative hm a u.1 t.1 f).sub (moving_turn V.free hm b z.1 t.1 g)
  have loss := (moving_turn V.negative hm a u.2 t.2 f).sub (moving_turn V.free hm b z.2 t.2 g)
  have n := gain.sub loss
  simp only [sub_zero] at n
  apply n.congr
  intro w _
  rw [CommonLate.edge_eq,sub_mul,sub_mul];rfl

def traceAt (A : Sample (Δ m) (ix l) r r r) (x : ℝ) :=
  flux (Δ m) A.w.S A.U.f A.U.v A.G.f A.G.v x

omit hm in
lemma link (w : Cutoffs) :
    traceAt l (plus l r r V.kernel w) w.b - traceAt l (minus l r r V.kernel w) w.b =
      CommonLate.edge V.kernel (phaseSource l r (-1) (by norm_num))
        (phaseSource l r 1 (by norm_num)) w := by
  let A := plus l r r V.kernel w
  let B := minus l r r V.kernel w
  let F := phaseSource l r (-1) (by norm_num)
  let G := phaseSource l r 1 (by norm_num)
  have h := glue (w.window l m) V.kernel F G (CommonLate.charge_ok _ _ _ _).reg
    (CommonLate.charge_ok _ _ _ _).reg
  have e : A.G.f w.b = junction V.kernel F G w.a V.kernel.u V.kernel.v w.b := h.1
  have j : A.G.v w.b = junction V.kernel F G w.a V.kernel.du V.kernel.dv w.b := h.2.2.1
  have a : B.G.f w.b = A.G.f w.b := h.2.1
  have b : B.G.v w.b = A.G.v w.b := h.2.2.2
  change traceAt l A w.b - traceAt l B w.b = CommonLate.edge V.kernel F G w
  simp only [traceAt,flux,a,b,e,j,junction,turn,Pi.sub_apply,CommonLate.edge,
    OuterCut.upper,OuterCut.boundary,OuterCut.inner,mul_neg,← sub_eq_add_neg]
  rfl

lemma firstPair :
    Stable (fun w => traceAt l (minus l r r V.kernel w) w.a) 0 ∧
    Stable (fun w => traceAt l (plus l r r V.kernel w) w.a) 0 := by
  have i := (moving (unitCharge l) true false V.free V.posData V.negative V.negData
    V.pos (by norm_num) hm).scale (extNorm r)
  have j := (moving (unitCharge l) true false V.negative V.negData V.free V.posData
    V.pos (by norm_num) hm).scale (extNorm r)
  rw [mul_zero] at i j
  constructor
  · apply i.congr
    intro w _
    obtain ⟨a,b⟩ := Initial.minus_data l r r V.kernel w
    let B := minus l r r V.kernel w
    have v := Initial.flux_eq (m:=m) r 1 (by norm_num) V.u V.du
      B.G.f B.G.v (extNorm r) _ w.ha a b
    simp only [ofReal_one] at v
    refine v.trans ?_
    simp [Moving.sample,Moving.coeff,Moving.W,Moving.D,unitCharge,
      Split.srcCoef,Split.freq,Window.charge,mul_assoc,Vacuum.kernel]
  apply j.congr
  intro w _
  obtain ⟨a,b⟩ := Initial.plus_data l r r V.kernel w
  let A := plus l r r V.kernel w
  have v := Initial.flux_eq (m:=m) r (-1) (by norm_num) V.v V.dv
    A.G.f A.G.v (extNorm r) _ w.ha a b
  simp only [ofReal_neg,ofReal_one] at v
  refine v.trans ?_
  simp [Moving.sample,Moving.coeff,Moving.W,Moving.D,unitCharge,
    Split.srcCoef,Split.freq,Window.charge,mul_assoc,Vacuum.kernel]

lemma surfacePair : Stable (PairFlux.stripped l V.kernel PairFlux.boundary) 0 := by
  obtain ⟨a,b⟩ := firstPair l V hm
  have y := ((b.sub a).sub (latePair l V hm)).scale (4*(r:ℂ)^6)
  simp only [sub_zero,mul_zero] at y
  apply y.congr
  intro w _
  rw [←link]
  simp only [PairFlux.stripped,PairFlux.pair,PairFlux.boundary,Pi.smul_apply,
    smul_eq_mul,Window.edge,traceAt]
  simp only [SK.minus,SK.plus,Cutoffs.window]
  ring
end MWZ.Orders.CPair
