module
public import MWZ.ShoreRegular
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Separate the compact ordered mixing integral from its infinite-past tail, without changing the final surface. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Shore
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a : Bool) (v : ℝ)

variable {b c : ℝ} (hb : b<0) (hc : -1≤c) (t : c≤b)
lemma corner_box (x : Times 2) (hc : -1≤c) :
    x ∈ (Rate.free true)ᶜ ∩ OpenEnd.gate b c true ↔
    (-1 ≤ x 0 ∧ x 0 ≤ b) ∧ (-1 ≤ x 1 ∧ x 1 ≤ b) ∧ c < x 0 := by
  simp only [Rate.free,OpenEnd.gate,ite_true,Rate.domain,Past.wedge,Bool.false_eq_true,
    ite_false,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,true_implies,not_lt]
  constructor
  · rintro ⟨u,h,l,r⟩
    exact ⟨⟨hc.trans r.le,h⟩,⟨by rw [max_eq_right (by linarith : -x 0 ≤ 1)] at u;linarith,l⟩,r⟩
  rintro ⟨⟨_,u⟩,⟨v,w⟩,r⟩
  exact ⟨le_trans (by linarith : -x 1 ≤ 1) (le_max_right _ _),u,w,r⟩

def piece (k l : Vec) (b c : ℝ) :=
  ∫ z, corner p q y a v true k l 0 b c z ∂Rate.space

include hb hc in
lemma piece_eq (k l : Vec) :
    piece p q y a v k l b c =
    Rate.inner (restrictTo (-1) b (by norm_num) hb)
      (Rate.source p q y a v 0 true k l) true c := by
  rw [piece,Rate.inner_eq,Rate.sliced,← integral_indicator (Rate.domain_ms _ _ _)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  rw [corner,indicator_indicator,indicator_indicator]
  have h : z ∈ (Rate.free true)ᶜ ∩ OpenEnd.gate b c true ↔
      z ∈ Rate.domain b c true ∩ Window.box (restrictTo (-1) b (by norm_num) hb) 2 := by
    rw [corner_box z hc]
    change _ ↔ z ∈ Rate.domain b c true ∩ univ.pi (fun _ : Fin 2 => Icc (-1:ℝ) b)
    simp only [Set.mem_pi,mem_univ,true_implies,Fin.forall_fin_two,mem_Icc,
      mem_inter_iff,Rate.domain,mem_ofPred_eq]
    tauto
  by_cases j : z ∈ (Rate.free true)ᶜ ∩ OpenEnd.gate b c true
  · erw [indicator_of_mem j,indicator_of_mem (h.mp j)]
    simp [OpenEnd.arm,Rate.source,Rate.switch,Past.simple]
  erw [indicator_of_notMem j,indicator_of_notMem (mt h.mpr j)]

include hl eq hb hc t in
lemma act :
    (∑ i : Bool, Rate.coeff p a i * Bulk.power (Δ (index p.m (!i))) c *
      piece p q y a (index p.m i) k l b c) =
      I * multiplier p * ∑ i : Bool, Order.basis p i c *
        Trace.inner p hl q y a (by norm_num : (-1:ℝ)<0) (index p.m i) (c,b) := by
  let W := restrictTo (-1) b (by norm_num) hb
  have d : c ∈ Icc W.a W.b := ⟨hc,t⟩
  have j := Rate.act W p hl q y a 0 true k (t.trans_lt hb)
  have r : Rate.tilt true 0 (Split.mixed p k l q y) = Split.mixed p k l q y := by
    funext i z; simp [Rate.tilt,Rate.switch,Past.simple]
  rw [r,Order.act_power W p hl q y a d eq] at j
  simp only [piece_eq p q y a _ hb hc,Trace.inner,
    dite_eq_left (show (c,b).1<0 ∧ (c,b).2<0 from ⟨t.trans_lt hb,hb⟩)]
  exact j.symm
end MWZ.Shore
