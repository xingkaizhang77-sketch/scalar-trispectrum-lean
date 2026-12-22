module
public import MWZ.LinePaper
/-! Exchange both charges and reverse every contour label, including
the contracted soft end. No asymptotic expansion enters these identities. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.External
open MWZ.Window MWZ.Window.Split Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed
variable (p : Model) (i j : Vec) (b d q : Bool) (t : ℝ)
def flip {n : ℕ} : Signs n ≃ Signs n where
  toFun a r := !(a r)
  invFun a r := !(a r)
  left_inv _ := by simp
  right_inv _ := by simp

lemma ext_flip : conj (Window.external j d b t) = Window.external j d (!b) t := by
  cases d <;> cases b <;> simp [Window.external,Light.slope,Light.external]

lemma charge_flip (z : ℂ) : conj (Window.charge q z) = Window.charge (!q) z := by
  cases q <;> simp [Window.charge]

lemma mix_flip : conj (ins p (.mixing q d) b t) = ins p (.mixing (!q) d) (!b) t := by
  cases d <;> cases b <;> simp [ins,factor,MWZ.sign,charge_flip]

lemma charged_flip (z : Option Bool) :
    conj (ins p (.charged q z i j) b t) = ins p (.charged (!q) z i j) (!b) t := by
  have g (a : Bool) : conj (fac a i j t) = fac a i j t := by
    cases a <;> simp [fac]
  cases z <;> cases b <;> simp [ins,factor,MWZ.sign,charge_flip,g]

lemma current_flip : conj (ins p .current b t) = ins p .current (!b) t := by
  cases b <;> simp [ins,factor,MWZ.sign,map_ofNat]

lemma prop_flip {n : ℕ} (a : Signs n) (y : Times n) (h l : Fin n) :
    conj (prop p j a y h l) = prop p j (flip a) y h l := by
  simp only [prop,Dline,heavy_eq,flip,Equiv.coe_fn_mk]
  cases a h <;> cases a l <;> simp [propagator,apply_ite (conj : ℂ → ℂ)]

lemma raw_flip : conj (rawVertex p j q b t) = rawVertex p j (!q) (!b) t := by
  simp only [rawVertex,map_add,map_mul,mix_flip,ext_flip]

lemma soft_flip (w : Cutoffs) :
    conj (rawIntegral w p j q b d t) = rawIntegral w p j (!q) (!b) (!d) t := by
  rw [rawIntegral,rawIntegral,← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only;rw [map_mul,raw_flip,prop_flip];rfl

theorem line_flip (w : Cutoffs) : conj (lineAt w p j q b t) = lineAt w p j (!q) (!b) t := by
  rw [lineAt,lineAt,map_add,soft_flip,soft_flip,add_comm];rfl

lemma direct_flip (z : Option Bool) (a : Signs 1) (y : Times 1) :
    conj (Split.direct p i j q z a y) = Split.direct p i j (!q) z (flip a) y := by
  simp only [Split.direct,map_mul,map_ofNat,charged_flip,ext_flip];rfl

lemma mixed_flip (a : Signs 2) (y : Times 2) :
    conj (Split.mixed p i j q d a y) = Split.mixed p i j (!q) d (flip a) y := by
  simp only [Split.mixed,map_mul,current_flip,mix_flip,ext_flip,prop_flip];rfl
end MWZ.External
