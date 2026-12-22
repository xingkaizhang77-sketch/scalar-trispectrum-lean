module
public import MWZ.AttachMix
/-! Apply the shifted hard-line prescription to the actual Wick integral.
The two subtracted terms share both cutoffs. -/
open Complex Filter MeasureTheory Set Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window
variable {r m l : ℝ} (V : Vacuum r m)
private def swapped (L : Kernel r (Δ m)) := backward ((SoftRetarded.path 0).window 0 m) L 0

private lemma reversed (w : Window (Δ m) (ix l)) (L : Kernel r (Δ m)) (f : Wave) :
    forward w (swapped L) f = backward w L f := by
  simp only [Bulk.forward,swapped,backward,density,neg_mul,neg_div,intervalIntegral.integral_neg,neg_neg]

private lemma backward_data :
    BDData r (-1) (swapped V.kernel).u (swapped V.kernel).du := by
  obtain ⟨c,h,g⟩ := V.negData
  refine ⟨-c,?_,?_⟩
  · simpa only [swapped,backward,Vacuum.kernel,neg_div,neg_mul] using h.neg
  · simpa only [swapped,backward,Vacuum.kernel,neg_div,neg_mul,mul_neg] using g.neg

variable {p : Model} {i : Vec} {W : Bool → Bool → Wave} {A : ℂ} {x : ℝ} {a : Bool}
  (ha : p.α ≠ 0) (hv : m^2=p.m^2) (hi : mag i = r) (eq : V.u = BD.Schlafli.mode r m)
  (hw : ∀ j b y, y<0 → W j b y = A * (weight p i j b y * link p i a b x y))

lemma ends' :
    Tendsto Cutoffs.a SoftRetarded.endFilter atBot ∧
    Tendsto Cutoffs.b SoftRetarded.endFilter future :=
  ⟨tendsto_comap.mono_left inf_le_left,tendsto_comap.mono_left inf_le_right⟩

def adjusted (p : Model) (c : Cutoffs) (W : Bool → Bool → Wave) :=
  (1-d p)*rawHard c W false +
  limUnder SoftRetarded.endFilter (fun w => rawHard w W true - (1-d p)*rawHard w W false)

def lineMix (p : Model) (V : Vacuum r m) (c : Cutoffs) (a : Bool) :=
  if a then Triangle.incoming p.l r r V (d p) (bg p) c
  else Triangle.returning p.l r r V (d p) (bg p) c

include ha hv
omit ha in
lemma nz : m ≠ 0 := by
  have n : 0<p.m := Action.mu_pos p.principal
  intro z;rw [z] at hv;nlinarith
lemma dict : bg p * (3-Δ m-ix p.l)*(Δ m-ix p.l) = 1 :=
  (dictionary p.α p.l p.m m ha hv).2.2.1

lemma mix_limit (hx : x<0) (a : Bool) :
    ∃ z, Tendsto (fun w => hard p V w true a x - ((1-d p)*hard p V w false a x + z))
      SoftRetarded.endFilter (𝓝 0) := by
  have hm := nz hv
  have hh := dict ha hv
  cases a
  · refine ⟨-I*d p*bg p*(Bulk.power (ix p.l) x * (Dyson.leg r false).f x),?_⟩
    have u := shiftError_zero p.l 1 (by norm_num) (extNorm r) (d p) (bg p) (swapped V.kernel)
      hm (backward_data V) V.posData hh x hx id ends'.1 ends'.2
    simpa only [shiftError,ofReal_one,id_eq,reversed,PairFlux.rawReturn,SK.minus,hard,
      Sample.G,Sample.U,bare,Bulk.external,phaseSource,Bulk.charge,Cutoffs.window,Window.solve,Bulk.full,Bulk.neutral,
      Bulk.light,Dyson.leg,Dyson.branchSign,Bool.false_eq_true,ite_false,ite_true] using! u
  · refine ⟨-I*d p*bg p*(Bulk.power (ix p.l) x * (Dyson.leg r true).f x),?_⟩
    have u := shiftError_zero p.l (-1) (by norm_num) (extNorm r) (d p) (bg p) V.kernel
      hm (by simpa [Vacuum.kernel] using V.posData) V.negData hh x hx id ends'.1 ends'.2
    simpa only [shiftError,ofReal_neg,ofReal_one,neg_neg,id_eq,PairFlux.rawForward,SK.plus,hard,
      Sample.G,Sample.U,bare,Bulk.external,phaseSource,Bulk.charge,Cutoffs.window,Window.solve,Bulk.full,Bulk.neutral,
      Bulk.light,Dyson.leg,Dyson.branchSign,Bool.false_eq_true,ite_false,ite_true] using! u

include hi eq hw in
theorem mix_eq {c : Cutoffs} (hx : x ∈ Icc c.a c.b) :
    adjusted p c W = A * lineMix p V c a x := by
  have h := hx.2.trans_lt c.hb
  have := SoftRetarded.path_limit.neBot
  obtain ⟨z,u⟩ := mix_limit V ha hv h a
  have t : Tendsto (fun w => hard p V w true a x - (1-d p)*hard p V w false a x)
      SoftRetarded.endFilter (𝓝 z) := by
    have j := u.add_const z
    rw [zero_add] at j
    exact j.congr fun _ => by ring
  have k : Tendsto (fun w => rawHard w W true - (1-d p)*rawHard w W false)
      SoftRetarded.endFilter (𝓝 (A*z)) := by
    apply (t.const_mul A).congr'
    filter_upwards [ends'.1.eventually (eventually_le_atBot x),ends'.2.eventually (Ioo_mem_nhdsLT h)]
      with w lo hi'
    have hx' : x ∈ Icc w.a w.b := ⟨lo,hi'.1.le⟩
    rw [finite_mix hv hi V eq ha hw hx' true,finite_mix hv hi V eq ha hw hx' false]
    ring
  have g : lineMix p V c a x = (1-d p)*hard p V c false a x + z := by
    rw [← t.limUnder_eq]
    cases a <;> rfl
  rw [adjusted,g,k.limUnder_eq,finite_mix hv hi V eq ha hw hx false]
  ring
end MWZ.Attach
