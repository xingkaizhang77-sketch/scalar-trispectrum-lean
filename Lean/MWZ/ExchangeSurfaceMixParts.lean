module
public import MWZ.ExchangeSurfaceMixControl

/-! Exact endpoint decomposition for the adjusted hard mixed leg. The
two frequencies at the initial endpoint have opposite heavy directions,
while only one final-time branch difference survives on each branch. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeSurfaceMix
open Clock.Bulk.SK
variable {r m : ℝ} {u du : Wave} {x : ℝ}

def minusSource (l r : ℝ) := phaseSource l r (-1) (by norm_num)
def plusSource (l r : ℝ) := phaseSource l r 1 (by norm_num)

lemma mreg (l r : ℝ) : Bulk.Reg (minusSource l r) := by
  exact ccharge ((⟨-1,-1,by norm_num,by norm_num⟩ : Cutoffs).window l 1)
    (Bulk.external r (-1) (by norm_num))

lemma preg (l r : ℝ) : Bulk.Reg (plusSource l r) := by
  simpa only [src,ofReal_one,plusSource] using sreg l r 1 (by norm_num)

lemma pp {u F : Wave} (h : Bulk.Reg (density u F)) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    (∫ t in a..b, density u F t) = (∫ t in a..(-1:ℝ), density u F t) +
      ∫ t in (-1:ℝ)..b, density u F t :=
  (intervalIntegral.integral_add_adjacent_intervals
    (h.mono (negInterval ha neg_one_lt_zero)).intervalIntegrable
    (h.mono (negInterval neg_one_lt_zero hb)).intervalIntegrable).symm

lemma cc (l : ℝ) (hu : Free r (Δ m) u du) {b : ℝ} (hb : b < 0) :
    Initial.C l r u (-1) b =
      (∫ t in (-1:ℝ)..b, density u (minusSource l r) t) -
        ∫ t in (-1:ℝ)..b, density u (plusSource l r) t := by
  rw [← intervalIntegral.integral_sub
    ((density_cont hu (mreg l r)).mono (negInterval neg_one_lt_zero hb)).intervalIntegrable
    ((density_cont hu (preg l r)).mono (negInterval neg_one_lt_zero hb)).intervalIntegrable]
  simp only [Initial.C,Initial.integrand,Initial.source,minusSource,plusSource,density,
    Pi.sub_apply,mul_sub,sub_div]

def P1 (l : ℝ) (V : Vacuum r m) (c : ℂ) :=
  early l r (-1) (by norm_num) V.v c
def P2 (l : ℝ) (V : Vacuum r m) (c : ℂ) :=
  early l r 1 (by norm_num) V.u (-c)
def D1 (l : ℝ) (V : Vacuum r m) (c : ℂ) (a : Bool) :=
  late l r V.v (if a then 0 else c)
def D2 (l : ℝ) (V : Vacuum r m) (c : ℂ) (a : Bool) :=
  late l r V.u (if a then c else 0)

def difference (l : ℝ) (V : Vacuum r m) (c : ℂ) (a : Bool) (w : Cutoffs) (x : ℝ) :=
  V.u x * (P1 l V c (-w.a) + D1 l V c a w.b) +
  V.v x * (P2 l V c (-w.a) + D2 l V c a w.b)

lemma ordered (l : ℝ) (V : Vacuum r m) (w : Cutoffs) :
    (SK.plus l r r V.kernel w).G.f =
      SoftRetarded.plus V.kernel w.a w.b (minusSource l r) (plusSource l r) ∧
    (SK.minus l r r V.kernel w).G.f =
      SoftRetarded.minus V.kernel w.a w.b (minusSource l r) (plusSource l r) :=
  SoftRetarded.from_ordered V.kernel (w.window l m) (mreg l r) (preg l r)

lemma finite (p : Window.Model) (V : Vacuum r m) (a : Bool) (w z : Cutoffs) (hx : x < 0) :
    Attach.lineMix p V w a x - Attach.lineMix p V z a x =
      difference p.l V (1-Attach.d p) a w x - difference p.l V (1-Attach.d p) a z x := by
  have k := density_cont V.free (mreg p.l r)
  have b := density_cont V.free (preg p.l r)
  have c := density_cont V.negative (mreg p.l r)
  have f := density_cont V.negative (preg p.l r)
  have e (l : ℝ) (r : ℝ) : src l r (-1) (by norm_num) = minusSource l r := by
    unfold src minusSource
    congr 1
    simp
  have e' (l : ℝ) (r : ℝ) : src l r 1 (by norm_num) = plusSource l r := by
    simp [src,plusSource]
  cases a
  · simp only [Attach.lineMix,Bool.false_eq_true,ite_false,Triangle.returning,Triangle.insertion,
      (ordered p.l V w).2,(ordered p.l V z).2,SoftRetarded.minus,difference,P1,P2,D1,D2,
      early,neg_neg,late,remPast,e,e',zero_mul,add_zero,
      cc p.l V.negative w.hb,cc p.l V.negative z.hb]
    simp only [Vacuum.kernel]
    rw [pp c w.ha w.hb,pp c z.ha z.hb,pp f hx w.hb,pp f hx z.hb,pp b w.ha hx,pp b z.ha hx]
    ring
  · simp only [Attach.lineMix,ite_true,Triangle.incoming,Triangle.insertion,
      (ordered p.l V w).1,(ordered p.l V z).1,SoftRetarded.plus,difference,P1,P2,D1,D2,
      early,neg_neg,late,remPast,e,e',zero_mul,add_zero,
      cc p.l V.free w.hb,cc p.l V.free z.hb]
    simp only [Vacuum.kernel]
    rw [pp c w.ha hx,pp c z.ha hx,pp k hx w.hb,pp k hx z.hb,pp b w.ha w.hb,pp b z.ha z.hb]
    ring

end MWZ.ExchangeSurfaceMix
