module
public import Clock.PairContact
/-! Identify the two ordered convolutions used by the shift on a fixed
outer interval. The interval endpoints and the inner cutoffs are independent. -/
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.Bulk.SK.PairFlux
open InIn

variable {r m : ℝ}

private def reverse (L : Kernel r (Δ m)) : Kernel r (Δ m) where
  u := fun x => -L.v x
  v := L.u
  du := fun x => -L.dv x
  dv := L.du
  hu := by
    refine ⟨fun x hx => (L.hv.d x hx).neg,?_⟩
    intro x hx
    apply (L.hv.dd x hx).neg.congr_deriv
    ring
  hv := L.hu
  wr x hx := by rw [← L.wr x hx];ring
  A := 0
  B := 0

private lemma swapped (w : Window (Δ m) (ix l)) (L : Kernel r (Δ m)) (f : Wave) :
    forward w (reverse L) f = backward w L f := by
  simp only [forward,reverse,backward,density,neg_mul,neg_div,intervalIntegral.integral_neg,neg_neg]

private lemma backward_data (V : Vacuum r m) :
    BDData r (-1) (reverse V.kernel).u (reverse V.kernel).du := by
  obtain ⟨c,h,g⟩ := V.negData
  refine ⟨-c,?_,?_⟩
  · simpa only [reverse,Vacuum.kernel,neg_div,neg_mul] using h.neg
  · simpa only [reverse,Vacuum.kernel,neg_div,neg_mul,mul_neg] using g.neg

variable (l : ℝ) (V : Vacuum r m) (d h : ℂ) (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1)

def rawReturn (c : Cutoffs) :=
  let w := c.window l m
  let U := external r 1 (by norm_num)
  let W := external r (-1) (by norm_num)
  w.solve (backward w V.kernel (full w W d l h)) _ (cfull w U d l h)

def rawForward (c : Cutoffs) :=
  let w := c.window l m
  let U := external r (-1) (by norm_num)
  let W := external r 1 (by norm_num)
  w.solve (forward w V.kernel (full w W d l h)) _ (cfull w U d l h)

def test (m r : ℝ) (σ : ℂ) (hσ : σ^2=1) : Wave :=
  fun t => (-1/(t:ℂ))^3 * power (Δ m) t * (external r σ hσ).v t

private lemma test_int (m r : ℝ) (σ : ℂ) (hσ : σ^2=1) (w : Cutoffs) :
    IntervalIntegrable (test m r σ hσ) volume w.a w.b := by
  have a : Bulk.Reg (fun t : ℝ => -1/(t:ℂ)) :=
    continuousOn_const.div continuous_ofReal.continuousOn
      (fun _ ht => ofReal_ne_zero.mpr (mem_Iio.mp ht).ne)
  exact ((((a.pow 3).mul (w.window 0 m).cs).mul (external r σ hσ).cv).mono
    (negInterval w.ha w.hb)).intervalIntegrable

/-- Full bare plus derivative source on each SK branch, with the
inner integration regulated by c and the outer one by w. -/
def original (w c : Cutoffs) :=
  (4*(r:ℂ)^6) *
    ((∫ t in w.a..w.b, test m r 1 (by norm_num) t * (rawReturn l V d h c).f t) -
     (∫ t in w.a..w.b, test m r (-1) (by norm_num) t * (rawForward l V d h c).f t))

def shiftedBranch (w : Cutoffs) (A : Sample (Δ m) (ix l) r r r) :=
  let G := shiftSol A.w A.U A.G d l h rfl hh
  ∫ t in w.a..w.b, lhs A.w.S A.U.v G.f t

def reduced (w : Cutoffs) := stripped l V.kernel (shiftedBranch l d h hh w)

theorem reduced_eq (c : Cutoffs) :
    reduced l V d h hh c c = stripped l V.kernel (shiftedIntegral d h hh) c := by
  simp only [reduced,stripped,pair,shiftedIntegral,shiftedBranch,Pi.smul_apply,smul_eq_mul,
    minus,plus,Cutoffs.window]

theorem window (hm : m ≠ 0) {ι : Type} {f : Filter ι} (c : ι → Cutoffs)
    (ha : Tendsto (fun i => (c i).a) f atBot)
    (hb : Tendsto (fun i => (c i).b) f future) (w : Cutoffs) :
    Tendsto (fun i => original l V d h w (c i) - reduced l V d h hh w (c i)) f (𝓝 0) := by
  have u := (shift_window l 1 (by norm_num) (extNorm r) d h (reverse V.kernel)
    hm (backward_data V) V.posData hh c ha hb w.ha w.hb (test_int m r 1 (by norm_num) w)).1
  have v := (shift_window l (-1) (by norm_num) (extNorm r) d h V.kernel
    hm (by simpa [Vacuum.kernel] using V.posData) V.negData hh c ha hb w.ha w.hb
    (test_int m r (-1) (by norm_num) w)).1
  have z := (u.sub v).const_mul (4*(r:ℂ)^6)
  rw [sub_zero,mul_zero] at z
  apply z.congr
  intro i
  simp only [rawMix,shiftMix,ofReal_one,ofReal_neg,neg_neg,swapped]
  simp only [original,reduced,stripped,pair,Pi.smul_apply,smul_eq_mul]
  rw [sub_sub_sub_comm,mul_sub]
  simp only [rawReturn,rawForward,test,shiftedBranch,minus,plus,lhs,Sample.G,Sample.U,
    bare,external,phaseSource,charge,Cutoffs.window,shiftSol,shifted,Window.solve,
    full,neutral,light,ofReal_neg,ofReal_one]

/-- The driving background fixes the local insertion. The first
conclusion is the shift on every fixed outer window. The second
reads the resulting regulated vertex at equal hard momenta. -/
theorem equal_pair (hm : m ≠ 0) (α c : ℝ) (ha : α ≠ 0) :
    let D : ℂ := 1 - c
    let H := conj (χ α l m) / α
    let e := (dictionary α l m m ha rfl).2.2.1
    (∀ {ι : Type} {f : Filter ι} (cuts : ι → Cutoffs),
      Tendsto (fun i => (cuts i).a) f atBot →
      Tendsto (fun i => (cuts i).b) f future →
      ∀ w : Cutoffs,
        Tendsto (fun i => original l V D H w (cuts i) - reduced l V D H e w (cuts i)) f (𝓝 0)) ∧
    Reads (hardVertex l V D H e) (Clock.V D (ix l) (Δ m) * contact (l+m) r) := by
  intro D H e
  exact ⟨fun {_ _} => window l V D H e hm,read_vertex l V hm D H e⟩

end Clock.Bulk.SK.PairFlux
