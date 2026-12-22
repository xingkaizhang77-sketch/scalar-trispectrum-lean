module
public import MWZ.EvenPaper
/-! Cubic jets of the actual two external waves, with normalizations. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Strip
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

abbrev sector := Trace.two ⊓ 𝓟 {z : ℝ × ℝ | z.1 ≤ z.2}
lemma lower : Tendsto Prod.fst sector future := Trace.left.mono_left inf_le_left
lemma upper : Tendsto Prod.snd sector future := Trace.right.mono_left inf_le_left
lemma le : ∀ᶠ z in sector, z.1 ≤ z.2 := by
  exact inf_le_right (a := Trace.two) (show {z : ℝ × ℝ | z.1 ≤ z.2} ∈ 𝓟 _ from mem_principal_self _)

abbrev Row := ℝ × ℝ → ℂ
def rank (n : ℕ) (f : Row) := f =O[sector] fun z => z.1 ^ n
variable {f g : Row} {n m : ℕ}
lemma rank.add (h : rank n f) (k : rank n g) : rank n (fun z => f z + g z) :=
  Asymptotics.IsBigO.add h k
lemma rank.sub (h : rank n f) (k : rank n g) : rank n (fun z => f z - g z) :=
  Asymptotics.IsBigO.sub h k
lemma rank.mul (h : rank n f) (k : rank m g) : rank (n+m) (fun z => f z * g z) := by
  unfold rank at *
  simpa only [pow_add] using h.mul k
lemma rank.scale (h : rank n f) (a : ℂ) : rank n (fun z => a * f z) :=
  Asymptotics.IsBigO.const_mul_left h a
lemma rank.same (h : rank n f) (e : ∀ᶠ z in sector, f z = g z) : rank n g :=
  Asymptotics.IsBigO.congr' h e EventuallyEq.rfl
lemma rank.weaken (h : rank n f) (l : m≤n) : rank m f := by
  unfold rank at *
  apply h.trans
  apply IsBigO.of_bound 1
  filter_upwards [lower.eventually (Ioo_mem_nhdsLT (show (-1:ℝ)<0 by norm_num))] with z hz
  rw [one_mul,norm_pow,norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (by rw [Real.norm_eq_abs];exact abs_le.mpr ⟨hz.1.le, by linarith [hz.2]⟩) l
lemma lift {F : Wave} (h : F =O[future] fun t => t^n) :
    rank n (fun z => F z.1) := h.comp_tendsto lower
lemma rankZero {F : Wave} (h : bounded F) : rank 0 (fun z => F z.1) :=
  lift (by simpa using h)
lemma power (n : ℕ) : rank n (fun z => (z.1:ℂ)^n) := by
  apply IsBigO.of_bound 1
  filter_upwards with z
  simp
lemma exp4 {x:ℂ} (h:‖x‖≤1) :
    ‖(1-x)*exp x - (1-x^2/2-x^3/3)‖ ≤ 4*‖x‖^4 := by
  have a := Complex.exp_bound' (x := x) (n := 4) (by norm_num; linarith)
  have b := Complex.exp_bound' (x := x) (n := 3) (by norm_num; linarith)
  norm_num [Finset.sum_range_succ,Nat.factorial] at a b
  rw [show (1-x)*exp x - (1-x^2/2-x^3/3) =
    (exp x - (1+x+x^2/2+x^3/6)) - x*(exp x-(1+x+x^2/2)) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left b (norm_nonneg x),pow_nonneg (norm_nonneg x) 4]

def legCoef (k : ℝ) : ℂ := -(2/3:ℂ)*extNorm k*(I*k)^3
def speedCoef (k : ℝ) : ℂ := -2*extNorm k*k^2*(I*k)
lemma small (k : ℝ) : ∀ᶠ t : ℝ in future, ‖I*k*(t:ℂ)‖ ≤ 1 := by
  have hz : Tendsto (fun t : ℝ => I*k*(t:ℂ)) future (𝓝 0) := by
    simpa using (((Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))).const_mul (I*k))
  exact (hz.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))).mono (fun _ h => h.le)

lemma leg_jet (k : ℝ) :
    rank 4 (fun z => (Dyson.leg k true).f z.1 - (Dyson.leg k false).f z.1 -
      legCoef k * (z.1:ℂ)^3) := by
  apply lift (F:=fun t => (Dyson.leg k true).f t - (Dyson.leg k false).f t - legCoef k * (t:ℂ)^3)
  apply IsBigO.of_bound (‖extNorm k‖ * (8*‖k‖^4))
  filter_upwards [small k] with t ht
  let x := I*k*(t:ℂ)
  have a := exp4 (x:=x) ht
  have b := exp4 (x:=-x) (by simpa only [norm_neg] using ht)
  rw [show (Dyson.leg k true).f t - (Dyson.leg k false).f t - legCoef k * (t:ℂ)^3 =
    extNorm k * (((1-x)*exp x - (1-x^2/2-x^3/3)) -
      ((1- -x)*exp (-x) - (1-(-x)^2/2-(-x)^3/3))) by
        simp [Dyson.leg,Dyson.branchSign,Bulk.external,light,plane,x,legCoef]
        ring]
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a b)) (norm_nonneg _)).trans
  simp only [x,norm_neg,norm_mul,norm_pow,Complex.norm_real,norm_I,one_mul]
  exact le_of_eq (by ring)
lemma speed_jet (k : ℝ) :
    rank 4 (fun z => (Trace.speed k true).f z.1 - (Trace.speed k false).f z.1 -
      speedCoef k * (z.1:ℂ)^3) := by
  apply lift (F:=fun t => (Trace.speed k true).f t - (Trace.speed k false).f t - speedCoef k * (t:ℂ)^3)
  apply IsBigO.of_bound (2*‖extNorm k‖ * ‖k‖^4)
  filter_upwards [small k] with t ht
  let x := I*k*(t:ℂ)
  have a := Complex.norm_exp_sub_one_sub_id_le (x:=x) ht
  have b := Complex.norm_exp_sub_one_sub_id_le (x:=-x) (by simpa only [norm_neg] using ht)
  rw [show (Trace.speed k true).f t - (Trace.speed k false).f t - speedCoef k * (t:ℂ)^3 =
    (-extNorm k*k^2*(t:ℂ)^2) * ((exp x - 1 - x) - (exp (-x) - 1 - -x)) by
        simp [Trace.speed,Dyson.leg,Dyson.branchSign,Bulk.external,light,plane,vel,x,speedCoef]
        ring]
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a b)) (norm_nonneg _)).trans
  simp only [x,norm_neg,norm_mul,norm_pow,Complex.norm_real,norm_I,one_mul]
  exact le_of_eq (by ring)
end MWZ.Strip
