module
public import MWZ.CommonBCLayout
/-! At fixed current times, each physical leaf (including the two
leaves in a mixed diagram) is integrated on the very same SK window.
The normalization agrees with the soft reference in Attach.extract. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.Triad (ray radial)
open MWZ.ExchangeBox (bridge pairBase)
open MWZ.BDOrderBC (lightD lightC OpenLegs)
variable {q y e : ℝ} {K : Mom} {g : Action.Grad} {pot f U : Wave}
  {A : ℂ} {F : Cutoffs → ℂ} {j s : Vec}

def strip (p : Model) (s : Vec) (a : Bool) (x : ℝ) (A J : ℂ) :=
  ((mag s:ℂ)^3 * J - A * Attach.initial p a x) /
    ((mag s:ℂ)^3 * softScale p (mag s)) / pref p

def leaf (p : Model) (s : Vec) (a : Bool) (x : ℝ) (w : Cutoffs) :=
  (lineAt w p s false a x - particular p (mag s) x) / softScale p (mag s) / pref p

def WickEnd (b : ℝ) (F : Cutoffs → ℂ) (z : ℂ) :=
  Tendsto (fun T => Tilt.sampled F (T,b)) atBot (𝓝 z)

lemma WickEnd.congr {G : Cutoffs → ℂ} (h : WickEnd b F A)
    (m : ∀ w, F w = G w) : WickEnd b G A := by
  rwa [←funext m]

lemma WickEnd.add {G : Cutoffs → ℂ} {B : ℂ} (h : WickEnd b F A)
    (m : WickEnd b G B) : WickEnd b (fun w => F w + G w) (A+B) := by
  unfold WickEnd at *
  apply (h.add m).congr
  intro T
  simp only [Tilt.sampled]; split <;> simp

lemma WickEnd.mul {G : Cutoffs → ℂ} {B : ℂ} (h : WickEnd b F A)
    (m : WickEnd b G B) : WickEnd b (fun w => F w * G w) (A*B) := by
  unfold WickEnd at *
  apply (h.mul m).congr
  intro T
  simp only [Tilt.sampled]; split <;> simp

lemma WickEnd.scale (h : WickEnd b F A) (C : ℂ) :
    WickEnd b (fun w => C * F w) (C*A) := by
  unfold WickEnd at *
  apply (h.const_mul C).congr
  intro T
  simp only [Tilt.sampled]; split <;> simp

theorem strip_eq (hp : Physical p P) (hs : 0<mag s) (a : Bool) (hx : x<0)
    (A : ℂ) (w : Cutoffs) :
    strip p s a x A (A * lineAt w p s false a x) = A * leaf p s a x w := by
  have d : Attach.initial p a x = (mag s:ℂ)^3 * particular p (mag s) x := by
    rw [Attach.initial,(Triad.analytic_limit hp a hx).limUnder_eq,External.analytic p hs]
  have n := pow_ne_zero 3 (ofReal_ne_zero.mpr hs.ne')
  rw [strip,d,leaf,show (mag s:ℂ)^3 * (A * lineAt w p s false a x) -
      A * ((mag s:ℂ)^3 * particular p (mag s) x) =
      (mag s:ℂ)^3 * (A * (lineAt w p s false a x - particular p (mag s) x)) by ring,
    mul_div_mul_left _ _ n]
  ring

theorem leaf_end (hp : Physical p P) (hs : 0<mag s) (a : Bool) (hx : x≤b) (hb : b<0) :
    WickEnd b (leaf p s a x) (centeredAt p s a b x) := by
  have h := at_b hp hs a hx hb
  rw [centeredAt,finite,h.limUnder_eq]
  apply (((h.sub_const _).div_const _).div_const _).congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with T ht
  simp only [Tilt.sampled,ht,hb,and_self,↓reduceDIte,leaf]

theorem back_end (hp : Physical p P) (hi : 0<mag i) (a : Bool) (hx : x≤b) (hb : b<0) :
    WickEnd b (fun w => lineAt w p i true a x) (reversedAt p i a b x) := by
  rw [reversedAt,(reversed_limit hp hi a hx hb).limUnder_eq]
  exact reversed_limit hp hi a hx hb

lemma pair_contract (p : Model) (a : Bool) (x : ℝ) (i : Vec) (w : Cutoffs)
    {W : Bool → Bool → Wave} (A : ℂ)
    (h : ∀ d m y, W d m y = A * (ins p (.mixing true d) m y *
      Window.external i d m y * Attach.link p i a m x y)) :
    Attach.rawHard w W true = A * lineAt w p i true a x := by
  simp only [Attach.rawHard,Attach.integrate,Fintype.sum_bool,Attach.both,ite_true,
    lineAt,rawIntegral,mul_add A,← integral_const_mul]
  congr 1 <;> apply integral_congr_ae <;> filter_upwards with y <;>
    simp only [h,rawVertex,Attach.link] <;> ring

end MWZ.CommonBC
