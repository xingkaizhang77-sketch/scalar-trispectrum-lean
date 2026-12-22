module
public import MWZ.CommonReadouts
/-! Time-dependent coefficients on the common past surface. T is signed,
as in BDOrderBC.contour. The rate only has to hold for a sufficiently small
positive tilt at fixed nonzero momenta and fixed negative upper endpoint. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC MWZ.LogPlane
variable {a : Bool} {F G : Hol} {r s b : ℝ}
set_option maxHeartbeats 900000

abbrev Coeff := ℝ → ℝ → ℂ
abbrev Family := ℝ → ℝ → Hol
def start (a : Bool) (θ T : ℝ) := pt a (Real.log (-T)) θ
def Rate (c : Coeff) (r : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ θ in pos0, ∀ᶠ T in atBot,
    ‖c θ T‖ ≤ Real.exp (((r+d)*θ)*(-T))

variable {c e : Coeff}
lemma Rate.mul (h : Rate c r) (k : Rate e s) : Rate (fun θ T => c θ T * e θ T) (r+s) := by
  intro d hd
  filter_upwards [h _ (half_pos hd), k _ (half_pos hd)] with θ f g
  filter_upwards [f,g] with T x y
  rw [norm_mul]
  apply (mul_le_mul x y (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  exact le_of_eq (by ring_nf)

lemma Rate.bar (h : Rate c r) : Rate (fun θ T => conj (c θ T)) r := by
  simpa only [Rate, RCLike.norm_conj] using h

lemma Rate.vanish (h : Rate c r) (n : r<0) : ∀ᶠ θ in pos0, Tendsto (c θ) atBot (𝓝 0) := by
  filter_upwards [h (-r/2) (by linarith),self_mem_nhdsWithin] with θ hθ ht
  have m : (r+-r/2)*θ<0 := mul_neg_of_neg_of_pos (by linarith) ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) hθ
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_atTop.const_mul_atTop_of_neg m)))

lemma trigger (g : Grade a F r) : Rate (fun θ T => F (start a θ T)) r := by
  intro d hd
  obtain ⟨φ,C,N,hφ,_,_,v⟩ := g.bound _ (half_pos hd)
  filter_upwards [Ioc_mem_nhdsGT hφ] with θ hθ
  obtain ⟨K,k⟩ := absorb C N (mul_pos (half_pos hd) hθ.1)
  filter_upwards [early_log.eventually (eventually_ge_atTop 0),
    early_log.eventually (eventually_ge_atTop K),eventually_lt_atBot (0:ℝ)] with T t u hT
  apply (v _ t θ ⟨hθ.1.le,hθ.2⟩).trans
  apply Real.exp_le_exp.mpr
  have m := k _ t
  rw [Real.exp_log (neg_pos.mpr hT)] at m ⊢
  change K ≤ Real.log (-T) at u
  linarith

/-! Every error term factors into a decaying past coefficient times a
holomorphic kernel that may grow on the *moving* integration domain.
Both decay at fixed outer point (d < 0) and net rate (d+s ≤ r) are tracked. -/
inductive Err (a : Bool) (r : ℝ) : Family → Prop where
  | atom {c : Coeff} {F : Hol} {d s : ℝ} (h : Rate c d) (n : d<0) (g : Grade a F s)
      (l : d+s ≤ r) : Err a r (fun θ T z => c θ T * F z)
  | zero : Err a r (fun _ _ _ => 0)
  | plus {U V : Family} (h : Err a r U) (k : Err a r V) :
      Err a r (fun θ T z => U θ T z + V θ T z)

variable {U V : Family}
lemma Err.congr (h : Err a r U) (e : ∀ θ T z, U θ T z=V θ T z) : Err a r V := by
  rwa [show V=U from (funext fun θ => funext fun T => funext (e θ T)).symm]

lemma Err.mono (h : Err a r U) (l : r≤s) : Err a s U := by
  induction h with
  | atom k n g i => exact .atom k n g (i.trans l)
  | zero => exact .zero
  | plus _ _ x y => exact x.plus y

lemma Err.diff (h : Err a r U) (θ T : ℝ) : Differentiable ℂ (U θ T) := by
  induction h with
  | atom _ _ g _ => exact g.diff.const_mul _
  | zero => exact differentiable_const _
  | plus _ _ x y => exact x.add y

lemma Err.lmul (g : Grade a F s) (h : Err a r U) :
    Err a (s+r) (fun θ T z => F z * U θ T z) := by
  induction h with
  | atom k n v i => exact (Err.atom (r:=s+r) k n (g.mul v) (by linarith)).congr (fun _ _ _ => mul_left_comm ..)
  | zero => simp only [mul_zero]; exact .zero
  | plus _ _ x y => exact (x.plus y).congr (fun _ _ _ => (mul_add ..).symm)

lemma Err.rmul (h : Err a r U) (g : Grade a F s) :
    Err a (r+s) (fun θ T z => U θ T z * F z) := by
  rw [add_comm]; exact (h.lmul g).congr (fun _ _ _ => mul_comm ..)

lemma Err.scale (h : Err a r U) (c : ℂ) : Err a r (fun θ T z => c * U θ T z) := by
  simpa only [zero_add] using h.lmul (fixed a c)

lemma Err.neg (h : Err a r U) : Err a r (fun θ T z => -U θ T z) := by
  simpa only [neg_one_mul] using h.scale (-1)

lemma Err.sub (h : Err a r U) (k : Err a r V) : Err a r (fun θ T z => U θ T z - V θ T z) := by
  simpa only [sub_eq_add_neg] using h.plus k.neg

lemma Err.reflecting (h : Err (!a) r U) :
    Err a r (fun θ T z => conj (U θ T (conj z))) := by
  induction h with
  | atom k n g i => exact (Err.atom k.bar n (BDOrderBC.reflect g) i).congr (fun _ _ _ => (map_mul _ _ _).symm)
  | zero => simp only [map_zero]; exact .zero
  | plus _ _ x y => exact (x.plus y).congr (fun _ _ _ => (map_add _ _ _).symm)

lemma Err.mul (h : Err a r U) (k : Err a s V) : Err a (r+s) (fun θ T z => U θ T z * V θ T z) := by
  induction h with
  | zero => simp only [zero_mul]; exact .zero
  | plus _ _ x y => exact (x.plus y).congr (fun _ _ _ => (add_mul ..).symm)
  | atom t n g i =>
    induction k with
    | zero => simp only [mul_zero]; exact .zero
    | plus _ _ x y => exact (x.plus y).congr (fun _ _ _ => (mul_add ..).symm)
    | atom u m f j => exact (Err.atom (r:=r+s) (t.mul u) (add_neg n m) (g.mul f) (by linarith)).congr (fun _ _ _ => by ring)

end MWZ.SyncedPast
