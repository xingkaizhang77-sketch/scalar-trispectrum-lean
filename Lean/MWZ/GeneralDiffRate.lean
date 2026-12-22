module
public import MWZ.GeneralDiffConfig
/-! Exponential grades with a variable momentum and a uniform prefactor.
A mode can be growing if another mode at the same vertex compensates it. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.ExchangeDiff
open MWZ.Window.Late (Band HardBand)

open MWZ.ExchangeGrade (Grade polynomial chargeGrade)

def Rate (d D : ℝ) (F : Mom → Pure.Entry) (g : Mom → ℝ) : Prop :=
  ∀ δ : ℝ, 0<δ → ∃ C : ℝ, 0≤C ∧ ∀ K, Config d D K →
    ∀ w : Cutoffs, -1≤w.b → ∀ t∈Icc w.a w.b, ‖F K w t‖ ≤ C*Real.exp ((g K+δ)*(w.b-t))

variable {d D A θ r : ℝ} {g h : Mom → ℝ} {U V : Mom → Pure.Entry} {f : Pure.Entry}

lemma fixed (a : Grade f r) : Rate d D (fun _ => f) (fun _ => r) := by
  intro δ hδ
  obtain ⟨C,n,q⟩ := a δ hδ
  exact ⟨C,n,fun _ _ => q⟩

lemma simple {C : ℝ} (n : 0≤C)
    (a : ∀ K, Config d D K → ∀ w : Cutoffs, -1≤w.b → ∀ t∈Icc w.a w.b,
      ‖U K w t‖ ≤ C * Real.exp (g K*(w.b-t))) : Rate d D U g := by
  intro δ hδ
  refine ⟨C,n,fun K j w hw t ht => (a K j w hw t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) (sub_nonneg.mpr ht.2))) n

lemma flat {C : ℝ} (n : 0≤C) (Z : Mom → ℂ)
    (a : ∀ K, Config d D K → ‖Z K‖≤C) : Rate d D (fun K _ _ => Z K) (fun _ => 0) := by
  apply simple n
  intro K j _ _ _ _
  simpa using a K j

lemma Rate.mul (f : Rate d D U g) (k : Rate d D V h) :
    Rate d D (fun K w t => U K w t * V K w t) (fun K => g K+h K) := by
  intro δ hδ
  obtain ⟨C,c,z⟩ := f _ (half_pos hδ)
  obtain ⟨E,e,y⟩ := k _ (half_pos hδ)
  refine ⟨C*E,mul_nonneg c e,fun K j w hw t ht => ?_⟩
  rw [norm_mul]
  apply (mul_le_mul (z K j w hw t ht) (y K j w hw t ht) (norm_nonneg _) (by positivity)).trans_eq
  rw [mul_mul_mul_comm,← Real.exp_add]
  ring_nf

lemma Rate.add (f : Rate d D U g) (k : Rate d D V g) :
    Rate d D (fun K w t => U K w t + V K w t) g := by
  intro δ hδ
  obtain ⟨C,c,z⟩ := f _ hδ
  obtain ⟨E,e,y⟩ := k _ hδ
  refine ⟨C+E,add_nonneg c e,fun K j w hw t ht => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (z K j w hw t ht) (y K j w hw t ht))

lemma Rate.prefix (f : Rate d D U (fun _ => 0)) (k : Rate d D V h) :
    Rate d D (fun K w t => U K w t * V K w t) h := by
  simpa only [zero_add] using f.mul k

lemma Rate.close (f : Rate d D U g) (z : 0<r) (k : ∀ K, Config d D K → g K+r≤0) :
    ∃ C : ℝ, 0≤C ∧ ∀ K, Config d D K → ∀ w : Cutoffs, -1≤w.b →
      ∀ t∈Icc w.a w.b, ‖U K w t‖ ≤ C := by
  obtain ⟨C,n,a⟩ := f r z
  refine ⟨C,n,fun K j w hw t ht => (a K j w hw t ht).trans ?_⟩
  exact mul_le_of_le_one_right n (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (k K j) (sub_nonneg.mpr ht.2)))

lemma charge (u : Mom → ℝ) (hA : 0≤A) :
    Rate d D (fun K w t => (budget w.b θ A (u K) t:ℂ)) (fun K => u K/2*θ) := by
  have j := ExchangeGrade.chargeGrade θ 0 hA
  simp only [budget,zero_div,zero_mul,Real.exp_zero,mul_one] at j
  have b : Rate d D (fun K w t => (Real.exp (u K/2*θ*(w.b-t)):ℂ)) (fun K => u K/2*θ) := by
    apply simple zero_le_one
    intros
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
  simpa only [budget,ofReal_mul] using (fixed j).prefix b

def Tight (M : ℕ) (d D θ : ℝ) (a : Bool) (F : Mom → SourceFn) (H : Mom → ℝ → ℝ → ℝ) :=
  ∃ C : ℝ, 0≤C ∧ ∀ K, Config d D K → ∀ w : Cutoffs, -1≤w.b → ∀ t≤w.b,
    cost M w θ a (F K) t * H K w.b t ≤ C

lemma tight (M : ℕ) (a : Bool) {F : Mom → SourceFn} {H : Mom → ℝ → ℝ → ℝ}
    (u : Rate d D (fun K => Pure.vertex θ θ a (F K)) g)
    (v : Rate d D (fun K w t => (H K w.b t:ℂ)) h)
    (z : 0<r) (k : ∀ K, Config d D K → g K+h K+r≤0) : Tight M d D θ a F H := by
  obtain ⟨C,n,b⟩ := (((fixed (polynomial M)).prefix u).mul v).close z k
  refine ⟨C,n,fun K j w hw t ht => ?_⟩
  let x : Cutoffs := ⟨t,w.b,ht.trans_lt w.hb,w.hb⟩
  have m := b K j x hw t ⟨le_rfl,ht⟩
  rw [norm_mul,norm_mul,norm_pow,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤1+|t|),Pure.vertex,diag] at m
  exact (mul_le_mul_of_nonneg_left (le_abs_self _)
    (show 0≤cost M w θ a (F K) t by unfold ExchangeDiff.cost; positivity)).trans m

end MWZ.GeneralDiff
