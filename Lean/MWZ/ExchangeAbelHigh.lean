module
public import MWZ.ExchangeAbelBase
/-! High Fourier moments reconstructed from the forced equation and
the absolutely convergent two low moments. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeAbel
open MWZ.Spectrum MWZ.Window

def Prepared (p : Model) (P : Bool → Wave) : Prop :=
  ∀ (n : ℕ) (a : Bool) (K : Wave) (v : ℂ), (∀ q, (K q).re=0) → Tendsto K pos0 (𝓝 v) → v≠0 →
    Reads (fun q e => moment n (ix p.l) (freq K q e) (SoftRetarded.softError p.l p.m p.c (P a) q)) 0

variable {p : Model} {P : Bool → Wave} {q : ℝ}

theorem soft_growth (hp : External.Physical p P) (a : Bool) :
    ∃ C, Error (SoftRetarded.softError p.l p.m p.c (P a)) C := by
  obtain ⟨C,hC⟩ := SoftRetarded.gap_bound p.l p.m p.c (hp.growth a) (hp.asymptote a)
  refine ⟨max 0 C,?_,?_⟩
  · intro q hq
    refine ⟨?_,le_max_left _ _,?_⟩
    · have r : Bulk.Reg (Bulk.power (3/2)) := fun _ h =>
        (power_deriv _ _ h).continuousAt.continuousWithinAt
      apply (r.mul ((SoftRetarded.gap_cont p.l p.m p.c (hp.growth a).1).comp
        (f := fun x => q*x) (continuous_const.mul continuous_id).continuousOn
        (fun _ hx => mul_neg_of_pos_of_neg hq hx))).congr
      exact fun _ hx => SoftRetarded.softError_eq _ _ _ _ hq hx
    intro x hx
    rw [SoftRetarded.softError_eq _ _ _ _ hq (neg hx),norm_mul,mul_comm,Bulk.power,
      norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (neg hx))]
    norm_num
    exact mul_le_mul_of_nonneg_right
      ((hC _ (mul_neg_of_pos_of_neg hq (neg hx))).trans (le_max_right _ _))
      (Real.rpow_nonneg (neg_pos.mpr (neg hx)).le _)
  · exact fun _ hx => SoftRetarded.soft_limit _ _ _ (hp.asymptote a) hx

lemma soft_int (hp : External.Physical p P) (a : Bool) (hq : 0<q) (n : ℕ)
    {w : ℂ} (hw : 0<w.re) :
    IntegrableOn (entry n (ix p.l) w (SoftRetarded.softError p.l p.m p.c (P a) q)) (Iic (-1)) := by
  obtain ⟨_,d⟩ := soft_growth hp a
  exact (d.growth q hq).integrable _ _ hw

end MWZ.ExchangeAbel
