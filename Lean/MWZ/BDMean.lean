module
public import MWZ.BDExterior
import all Clock.OuterCutLimit
/-! Compute the value of the outer current integral, first at fixed
mixing cutoffs. The two incoming fluxes have zero Abel mean. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge.Raw
variable (P : MWZ.Window.Model) {r m : ℝ} (w : Cutoffs) (V : Vacuum r m)
    (p : MWZ.Window.Vec)

def outer (T : ℝ) := limUnder future (joined P w V.kernel p T)
def mean (e : ℝ) := ∫ T in Ioi (-w.a), weightAt e T * outer P w V p T

theorem later (hm : m ≠ 0) (hp : MWZ.Window.mag p = r) {T : ℝ} (hT : 0 < T) :
    Tendsto (joined P w V.kernel p T) future (𝓝 (1/(P.Λ:ℂ) * (coef P w r m -
      incoming P V.kernel (A P w V.kernel) (B P w V.kernel) T))) := by
  have j := (((out_zero P V.kernel (C P w V.kernel) (D P w V.kernel) hm).const_add
    (coef P w r m)).sub_const (incoming P V.kernel (A P w V.kernel) (B P w V.kernel) T)).const_mul
      (1/(P.Λ:ℂ))
  rw [add_zero] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (finite P w V.kernel p hm hp hT hy).symm

theorem mean_eval (hm : m ≠ 0) (hp : MWZ.Window.mag p = r) :
    Tendsto (mean P w V p) (𝓝[>] 0) (𝓝 (1/(P.Λ:ℂ) * coef P w r m)) := by
  let R := -w.a
  have hR : 0 < R := neg_pos.mpr w.ha
  let a := A P w V.kernel
  let b := B P w V.kernel
  have hd : Tendsto (fun e => damping e R) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous (fun e => damping e R) := by unfold damping;fun_prop
    simpa [damping] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have j := (((hd.mul_const (coef P w r m)).add ((Past.initial_zero V a b hR).const_mul I)).add
    ((OuterCut.initial_zero V a b hR).const_mul (scale P m))).const_mul (1/(P.Λ:ℂ))
  simp only [one_mul,mul_zero,add_zero] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have i₁ := (OuterCut.weight_int hR he).mul_const (coef P w r m)
  have i₂ := (Past.initial_int V a b hR he).const_mul I
  have i₃ := (OuterCut.initial_int V a b hR he).const_mul (scale P m)
  rw [← OuterCut.weight_mass hR he,← integral_mul_const,← integral_const_mul,← integral_const_mul,
    ← integral_add i₁ i₂]
  erw [← integral_add (i₁.add i₂) i₃,← integral_const_mul]
  unfold mean
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T ht
  simp only [Pi.add_apply]
  rw [outer,(later P w V p hm hp (hR.trans ht)).limUnder_eq]
  unfold incoming a b
  ring

def fromAction (b : Cutoffs) := -(4*(r:ℂ)^6) * limUnder (𝓝[>] 0) (mean P b V p)

theorem action_eval (hm : m ≠ 0) (hp : MWZ.Window.mag p = r) :
    fromAction P V p w = -(4*(r:ℂ)^6) * (1/(P.Λ:ℂ) * coef P w r m) := by
  rw [fromAction,(mean_eval P w V p hm hp).limUnder_eq]
end MWZ.Original.Bridge.Raw
