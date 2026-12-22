module
public import MWZ.TriadRead
/-! Resolve the two signed coefficients directly from the unexpanded
contour integral. The k-independent contribution is itself a limit. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Triad
open MWZ.Spectrum MWZ.External MWZ.Window MWZ.FiniteCollapsed Clock.Bulk.SoftRetarded

def ray (k : ℝ) : Vec := ![k,0,0]
lemma radial {k : ℝ} (h : 0<k) : mag (ray k) = k := by
  simp [mag,ray,scalar,Fin.sum_univ_succ,← sq,Real.sqrt_sq h.le]

def physical (p : Model) (b : Bool) (t k : ℝ) :=
  (k:ℂ)^3 * limUnder endFilter (fun w => lineAt w p (ray k) false b t)

def centered (p : Model) (b : Bool) (t k : ℝ) :=
  (physical p b t k - limUnder pos0 (physical p b t)) / ((k:ℂ)^3 * softScale p k) / pref p

def source (p : Model) (v : ℝ) (b : Bool) (t : ℝ) := read v (centered p b t)
def factor (p : Model) (v : ℝ) := (p.c:ℂ) * BD.g p.l p.m v

variable {p : Model} {P : Bool → Wave} (hp : Physical p P) (b : Bool) {t k : ℝ} (ht : t<0)
include hp ht
lemma physical_eq (hk : 0<k) :
    physical p b t k = (k:ℂ)^3 * softScale p k * measured p P b k t + particular p 1 t := by
  have := SoftRetarded.path_limit.neBot
  have e : 0<mag (ray k) := by rwa [radial hk]
  have u := (hp.actual _ e b t ht).limUnder_eq
  rw [radial hk] at u
  change _ = removed p P b k t at u
  rw [physical,u,split_line p P b t hk,mul_add,mul_inv_cancel_left₀ (pow_ne_zero 3
    (ofReal_ne_zero.mpr hk.ne')),mul_assoc]

theorem analytic_limit : Tendsto (physical p b t) pos0 (𝓝 (particular p 1 t)) := by
  have u (v : ℝ) : Tendsto (fun k : ℝ => (↑(k^(3/2:ℝ)):ℂ) *
      (channel p k v * Bulk.power (Δ v) t)) pos0 (𝓝 0) := by
    have h := (vanishes v vanish_power).mul_const
      (pref p * p.c * BD.g p.l p.m v * Bulk.power (Δ v) t)
    rw [zero_mul] at h
    exact h.congr' (.of_forall fun k => by simp only [External.channel];ring)
  have r : Tendsto (gap p.l p.m p.c (P b)) future (𝓝 0) := hp.asymptote b
  have j := vanish_power.mul (((r.comp (Mean.towards ht)).const_mul (Bulk.power (3/2) t)).const_mul (pref p))
  have h := (tendsto_finsetSum Finset.univ fun b _ => u (index p.m b)).add j
  simp only [zero_mul,Finset.sum_const_zero,zero_add,← Finset.mul_sum,← mul_add] at h
  have z := (vanishes p.l h).add_const (particular p 1 t)
  rw [zero_add] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [physical_eq hp b ht hk,scale p hk,expand _ _ _ hk ht]
  simp only [Function.comp_apply]
  ring

lemma centered_eq (hk : 0<k) :
    centered p b t k = measured p P b k t / pref p := by
  have z := ofReal_ne_zero.mpr hk.ne'
  have n : softScale p k ≠ 0 := cpow_ne_zero_iff.mpr (.inl z)
  rw [centered,(analytic_limit hp b ht).limUnder_eq,physical_eq hp b ht hk,add_sub_cancel_right,
    mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero 3 z) n)]
end MWZ.Triad
