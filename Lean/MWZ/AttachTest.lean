module
public import MWZ.AttachHard
/-! Extract a coefficient from integrated Wick terms at fixed remaining
times, without making the soft expansion before contracting. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad Clock.Bulk.SoftRetarded
variable {p : Model} {P : Bool → Wave} {v t s : ℝ} {b : Bool} {A : Wave} {a : ℂ}
    (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2) (ht : t<0)
    (hA : Tendsto A pos0 (𝓝 a))

abbrev Family := ℝ → Cutoffs → ℂ
def extract (p : Model) (W : Family) (L : Wave) (k : ℝ) :=
  ((k:ℂ)^3 * limUnder endFilter (W k) - L k) / ((k:ℂ)^3 * softScale p k) / pref p

def initial (p : Model) (b : Bool) (t : ℝ) := limUnder pos0 (physical p b t)
def wave (p : Model) (v t : ℝ) := Triad.factor p v * Bulk.power (Δ v) t
def endline (p : Model) (b : Bool) (t : ℝ) (k : ℝ) (w : Cutoffs) :=
  lineAt w p (ray k) false b t
def pair (a : ℂ) (p : Model) (v t k : ℝ) :=
  tone v k * (a * wave p v t) + tone (-v) k * (a * wave p (-v) t)

include hp ht in
lemma ends (hk : 0<s) (b : Bool) :
    Tendsto (endline p b t s) endFilter (𝓝 (limUnder endFilter (endline p b t s))) := by
  have := path_limit.neBot
  have z := hp.actual (ray s) (by rwa [radial hk]) b t ht
  unfold endline
  rw [z.limUnder_eq]
  exact z

include hp ha hv ht hA in
lemma residual (b : Bool) :
    Tendsto (fun k => A k * centered p b t k - pair a p v t k) pos0 (𝓝 0) := by
  have r := hA.mul (soft_limit p.l p.m p.c (hp.asymptote b) ht)
  have q := hA.sub_const a
  rw [sub_self] at q
  have u₀ := q.mul_const (wave p v t)
  rw [zero_mul] at u₀
  have u := vanishes v u₀
  have y₀ := q.mul_const (wave p (-v) t)
  rw [zero_mul] at y₀
  have y := vanishes (-v) y₀
  have g := (u.add y).add r
  rw [mul_zero,add_zero,add_zero] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  simp only [resolve hp ha hv b ht (mem_Ioi.mp hk),pair,wave,tone]
  ring

include hp ha hv ht in
lemma simple {W : Family} (b : Bool) (a : ℂ)
    (h : ∀ k, 0<k → ∀ w, W k w = a * endline p b t k w) :
    Tendsto (sample v (extract p W (fun _ => a * initial p b t))) pos0
      (𝓝 (a * wave p v t)) := by
  apply identify (B := a * wave p (-v) t)
    (show v ≠ 0 by
      have m : 0<p.m := Action.mu_pos p.principal
      intro z; rw [z] at hv; nlinarith)
  have := path_limit.neBot
  apply (residual hp ha hv ht (tendsto_const_nhds (x := a)) b).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have z := ((ends hp ht (mem_Ioi.mp hk) b).const_mul a).congr (fun w => (h k hk w).symm)
  rw [extract,z.limUnder_eq]
  simp only [centered,physical,initial,pair,show endline p b t k = (fun w => lineAt w p (ray k) false b t) from rfl]
  ring
end MWZ.Attach
