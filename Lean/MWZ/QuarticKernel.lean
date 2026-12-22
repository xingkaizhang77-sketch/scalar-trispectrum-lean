module
public import MWZ.QuarticModes
/-! All four attachments in diagram (d), with both small legs kept at finite momentum. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}


def G (p : Model) (a : Bool) (k t : ℝ) := Triad.physical p a t k
def H (a : Bool) := L a 1
def M (p : Model) := External.particular p 1
def C (p : Model) (a : Bool) := 2 * Moving.phase a * (I*p.α/(p.Λ:ℂ)^3)
def weight (p : Model) (a : Bool) (t : ℝ) :=
  C p a * Bulk.power (ix p.l) t * Bulk.power (-4) t

def kernel (p : Model) (a : Bool) (k t : ℝ) :=
  weight p a t * (G p a k t * L a k t * (H a t * H a t) +
    G p a 1 t * H a t * (L a k t * L a k t))

def base (p : Model) (a : Bool) (t : ℝ) :=
  weight p a t * (M p t * N * (H a t * H a t) + G p a 1 t * H a t * (N * N))

def env (p : Model) (a : Bool) (v t : ℝ) :=
  weight p a t * (A p v * Bulk.power (Δ v) t * N * (H a t * H a t))

def err (p : Model) (P : Bool → Wave) (a : Bool) (k t : ℝ) :=
  weight p a t * (E p P a k t * N * (H a t * H a t) +
    D p a k t * (G p a k t * (H a t * H a t) +
      G p a 1 t * H a t * (L a k t + N)))

variable (a : Bool) (hp : External.Physical p P)

lemma L_limit (t : ℝ) : Tendsto (fun k => L a k t) pos0 (𝓝 N) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have z : Tendsto (fun k : ℝ => k^2*t^2/4) pos0 (𝓝 0) := by
    have h : Tendsto (fun k : ℝ => k) pos0 (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((h.pow 2).mul_const (t^2)).div_const 4)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
  filter_upwards [self_mem_nhdsWithin] with k hk using L_error a hk t

include hp in
lemma split (hk : 0<k) (ht : t<0) :
    kernel p a k t = base p a t + R p k *
      (tone p.m k * env p a p.m t + tone (-p.m) k * env p a (-p.m) t + err p P a k t) := by
  have z : G p a k t = R p k * (A p p.m * tone p.m k * Bulk.power (Δ p.m) t +
      A p (-p.m) * tone (-p.m) k * Bulk.power (Δ (-p.m)) t + E p P a k t) + M p t := by
    rw [G,Triad.physical_eq hp a ht hk,External.expand _ _ _ hk ht,Fintype.sum_bool]
    rfl
  have y : R p k * D p a k t = L a k t - N := mul_div_cancel₀ _ (R_ne p hk)
  unfold kernel base env err
  linear_combination weight p a t * N * (H a t * H a t) * z -
    weight p a t * (G p a k t * (H a t * H a t) + G p a 1 t * H a t * (L a k t + N)) * y
end MWZ.Quartic
