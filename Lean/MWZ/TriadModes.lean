module
public import MWZ.TriadSoft
/-! Each coefficient is obtained on either contour branch from the
same physical massive mode. -/
open Complex Filter Set Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Triad
open MWZ.Spectrum MWZ.External MWZ.Window MWZ.FiniteCollapsed Clock.Bulk.SoftRetarded
variable {p : Model} {P : Bool → Wave} {v k t : ℝ} (hp : Physical p P) (ha : p.α ≠ 0)
    (hv : v^2 = p.m^2) (b : Bool) (ht : t<0)

lemma same_mass {m v : ℝ} (h : v^2 = m^2) (k : ℝ) :
    BD.Schlafli.mode k v = BD.Schlafli.mode k m := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl|rfl
  · rfl
  funext t
  simp only [BD.Schlafli.mode,BD.Schlafli.outgoing,BD.Schlafli.continuation,neg_neg]
  ring

include hp ha hv ht
theorem resolve (hk : 0<k) :
    centered p b t k = (tone v k*(Triad.factor p v * Bulk.power (Δ v) t) +
      tone (-v) k*(Triad.factor p (-v) * Bulk.power (Δ (-v)) t)) +
      softError p.l p.m p.c (P b) k t := by
  have z : pref p ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne')
  rw [centered_eq hp b ht hk,expand _ _ _ hk ht,softError_eq _ _ _ _ hk ht,div_eq_iff z]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h|h <;>
    simp only [h,neg_neg,Fintype.sum_bool,index,ite_true,Bool.false_eq_true,ite_false,
      tone,External.channel,Triad.factor] <;> ring

theorem coefficient :
    Tendsto (sample v (centered p b t)) pos0 (𝓝 (Triad.factor p v * Bulk.power (Δ v) t)) := by
  have m := Action.mu_pos p.principal
  apply identify (B := Triad.factor p (-v) * Bulk.power (Δ (-v)) t)
    (show v ≠ 0 by intro g; rw [g] at hv; change 0<p.m at m; nlinarith)
  apply (soft_limit p.l p.m p.c (hp.asymptote b) ht).congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [resolve hp ha hv b ht hk,add_sub_cancel_left]

lemma source_eq : Triad.source p v b t = Triad.factor p v * Bulk.power (Δ v) t :=
  (coefficient hp ha hv b ht).limUnder_eq
end MWZ.Triad
