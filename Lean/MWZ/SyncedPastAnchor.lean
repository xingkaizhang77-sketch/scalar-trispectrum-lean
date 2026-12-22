module
public import MWZ.SyncedPastTrees
/-! A common initial endpoint at exactly ±θ for all vertices of the
selected A channel. Restore the reference only after removing the past. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC MWZ.LogPlane
variable {a : Bool} {F G : Hol} {r s b : ℝ}
set_option maxHeartbeats 900000

open MWZ.Sector (clip shrink)
open MWZ.ExchangeDiff (surface closing)
variable {K : Mom} {d D θ : ℝ}
def exactA (w : Cutoffs) (p : Model) (K : Mom) (θ s T : ℝ) :=
 LogPlane.channel (sloped (clip w T) θ) p K s 0 0 Window.collapsed

theorem exact_open (w : Cutoffs) (p : Model) (h : θ∈Ioo (0:ℝ) (1/2)) (hd : 0<d)
    (cfg : GeneralDiff.Config d D K) (hs : 0<s) (sm : s≤d/4) :
    Tendsto (exactA w p K θ s) atBot (𝓝 (BDOrderA.full w p K θ s 0)) := by
  have H : Pure.Allowed (6/5*θ) θ := ⟨by linarith [h.1], by linarith [h.2],
    by linarith [h.2, Real.two_le_pi], by linarith,by linarith [h.1]⟩
  have m := (Action.mu_pos p.principal).ne'
  have g := cfg.fits hd sm
  have l := Exact.cutAll w H p m hs g (e:=0) (δ:=0) le_rfl le_rfl (S:=Window.collapsed) (fun _ i => i)
  rw [Pure.slide w p m hs g H le_rfl le_rfl] at l
  apply l.congr'
  filter_upwards [eventually_lt_atBot (6*w.b)] with T ht
  have z : (clip w T).a < 6*(clip w T).b := lt_of_le_of_lt (min_le_left _ _) ht
  exact deform_channel _ p K s 0 0 (min_le_right _ _) _ (Exact.endpoints_exact _ z θ) Window.collapsed

def exactReference (p : Model) (K : Mom) (s θ b : ℝ) :=
 limUnder atTop (fun n => limUnder atBot (exactA (surface (-b)) p K θ (shrink p.m s n)))

def exactRays (p : Model) (K : Mom) (s : ℝ) : Orders.Field := fun θ w =>
   exactA (surface (-w.2)) p K θ s w.1 - exactReference p K s θ w.2

lemma exact_same_A {p : Model} (hd : 0<d) (cfg : GeneralDiff.Config d D K)
   (v : BoundaryAgreement.Fixed p K s) (hb : b∈Ioo (-1:ℝ) 0) :
   Same b (exactRays p K s) (BoundaryAgreement.rays p K s) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with θ h
  have j := v.original θ h.1 (by linarith [h.2])
  have hs := j.actual.2.2
  have sm : s≤d/4 := by linarith [cfg.2.2,j.actual.2.1]
  have u := exact_open (surface (-b)) p h hd cfg hs sm
  have f := j.opening (surface (-b)) 0 le_rfl
  have e : exactReference p K s θ b = BoundaryAgreement.referenceRay p K s θ b := by
    rw [BoundaryAgreement.referenceRay_eq j hb]
    apply Tendsto.limUnder_eq
    apply ((j.projection _ (neg_pos.mpr hb.2) (by linarith [hb.1])).2.congr' ?_)
    filter_upwards [(Sector.shrinking p.m (Action.mu_pos p.principal) hs).eventually
      (Ioo_mem_nhdsGT (by positivity : 0<d/4))] with n hn
    exact (exact_open (surface (-b)) p h hd cfg hn.1 hn.2.le).limUnder_eq.symm
  exact ⟨_, u.sub_const (exactReference p K s θ b), by
    rw [e]
    exact f.sub_const _⟩

end MWZ.SyncedPast
