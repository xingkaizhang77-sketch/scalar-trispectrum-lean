module
public import MWZ.ExchangeDiffTransfer
public import MWZ.HardPairLimit
/-! A compact hard band and momentum conservation are sufficient.
The frequency u used to probe the central propagator can be varied
without changing any of the four external vectors. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralDiff
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.ExchangeDiff
open MWZ.Window.Late (Band HardBand)

open MWZ.Window.Split

def Config (d D : ℝ) (K : Mom) :=
  HardBand d D K ∧ K 0 + K 1 + (K 2 + K 3) = 0 ∧ mag (K 0+K 1) < d/24

def remainder (w : Cutoffs) (p : Model) (K : Mom) (u e : ℝ) :=
  limUnder atBot (fun x => Sample.error p K u e 0 (Sector.clip w x))

variable {d D θ u e : ℝ} {K : Mom}

lemma Config.route (cfg : Config d D K) {i : Item} (hi : i∈collapsed) :
    Config d D (i.reroute K) := by
  have r := (Window.Late.routes i hi).1
  obtain ⟨k,l⟩ := Window.Late.permute r cfg.1 cfg.2.1 rfl
  refine ⟨k,?_,l.trans_lt cfg.2.2⟩
  have m := cfg.2.1
  rcases i with ⟨b,q,c⟩
  simp only [plain,pairB,pairC,List.nil_append,List.cons_append,List.mem_cons,
    List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Item.reroute,List.getD] <;> exact (Eq.trans (by abel) m)

lemma Config.legal (cfg : Config d D K) (hd : 0<d) : LogPlane.legal K :=
  fun _ hi => hd.trans_le (cfg.1 _ hi).1

lemma Config.gaps (cfg : Config d D K) :
    mag (K 1) ≤ mag (K 0)+d/24 ∧ mag (K 3) ≤ mag (K 2)+d/24 := by
  obtain ⟨j,l⟩ := both_pairs K cfg.2.1
  constructor <;> linarith [(abs_le.mp j).1,(abs_le.mp l).1,cfg.2.2]

lemma Config.room (cfg : Config d D K) (hd : 0<d) (sm : u≤d/4) : Room K u := by
  exact ⟨cfg.legal hd,by linarith [cfg.gaps.1,(cfg.1 0 (by decide)).1],
    by linarith [cfg.gaps.2,(cfg.1 2 (by decide)).1]⟩

lemma Config.fits (cfg : Config d D K) (hd : 0<d) (sm : u≤d/4) : Fits K u :=
  ⟨cfg.legal hd,fun _ hi => (cfg.route hi).room hd sm⟩

lemma axis (w : Cutoffs) (h : Allowed θ θ) (p : Model) (hd : 0<d)
    (cfg : Config d D K) (hu : 0<u) (sm : u≤d/4) (he : 0<e) :
    Tendsto (Sector.start w p K u e 0) atBot (𝓝 (Sector.sum w θ p K u e 0 collapsed)) := by
  rw [Pure.real w p (Action.mu_pos p.principal).ne' hu (cfg.fits hd sm) h he le_rfl]
  exact Sector.real_limit w p hu (cfg.legal hd) he le_rfl

lemma ray_limit (w : Cutoffs) (h : Allowed θ θ) (p : Model) (hd : 0<d)
    (cfg : Config d D K) (hu : 0<u) (sm : u≤d/4) (he : 0≤e) :
    Tendsto (fun x => LogPlane.channel (ray (clip w x) θ) p K u e 0 collapsed)
      atBot (𝓝 (Sector.sum w θ p K u e 0 collapsed)) :=
  Pure.limit w p (Action.mu_pos p.principal).ne' hu (cfg.fits hd sm) h he le_rfl

end MWZ.GeneralDiff
