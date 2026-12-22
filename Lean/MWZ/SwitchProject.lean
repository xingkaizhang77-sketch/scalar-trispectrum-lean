module
public import MWZ.SwitchSample
/-! Resolve the s-independent and both s-dependent sectors by physical
momentum sampling. The constant sector includes the actual ordering. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e : ℝ)

open MWZ.Angle MWZ.Moving MWZ.FiniteCollapsed

lemma pair_step {u v : ℕ} (F : Weight u) (G : Weight v) (i : Fin u) (j : Fin v) (f b : Bool)
    (hs : 0<s) :
    pair w e F G i j f (shift p.m s) p.m true b = - pair w e F G i j f s p.m true b := by
  have hm : 0<p.m := Action.mu_pos p.principal
  cases b <;> simp only [pair,joinedAt,ite_true,step_amp hm hs,Bool.false_eq_true,ite_false]
  all_goals ring_nf
  all_goals rw [I_sq]; ring

lemma piece_step (b : Bool) (hs : 0<s) :
    piece w p e k (shift p.m s) true b = -piece w p e k s true b := by
  have z (L : List Item) : (L.map (fun _ => (0:ℂ))).sum = 0 := by
    induction L <;> simp_all only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,zero_add]
  rw [piece,piece,eq_neg_iff_add_eq_zero,← List.sum_map_add,← z collapsed]
  congr 1
  apply List.map_congr_left
  intro a _
  generalize a.d = t
  cases t with
  | c x y d => cases d <;> simp only [entry,pair_step w p e _ _ _ _ _ _ hs,neg_add_cancel,zero_add]
  | _ => simp only [entry,pair_step w p e _ _ _ _ _ _ hs,neg_add_cancel,zero_add]

def bothSoft (k : Mom) (s : ℝ) := ∑ u : Bool, piece w p e k s true u
def independent (k : Mom) := (∑ u : Bool, piece w p e k 1 false u) + ordered w p e k
lemma roll (hs : 0<s) :
    together w p e k (shift p.m s) = independent w p e k - bothSoft w p e k s := by
  simp only [together,fourTerms,independent,bothSoft,piece_step w p e _ hs,Finset.sum_neg_distrib]
  abel

lemma initial :
    together w p e k s = independent w p e k + bothSoft w p e k s := by
  unfold together fourTerms independent bothSoft
  abel

def read (X : ℝ → Mom) (s : ℝ) :=
  samples p.m s fun t => Tilt.channel p (X t) (mode t p.m) e collapsed w

variable {X : ℝ → Mom}
lemma exact_difference (hs : 0<s) (hd : 0<d) (B : HardBand d D k)
    (C : k 0+k 1+(k 2+k 3)=0)
    (h : ∀ t ∈ locs p.m s, Aligned (X t) k t) :
    read w p e X s - together w p e k s =
      samples p.m s (fun t => Tilt.error p (X t) t e w) := by
  rw [← channel w p e hs hd B C,← interpolate w p e X k hs h]
  simp only [read,sample,samples,Tilt.error]
  ring
end MWZ.Switch
