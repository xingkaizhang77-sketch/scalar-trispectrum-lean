module
public import MWZ.QuarticWick
/-! The four attachments share a single mixing integration window, prior to removal. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Quartic
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.Window.Late
set_option maxHeartbeats 1000000
variable {k B e t : ℝ} {p : Model} {P : Bool → Wave}

open Clock.Bulk.SoftRetarded MWZ.FiniteCollapsed
variable {g : Action.Grad} {pot f u : Wave} (h : EOM p g pot f u)
    (hp : External.Physical p P) {i j : Vec} {r s : ℝ}

def packet (p : Model) (z : ℂ) (i j : Vec) (q a : Bool) (t : ℝ) (w : Cutoffs) :=
  leg p z i j q a t w + leg p z i (-j) q a t w +
  leg p z j i q a t w + leg p z j (-i) q a t w

def outer (p : Model) (z : ℂ) (i j : Vec) (q a : Bool) (t : ℝ) :=
  limUnder endFilter (packet p z i j q a t)
def graph (p : Model) (z : ℂ) (i j : Vec) (q : Bool) (e B : ℝ) :=
  total e B (outer p z i j q)

lemma neg_mag (i : Vec) : mag (-i) = mag i := by simp [mag,scalar]
variable (hi : mag i=k) (hj : mag j=1) (hk : 0<k) (ht : t<0)
include h
lemma reversed (a : Bool) (w : Cutoffs) (hs : 0<mag j) :
    conj (leg p (f 0) i j true a t w) = leg p (f 0) i j false (!a) t w := by
  have m : 0<mag (route i j 3) := by simpa [route] using hs
  have z : conj (Bulk.power (-4) t) = Bulk.power (-4) t := by
    simp [Bulk.power,cpow_neg]
  have flip : External.flip ![a] = ![!a] := by ext n;fin_cases n;rfl
  rw [leg,leg,map_mul,map_mul,map_mul,z,Attach.reverseD h m,flip]
  simp

include hp hi hj hk ht
theorem packet_limit (a : Bool) :
    Tendsto (packet p (f 0) i j true a t) endFilter (𝓝 (kernel p a k t)) := by
  have v := (((leg_limit h hp a hi hj hk one_pos ht).add
    (leg_limit h hp a hi ((neg_mag j).trans hj) hk one_pos ht)).add
    (leg_limit h hp a hj hi one_pos hk ht)).add
    (leg_limit h hp a hj ((neg_mag i).trans hi) one_pos hk ht)
  convert v using 2
  · rfl
  unfold kernel side H
  ring

theorem reverse_limit (a : Bool) :
    Tendsto (packet p (f 0) i j false a t) endFilter (𝓝 (conj (kernel p (!a) k t))) := by
  have x := (continuous_star.tendsto _).comp (packet_limit h hp hi hj hk ht (!a))
  apply x.congr'
  filter_upwards with w
  change conj (packet _ _ _ _ _ _ _ _) = _
  simp only [packet,map_add,reversed h _ w (hj.trans_gt one_pos),
    reversed h _ w (hi.trans_gt hk),reversed h _ w ((neg_mag j).trans_gt (hj.trans_gt one_pos)),
    reversed h _ w ((neg_mag i).trans_gt (hi.trans_gt hk)),Bool.not_not]
end MWZ.Quartic
