module
public import MWZ.MeanTransport
/-! The ordered remainder on a fixed later window in units of its
own hard momentum, before opening the window at either end. -/
open Complex Set Filter Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Mean
open MWZ.Window MWZ.Window.Split MWZ.Order
variable (w : Cutoffs) (p : Model) {i j k l : Vec} {h a : ℝ} (hw : w.a ≤ w.b)
    (hi : 0 < mag i) (hj : 0 < mag j) (hk : 0 < mag k) (hl : 0 < mag l)
    (q : Bool) (ha : a < 0)

def cycle (q : Bool) (h : ℝ) := (h:ℂ)^ix (Split.freq p (!q))

lemma cancel (hh : 0<h) :
    cycle p q h * (h:ℂ)^ix (Split.freq p q) = 1 := by
  rw [cycle,← cpow_add _ _ (ofReal_ne_zero.mpr hh.ne')]
  cases q <;> simp [Split.freq,ix]

lemma unit (hh : 0<h) : ‖cycle p q h‖ = 1 := by
  rw [cycle,norm_cpow_eq_rpow_re_of_pos hh]
  simp [ix]

def static (j k l : Vec) (q : Bool) (z : Tag) :=
  outsideTag w p k l (!q) z (plain p q (mag j))

def testPart (k l : Vec) (z : Tag) (h : ℝ) :=
  outsideTag w p k l (!q) z (normalized w p hi hj q ha h)

def moved (k l : Vec) (z : Tag) (h : ℝ) :=
  if hh : 0 < h then
    outsideTag (resize w hh) p (up h k) (up h l) (!q) z
      (Trace.residual p hi hj q (restrictTo a (h*w.b) ha (mul_neg_of_pos_of_neg hh w.hb)))
  else 0

include hk hl in
lemma rest_small (e : mag i = mag j) (z : Tag) :
    Tendsto (testPart w p hi hj q ha k l z) (𝓝[>] 0) (𝓝 0) := by
  rcases z with x|⟨_|_,y⟩
  · exact zero w p hi hj q ha e 0 (direct_reg w p k l (!q) x)
  · exact zero w p hi hj q ha e 0 (mix_reg w p k l hl (!q) y)
  · exact zero w p hi hj q ha e 0 (mix_reg w p l k hk (!q) y)

include hk hl in
lemma expanded (e : mag i = mag j) (z : Tag) (hh : 0<h) (u : a ≤ h*w.a) :
    outsideTag w p k l (!q) z (zoom w p hi hj q ha h) =
      (h:ℂ)^ix (Split.freq p q)*static w p j k l q z +
        (h:ℂ)^(3/2:ℂ)*testPart w p hi hj q ha k l z h := by
  rcases z with x|⟨_|_,y⟩
  · exact separate w p hi hj q ha e hh u 0 (direct_reg w p k l (!q) x)
  · exact separate w p hi hj q ha e hh u 0 (mix_reg w p k l hl (!q) y)
  · exact separate w p hi hj q ha e hh u 0 (mix_reg w p l k hk (!q) y)

def scale9 (h : ℝ) := (h:ℂ)^3 * (h:ℂ)^(3/2:ℂ)

include hw hk hl in
theorem equation (e : mag i = mag j) (z : Tag) (hh : 0<h) (u : a ≤ h*w.a) :
    moved w p hi hj q ha k l z h =
      (h:ℂ)^3 * static w p j k l q z + scale9 h * (cycle p q h * testPart w p hi hj q ha k l z h) := by
  let c := restrictTo a (h*w.b) ha (mul_neg_of_pos_of_neg hh w.hb)
  have v (b : Bool) : ContinuousOn (Trace.residual p hi hj q c b) (Icc (h*w.a) (h*w.b)) :=
    (residual_cont c p hi hj q b e).mono (Icc_subset_Icc u le_rfl)
  rw [moved,dite_eq_left hh,via w p hh hw hk hl (!q) _ v z]
  change ((h:ℂ)^3 * cycle p q h) * outsideTag w p k l (!q) z (zoom w p hi hj q ha h) = _
  rw [expanded w p hi hj hk hl q ha e z hh u,scale9]
  linear_combination (h:ℂ)^3 * static w p j k l q z * cancel p q hh

include hw hk hl in
theorem ratio (e : mag i = mag j) (z : Tag) :
    Tendsto (fun h => (moved w p hi hj q ha k l z h - (h:ℂ)^3*static w p j k l q z) / scale9 h)
      (𝓝[>] 0) (𝓝 0) := by
  have t := (rest_small w p hi hj hk hl q ha e z).norm
  rw [norm_zero] at t
  apply squeeze_zero_norm' _ t
  filter_upwards [self_mem_nhdsWithin,(towards w.ha).eventually (Ioo_mem_nhdsLT ha)] with h hh u
  have hn := ofReal_ne_zero.mpr (mem_Ioi.mp hh).ne'
  have d : scale9 h ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (cpow_ne_zero_iff.mpr (.inl hn))
  rw [equation w p hw hi hj hk hl q ha e z hh u.1.le,add_sub_cancel_left,
    mul_div_cancel_left₀ _ d,norm_mul,unit p q hh,one_mul]
end MWZ.Mean
