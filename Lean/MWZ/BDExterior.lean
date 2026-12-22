module
public import MWZ.BDJumps
import all Clock.OuterCutFuture
import all Clock.OuterCutLimit
/-! Outside the mixing interval the two branches have identical outgoing
data and pure vacuum incoming data. Both facts follow from the SK kernels. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge.Raw
variable (P : MWZ.Window.Model) {r m : ℝ} (w : Cutoffs) (K : Kernel r (Δ m))
    (p : MWZ.Window.Vec)
def rev := Bulk.backward (w.window 0 m) K 0

def joined (T y : ℝ) := pieceSum P w K neg pos p T y - pieceSum P w (rev w K) pos neg p T y

def out (A B : ℂ) (x : ℝ) :=
  let Q := freePair K A B
  edge P m (leg r neg) Q.f Q.v x - edge P m (leg r pos) Q.f Q.v x

def incoming (A B : ℂ) (T : ℝ) :=
  -I * Past.initial K A B T - scale P m * OuterCut.initial K A B T

theorem out_zero (A B : ℂ) (hm : m ≠ 0) :
    Tendsto (out P K A B) future (𝓝 0) := by
  have u := OuterCut.control (free_control K.hu hm (-1)).1
  have v := OuterCut.control (free_control K.hv hm (-1)).1
  have f := (u.const_mul_left A).add (v.const_mul_left B)
  have l := (light_jet r (-1) (extNorm r) (by norm_num)).slope
  have j := (light_jet r 1 (extNorm r) (by norm_num)).slope
  have a := (quad.decay (bounded.times f (l.sub j)) m).const_mul I
  have b := (OuterCut.boundary_zero K A B hm).const_mul (scale P m)
  have h := a.sub b
  rw [mul_zero,mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have nx := ofReal_ne_zero.mpr (mem_Iio.mp hx).ne
  simp only [out,edge,leg,neg,pos,freePair,OuterCut.boundary,surface,combined,
    Pi.mul_apply,external,Bulk.logDeriv]
  field_simp
  ring

lemma minus_whole (s : Sign) (r : ℝ) (u : Wave) :
    whole P w r s (fun x => -u x) = -whole P w r s u := by
  have h : InIn.density (fun x => -u x) (src P r s) = fun t => -InIn.density u (src P r s) t := by
    funext; simp [InIn.density,neg_div]
  rw [whole,whole,cu,cu,h,intervalIntegral.integral_neg]
  ring

def A := whole P w r neg K.u - whole P w r pos K.u
def B := whole P w r neg K.v - whole P w r pos K.v
def C := whole P w r neg K.v
def D := -whole P w r pos K.u
def coef (r m : ℝ) := answer P w r m neg - answer P w r m pos

lemma top (y : ℝ) :
    let X := after P w K neg pos
    let Y := after P w (rev w K) pos neg
    edge P m (leg r neg) X.f X.v y - edge P m (leg r pos) Y.f Y.v y =
      out P K (C P w K) (D P w K) y := by
  intro X Y
  have eq : Y.f = X.f ∧ Y.v = X.v := by
    simp only [X,Y,after,freePair,rev,Bulk.backward,minus_whole]
    constructor <;> funext <;> ring
  rw [eq.1,eq.2]
  rfl

lemma bot (T : ℝ) :
    let X := before P w K neg pos
    let Y := before P w (rev w K) pos neg
    edge P m (leg r neg) X.f X.v (-T) - edge P m (leg r pos) Y.f Y.v (-T) =
      incoming P K (A P w K) (B P w K) T := by
  intro X Y
  have eq : Y.f = (fun y => K.u y * B P w K) ∧ Y.v = (fun y => K.du y * B P w K) := by
    simp only [Y,before,freePair,rev,Bulk.backward,minus_whole,B]
    constructor <;> funext <;> ring
  have eq' : X.f = (fun y => K.v y * A P w K) ∧ X.v = (fun y => K.dv y * A P w K) := by
    simp [X,before,freePair,A]
  rw [eq.1,eq.2,eq'.1,eq'.2]
  simp only [incoming,edge,leg,neg,pos,OuterCut.initial,Past.initial]
  ring

theorem finite (hm : m ≠ 0) (hp : MWZ.Window.mag p = r)
    {T y : ℝ} (hT : 0 < T) (hy : y < 0) :
    joined P w K p T y = 1/(P.Λ:ℂ) * (coef P w r m +
      out P K (C P w K) (D P w K) y - incoming P K (A P w K) (B P w K) T) := by
  rw [joined,pieceSum_eq P w K neg pos p hm hp hT hy,
    pieceSum_eq P w (rev w K) pos neg p hm hp hT hy,coef,← top,← bot]
  ring
end MWZ.Original.Bridge.Raw
