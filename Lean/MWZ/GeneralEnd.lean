module
public import MWZ.GeneralMixLimits
/-! Linear subtraction at a single hard end. The two reference placements
use each hard line at its own energy. Retain both finite corrections,
including the full unequal-energy mixed current. No fitted value or
asymptotic coefficient enters the regulated expression. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.General
open MWZ.Window MWZ.Window.Split MWZ.External MWZ.Spectrum MWZ.FiniteCollapsed
open MWZ.Moving (Block)

def baseReg (p : Model) (j : Vec) (q a : Bool) (v : ℝ) :=
  observation (fun w => Local.fp p (-j) j q w a v)

def average2 (x y : ℂ) := (1/2:ℂ)*(x+y)

def directChange (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : InIn.Reg := fun e r =>
  directReg p i j q a v e r -
    average2 (directReg p (-j) j q a v e r) (directReg p (-i) i q a v e r)

def response (p : Model) (i j : Vec) (q a : Bool) (v : ℝ) : InIn.Reg := fun e r =>
  average2 (baseReg p j q a v e r) (baseReg p i q a v e r) +
    directChange p i j q a v e r +
    mixDifference p i j q a v e + mixDifference p j i q a v e

def side (p : Model) (i j : Vec) (q : Bool) : Block :=
  fun a v => SK.abel (response p i j q a v)

variable {p : Model} {P : Bool → Wave} (hp : Physical p P) (ha : p.α ≠ 0)
  {R : ℝ} {i j : ℝ → Vec} {r : Vec} (hR : 0<R)
  (hi : Tendsto (fun u => mag (i u)) pos0 (𝓝 R))
  (hj : Tendsto (fun u => mag (j u)) pos0 (𝓝 R))
  (hs : Tendsto (fun u => mag (i u+j u)) pos0 (𝓝 0)) (hr : mag r=R)
  (q a u : Bool) (v : ℝ)

lemma dot_limit (hi : Tendsto (fun u => mag (i u)) pos0 (𝓝 R))
    (hj : Tendsto (fun u => mag (j u)) pos0 (𝓝 R))
    (hs : Tendsto (fun u => mag (i u+j u)) pos0 (𝓝 0)) :
    Tendsto (fun u => scalar (i u) (j u)) pos0 (𝓝 (-R^2)) := by
  have h := (((hs.pow 2).sub (hi.pow 2)).sub (hj.pow 2)).div_const 2
  rw [show ((0:ℝ)^2-R^2-R^2)/2= -R^2 by ring] at h
  apply h.congr
  intro t
  simp only [mag_square,scalar,Pi.add_apply]
  apply (div_eq_iff (by norm_num : (2:ℝ)≠0)).mpr
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

def Solved (F : ℝ → InIn.Reg) (z : ℂ) : Prop :=
  (∀ᶠ k in pos0, Evaluates (F k) (SK.abel (F k))) ∧ Tendsto (fun k => SK.abel (F k)) pos0 (𝓝 z)

lemma solve {F : ℝ → InIn.Reg} {L : ℝ → ℂ} {z : ℂ}
    (h : ∀ᶠ k in pos0, Evaluates (F k) (L k)) (g : Tendsto L pos0 (𝓝 z)) :
    Solved F z := by
  refine ⟨h.mono fun _ t => by rw [SK.abel_eq t]; exact t, g.congr' ?_⟩
  exact h.mono fun _ t => (SK.abel_eq t).symm

namespace Solved
variable {F G : ℝ → InIn.Reg} {x y : ℂ}
lemma add (h : Solved F x) (g : Solved G y) :
    Solved (fun k e r => F k e r + G k e r) (x+y) :=
  solve ((h.1.and g.1).mono fun _ u => u.1.add u.2) (h.2.add g.2)

lemma sub (h : Solved F x) (g : Solved G y) :
    Solved (fun k e r => F k e r - G k e r) (x-y) := by
  refine solve ?_ (h.2.sub g.2)
  filter_upwards [h.1,g.1] with k b c
  simpa only [neg_one_mul,sub_eq_add_neg] using b.add (c.scale (-1))

lemma mid (h : Solved F x) (g : Solved G x) :
    Solved (fun k e r => average2 (F k e r) (G k e r)) x := by
  have b := h.add g
  have c := b.2.const_mul (1/2:ℂ)
  rw [show (1/2:ℂ)*(x+x) = x by ring] at c
  exact solve (b.1.mono fun _ y => y.scale _) c

lemma inner {G : ℝ → Wave} (h : ExchangeAbel.Reads G x) :
    Solved (fun k e _ => G k e) x := by
  obtain ⟨L,h,t⟩ := h
  apply solve _ t
  exact h.mono fun _ l => ⟨_, fun _ _ => tendsto_const_nhds,l⟩
end Solved

include hR hi hr in
lemma base_limit (p : Model) :
    Solved (fun k => baseReg p (i k) q a (index p.m u)) (Moving.out p r q a (index p.m u)) := by
  refine solve (L:= fun k => Moving.out p (i k) q a (index p.m u)) ?_ ?_
  · filter_upwards [hi.eventually (lt_mem_nhds hR)] with k h
    exact (Local.read_fp p (-(i k)) (i k) q h (mag_flip _) (neg_add_cancel _) a u).2
  simp only [Moving.out,Moving.size,hr]
  have b := continuous_ofReal.continuousAt.tendsto.comp hi
  have l := ofReal_ne_zero.mpr hR.ne'
  have m : Tendsto (fun k => extNorm (mag (i k))) pos0 (𝓝 (extNorm R)) :=
    tendsto_const_nhds.div ((b.pow 3).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero _ l))
  have c (z : ℂ) := ((hasDerivAt_id' (2*(R:ℂ))).cpow_const (c:=z)
    (mem_slitPlane_iff.mpr (.inl (by simp [hR])))).continuousAt.tendsto.comp (b.const_mul 2)
  exact (((m.pow 2).mul (c _)).const_mul _).mul_const _

include hR hi hj hs in
lemma dir_limit (p : Model) :
    Solved (fun k => directReg p (i k) (j k) q a v) (momentValue p q a v R R (-R^2)) := by
  apply solve _ (direct_cont p q a v hR hi hj (dot_limit hi hj hs))
  filter_upwards [hi.eventually (lt_mem_nhds hR), hj.eventually (lt_mem_nhds hR)] with k x y
  exact projected_direct p x y q a v

include hR hi in
lemma ref_limit (p : Model) :
    Solved (fun k => directReg p (-(i k)) (i k) q a v) (momentValue p q a v R R (-R^2)) := by
  apply dir_limit (i:=fun k => -(i k)) hR _ hi _ q a v p
  · simpa only [mag_flip] using hi
  · simp only [neg_add_cancel,show mag (0:Vec)=0 by simp [mag,scalar]]
    exact tendsto_const_nhds

include hp ha hR hi hj hs hr in
theorem branch :
    Solved (fun k => response p (i k) (j k) q a (index p.m u))
      (Moving.out p r q a (index p.m u)) := by
  let y := index p.m u
  have f := (base_limit hR hj hr q a u p).mid (base_limit hR hi hr q a u p)
  have d := (dir_limit hR hi hj hs q a y p).sub
    ((ref_limit hR hj q a y p).mid (ref_limit hR hi q a y p))
  have t := ((f.add d).add (Solved.inner (compare_both hp ha hR hi hj q a y).2)).add
    (Solved.inner (compare_both hp ha hR hj hi q a y).2)
  simpa only [sub_self,add_zero] using! t

end MWZ.General
