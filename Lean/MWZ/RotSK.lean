module
public import MWZ.RotArms
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Late endpoint on the real closed contour. The same upper end b is
used on both branches. No finite parts, soft limits or analytic continuation. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SoftRetarded
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Late


/-- Unexpanded SK convolution. Both branches end at b, even for a nested line. -/
abbrev Raw := Bool → ℝ → Wave
variable {k m a b x : ℝ} {z : ℂ} {f g u du : Wave}
def sk (L : Kernel k (Δ m)) (a l : ℝ) (F G : Wave) (s : Bool) (b x : ℝ) : ℂ :=
  power (ix (-l)) x * (if s then SoftRetarded.plus L a b F G x
    else SoftRetarded.minus L a b F G x)

def agrees (p : Packet) (w : Raw) : Prop :=
  ∀ (s : Bool) {b x : ℝ}, b < 0 → x < 0 → p.atSK s b x = w s b x

def J (u f : Wave) (a b : ℝ) := ∫ t in a..b, density u f t
lemma Jreg (hu : Free k (Δ m) u du) (hf : Reg f) (ha : a < 0) (hb : b < 0) :
    IntervalIntegrable (density u f) volume a b :=
  ((density_cont hu hf).mono (negInterval ha hb)).intervalIntegrable

lemma Jdiff (hu : Free k (Δ m) u du) (hf : Reg f) (hg : Reg g) (ha : a < 0) (hb : b < 0) :
    J u (f-g) a b = J u f a b - J u g a b := by
  unfold J
  rw [← intervalIntegral.integral_sub (Jreg hu hf ha hb) (Jreg hu hg ha hb)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [density,Pi.sub_apply,mul_sub,sub_div]

lemma Jplus (hu : Free k (Δ m) u du) (hf : Reg f) (hg : Reg g) (ha : a < 0) (hb : b < 0) :
    J u (fun t => f t+g t) a b = J u f a b + J u g a b := by
  unfold J
  rw [← intervalIntegral.integral_add (Jreg hu hf ha hb) (Jreg hu hg ha hb)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [density,mul_add,add_div]

lemma Jsplit (hu : Free k (Δ m) u du) (hf : Reg f) (ha : a < 0) (hb : b < 0) (hx : x < 0) :
    J u f a b = J u f a x + J u f x b :=
  (intervalIntegral.integral_add_adjacent_intervals (Jreg hu hf ha hx) (Jreg hu hf hx hb)).symm

lemma Jscale (u f : Wave) (B : ℂ) (a b : ℝ) :
    J u (fun t => B*f t) a b = B*J u f a b := by
  unfold J
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold density
  ring

lemma line_sk (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0) (l : ℝ)
    (B : W) (U V : Q z) (s : Bool) (hb : b < 0) (hx : x < 0) :
    (line L hm ha l B U V).atSK s b x =
      B.f b * sk L a l (modulate l U) (modulate l V) s b x := by
  have d := Jdiff L.hu (rmod l U) (rmod l V) ha hb
  have e := Jdiff L.hv (rmod l U) (rmod l V) ha hb
  have i := Jsplit L.hu (rmod l U) ha hb hx
  have j := Jsplit L.hv (rmod l V) ha hb hx
  unfold J at d e i j
  cases s <;>
    simp only [line,Packet.atSK,turn,remInt,W.times,oscMode,fixed,sk,ite_true,
      Bool.false_eq_true,ite_false,SoftRetarded.plus,SoftRetarded.minus,
      intervalIntegral.integral_same,Pi.mul_apply,d,e,i,j] <;> ring

lemma sk_add (L : Kernel k (Δ m)) (l : ℝ) (s : Bool) (ha : a < 0) (hb : b < 0) (hx : x < 0)
    {r t : Wave} (hf : Reg f) (hg : Reg g) (hr : Reg r) (ht : Reg t) :
    sk L a l (fun y => f y+r y) (fun y => g y+t y) s b x =
      sk L a l f g s b x + sk L a l r t s b x := by
  have a₁ := Jplus L.hv hf hr ha hx
  have a₂ := Jplus L.hu hf hr hx hb
  have a₃ := Jplus L.hu hg ht ha hb
  have b₁ := Jplus L.hv hf hr ha hb
  have b₂ := Jplus L.hv hg ht hx hb
  have b₃ := Jplus L.hu hg ht ha hx
  unfold J at *
  cases s <;> simp only [sk,ite_true,Bool.false_eq_true,ite_false,
    SoftRetarded.plus,SoftRetarded.minus,a₁,a₂,a₃,b₁,b₂,b₃] <;> ring

lemma sk_scale (L : Kernel k (Δ m)) (l : ℝ) (s : Bool) (B : ℂ) :
    sk L a l (fun y => B*f y) (fun y => B*g y) s b x = B*sk L a l f g s b x := by
  have h := Jscale
  unfold J at h
  cases s <;> simp only [sk,ite_true,Bool.false_eq_true,ite_false,
    SoftRetarded.plus,SoftRetarded.minus,h] <;> ring

lemma Packet.rat (p : Packet) (s : Bool) (b : ℝ) : Reg (p.atSK s b) := by
  induction p with
  | atom B F G => exact (if s then F else G).reg.const_mul _
  | join p q hp hq => exact hp.add hq

def graft (L : Kernel k (Δ m)) (a l : ℝ) (U V : Q 0) (p : Raw) : Raw :=
  fun s b x => sk L a l (fun y => modulate l U y*p true b y)
    (fun y => modulate l V y*p false b y) s b x

theorem attach_sk (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0) (l : ℝ)
    (U V : Q 0) (p : Packet) : agrees (attach L hm ha l U V p) (graft L a l U V p.atSK) := by
  intro s b x hb hx
  induction p with
  | atom B F G =>
    rw [attach,line_sk _ _ _ _ _ _ _ _ hb hx,← sk_scale]
    unfold graft
    congr 1 <;> funext y <;>
      simp only [modulate,Q.insert,W.times,Packet.atSK,ite_true,Bool.false_eq_true,ite_false] <;> ring
  | join p q hp hq =>
    simp only [attach,Packet.atSK,hp,hq]
    unfold graft
    erw [← sk_add L l s ha hb hx ((rmod l U).mul (p.rat true b)) ((rmod l V).mul (p.rat false b))
      ((rmod l U).mul (q.rat true b)) ((rmod l V).mul (q.rat false b))]
    simp only [Pi.mul_apply,mul_add]


lemma Jeq (u : Wave) (ha : a < 0) (hb : b < 0) (h : EqOn f g (Iio 0)) :
    J u f a b = J u g a b := by
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [density,h (negInterval ha hb ht)]

lemma graft_agrees (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0) (l : ℝ)
    (U V : Q 0) (p : Packet) {w : Raw} (h : agrees p w) :
    agrees (attach L hm ha l U V p) (graft L a l U V w) := by
  intro s b x hb hx
  rw [attach_sk L hm ha l U V p s hb hx]
  have hi (Y : Q 0) (v : Bool) : EqOn (fun t => modulate l Y t*p.atSK v b t)
      (fun t => modulate l Y t*w v b t) (Iio 0) := by
    intro t ht
    simp only [h v hb ht]
  have H := @Jeq
  unfold J at H
  cases s <;> simp only [graft,sk,ite_true,ite_false,Bool.false_eq_true,SoftRetarded.plus,
    SoftRetarded.minus,H L.v ha hx (hi U true),H L.u hx hb (hi U true),
    H L.u ha hb (hi V false),H L.v ha hb (hi U true),H L.v hx hb (hi V false),
    H L.u ha hx (hi V false)]

lemma sk_turn (L : Kernel k (Δ m)) (l : ℝ) (F G : Wave) (a b : ℝ) :
    sk L a l F G true b b = sk L a l F G false b b := by
  simp only [sk,SoftRetarded.plus,SoftRetarded.minus,ite_true,ite_false,Bool.false_eq_true,intervalIntegral.integral_same]
  ring

end MWZ.Late
