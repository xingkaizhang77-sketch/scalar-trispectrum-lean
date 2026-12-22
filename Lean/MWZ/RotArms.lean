module
public import MWZ.RotGreen
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Late endpoint on the real closed contour. The same upper end b is
used on both branches. No finite parts, soft limits or analytic continuation. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SoftRetarded
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Late


structure W where
  f : Wave
  reg : Reg f
  bd : bounded f

def fixed (c : ℂ) : W := ⟨fun _ => c, continuousOn_const, bconst c⟩
def W.times (u v : W) : W := ⟨fun x => u.f x*v.f x, u.reg.mul v.reg,bmul u.bd v.bd⟩

structure Q (z : ℂ) extends W where
  jet : quad (fun t => f t-z)

lemma Q.edge {z : ℂ} (v : Q z) : Edge v.f z := edge_zero.mp (qEdge v.jet)
def qone : Q 1 := ⟨fixed 1, by
  apply IsBigO.of_bound 1
  filter_upwards with t
  simp [fixed, sq_nonneg]⟩
def Q.prod {z w : ℂ} (u : Q z) (v : Q w) : Q (z*w) :=
  ⟨u.toW.times v.toW, by
    apply ((quad.times u.jet v.bd).add (v.jet.const_mul_left z)).congr_left
    intro t
    simp only [W.times]
    ring⟩
def Q.insert (u : Q 0) (v : W) : Q 0 :=
  ⟨u.toW.times v, by simpa [W.times] using quad.times u.jet v.bd⟩

/-- A summand has one factor depending on the common cutoff b and two
branch waves depending on the attachment time x. No limit taken inside. -/
inductive Packet
| atom (B f g : W)
| join (p q : Packet)

def Packet.atSK : Packet → Bool → ℝ → Wave
| .atom B f g,s,b => fun t => B.f b * (if s then f else g).f t
| .join p q,s,b => fun t => p.atSK s b t + q.atSK s b t

def Packet.diag (p : Packet) : Wave := fun t => p.atSK true t t
lemma Packet.reg (p : Packet) : Reg p.diag := by
  induction p with
  | atom b f g => exact b.reg.mul f.reg
  | join p q hp hq => exact hp.add hq

variable {k m a : ℝ} {z : ℂ}
def modulate (l : ℝ) (u : Q z) : Wave := fun t => power (ix l) t*u.f t
lemma rmod (l : ℝ) (u : Q z) : Reg (modulate l u) := (oscGood l).1.mul u.reg
lemma residual (k l m : ℝ) (u : Q z) :
    quad (modulate l u - forcing k l m 1 z) := by
  have ht : quad (fun x => (x:ℂ)^2) := by
    apply IsBigO.of_bound 1
    exact .of_forall fun x => by simp
  apply (bounded.times (oscGood l).2
    (u.jet.sub (ht.const_mul_left ((k:ℂ)^2*weight l m 1 z)))).congr_left
  intro x
  simp only [Pi.sub_apply,modulate,forcing]
  ring

def turn (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0) (l : ℝ) (u : Q z) :
    {v : W // Edge v.f (weight l m 1 z)} := by
  let f := modulate l u
  let v := fun t => power (ix (-l)) t * plus L a t f f t
  have e : Edge v (weight l m 1 z) := by
    have p := latest_line L (particular k l m 1 z) hm (rmod l u) (rmod l u)
      (residual k l m u) (residual k l m u) ha
    have e := (oscGood (-l)).2.mul p
    simp only [one_mul] at e
    apply e.congr' _ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with x hx
    dsimp only [v,f,particular]
    rw [mul_sub,demodulate _ _ _ _ x hx]
  exact ⟨⟨v,(oscGood (-l)).1.mul (lineReg L (rmod l u) (rmod l u) ha),e.bd⟩,e⟩

def oscMode {v d : Wave} (h : Free k (Δ m) v d) (hm : m ≠ 0) (l : ℝ) :
    {u : W // Edge u.f 0} := by
  have e := (oscGood (-l)).2.mul (edge_zero.mp (modeSize h hm))
  simp only [one_mul] at e
  have j := edge_zero.mpr e
  exact ⟨⟨_,(oscGood (-l)).1.mul (show Reg v from fun x hx =>
    (h.d x hx).continuousAt.continuousWithinAt),j.bd⟩,j⟩

def remInt {v d : Wave} (h : Free k (Δ m) v d) (hm : m ≠ 0) (ha : a < 0)
    (l : ℝ) (u w : Q z) : W := by
  have e : Small (modulate l u - modulate l w) :=
    ⟨(rmod l u).sub (rmod l w), by
      apply ((residual k l m u).sub (residual k l m w)).congr_left
      intro t
      simp only [Pi.sub_apply,sub_sub_sub_cancel_right]⟩
  have r := integratedSmall h hm e ha
  exact ⟨_,r.1,r.2⟩

/-- The SK convolution distributed over a separable cutoff coefficient.
The two remainder terms use the actual branch difference. -/
def line (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0) (l : ℝ)
    (B : W) (u v : Q z) : Packet :=
  .join (.atom B (turn L hm ha l u).val (turn L hm ha l v).val)
    (.join (.atom (B.times (remInt L.hu hm ha l u v)) (oscMode L.hv hm l).val (fixed 0))
           (.atom (B.times (remInt L.hv hm ha l u v)) (fixed 0) (oscMode L.hu hm l).val))

lemma line_edge (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0) (l : ℝ)
    (u v : Q z) : Edge (line L hm ha l (fixed 1) u v).diag (weight l m 1 z) := by
  have p := (oscMode L.hv hm l).property
  have b := (remInt L.hu hm ha l u v).bd.mul (edge_zero.mp p)
  simp only [one_mul] at b
  have r := (turn L hm ha l u).property.add (edge_zero.mpr b)
  simpa only [Edge,Packet.diag,line,Packet.atSK,W.times, fixed,ite_true,one_mul,mul_zero,add_zero]
    using r

lemma line_zero (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0) (l : ℝ)
    (B : W) (u v : Q 0) : Edge (line L hm ha l B u v).diag 0 := by
  have p : Edge (line L hm ha l (fixed 1) u v).diag 0 := by
    simpa [SoftRetarded.weight] using line_edge L hm ha l u v
  have e := B.bd.mul (edge_zero.mp p)
  simp only [one_mul] at e
  apply edge_zero.mpr
  apply e.congr_left
  intro x
  simp only [Packet.diag,line,Packet.atSK,W.times,fixed,ite_true,one_mul,mul_zero,add_zero]
  ring

def attach (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0) (l : ℝ)
    (u v : Q 0) : Packet → Packet
| .atom B f g => line L hm ha l B (u.insert f) (v.insert g)
| .join p q => .join (attach L hm ha l u v p) (attach L hm ha l u v q)

theorem attach_edge (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0) (l : ℝ)
    (u v : Q 0) (p : Packet) : Edge (attach L hm ha l u v p).diag 0 := by
  induction p with
  | atom B f g => exact line_zero L hm ha l B (u.insert f) (v.insert g)
  | join p q hp hq =>
    have r := hp.add hq
    rw [add_zero] at r
    exact r
end MWZ.Late
