module
public import MWZ.SwitchProject
/-! The window is arbitrary and may expand during the soft limit.
In each sample set both the window and the regulator are identical.
Use the complete soft Hankel propagator in the sampled channel. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Switch
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e : ℝ)

open MWZ.Angle MWZ.Moving MWZ.Spectrum MWZ.FiniteCollapsed
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a : ℝ} (H : Family Y X a d D)
  {ι : Type} {l : Filter ι} {E S : ι → ℝ} (soft : Tendsto S l pos0)
  (limit : ∀ᶠ x in l, 0<E x ∧ E x ≤ 1)
  (rate : Tendsto (fun x => Tilt.rate (S x) (E x)) l (𝓝 0)) (W : ι → Cutoffs)

structure Sampling (f : ℝ → ℝ) : Prop where
  soft : Tendsto f pos0 pos0
  relative : ∃ c : ℝ, ∀ x, f x = x*c

lemma next {f : ℝ → ℝ} (h : Sampling f) (m : ℝ) :
    Sampling (fun x => shift m (f x)) := by
  obtain ⟨c,b⟩ := h.relative
  exact ⟨(Probe.scale m).comp h.soft,c*Real.exp (Real.pi/(2*m)),
    fun x => by rw [Moving.shift,b,mul_assoc]⟩

include H soft limit rate in
lemma small {f : ℝ → ℝ} (z : Sampling f) :
    Tendsto (fun x => Tilt.error p (X (f (S x))) (f (S x)) (E x) (W x)) l (𝓝 0) := by
  obtain ⟨C,_,t⟩ := Tilt.uniform p H.lower H.upper
  obtain ⟨c,b⟩ := z.relative
  have s := rate.const_mul (C*c^2)
  rw [mul_zero] at s
  apply squeeze_zero_norm' _ s
  filter_upwards [limit,(z.soft.comp soft).eventually (Tilt.physical H),
    (z.soft.comp soft).eventually self_mem_nhdsWithin] with x he l hf
  have n := (t _ he.1 he.2 _ (mem_Ioi.mp hf) _ l.1 l.2.1 l.2.2).finite (W x)
  exact n.trans_eq (by simp only [Function.comp_apply];rw [b (S x),Tilt.rate,Tilt.rate];ring)

include H soft limit rate in
theorem raw {f : ℝ → ℝ} (z : Sampling f) :
    Tendsto (fun x => read (W x) p (E x) X (f (S x)) -
      together (W x) p (E x) (X 0) (f (S x))) l (𝓝 0) := by
  have u := next (next z p.m) p.m
  have v := next (next u p.m) p.m
  have t := (((small p H soft limit rate W v).sub ((small p H soft limit rate W u).const_mul
    ((gain p.m:ℂ)^2+(gain p.m:ℂ)^4))).add
      ((small p H soft limit rate W z).const_mul ((gain p.m:ℂ)^6))).div_const (den p.m)
  simp only [mul_zero,sub_zero,add_zero,zero_div] at t
  apply t.congr'
  filter_upwards [(z.soft.comp soft).eventually (nearby p.m (data H)),(z.soft.comp soft).eventually self_mem_nhdsWithin]
    with x m n
  change 0 < f (S x) at n
  rw [exact_difference _ _ _ (mem_Ioi.mp n) H.lower H.refband
    (by rw [H.zero.1,H.zero.2,add_zero])
    (fun t ht => (m t (List.mem_append_left _ ht)).2.2.2.2)]
  rfl

def channelPart (w : Cutoffs) (p : Model) (e : ℝ) (X : ℝ → Mom) (s : ℝ)
    (b : Bool) :=
  (read w p e X s + (if b then -1 else 1) *
    read w p e X (shift p.m s)) / 2

include H soft limit rate in
theorem extraction (b : Bool) :
    Tendsto (fun s => channelPart (W s) p (E s) X (S s) b -
      (if b then bothSoft (W s) p (E s) (X 0) (S s) else independent (W s) p (E s) (X 0)))
      l (𝓝 0) := by
  have j : Sampling (fun s => s) := ⟨tendsto_id,1,fun x => (mul_one x).symm⟩
  have v := (((raw p H soft limit rate W j).add
    ((raw p H soft limit rate W (next j p.m)).const_mul (if b then (-1:ℂ) else 1)))).div_const (2:ℂ)
  rw [mul_zero,add_zero,zero_div] at v
  apply v.congr'
  filter_upwards [soft.eventually self_mem_nhdsWithin] with s hs
  rw [channelPart,roll _ _ _ (mem_Ioi.mp hs),initial]
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> ring
end MWZ.Switch
