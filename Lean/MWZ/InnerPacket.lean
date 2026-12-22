module
public import MWZ.StripPaper
/-! Limits as the common endpoint approaches zero at fixed attachment time. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Inner
open MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.FiniteCollapsed
open Clock.Bulk.SoftRetarded

def has (f : Wave) := ∃ z, Tendsto f future (𝓝 z)
variable {f g : Wave}
lemma constant (c : ℂ) : has (fun _ => c) := ⟨c,tendsto_const_nhds⟩
lemma has.add (h : has f) (j : has g) : has (fun b => f b + g b) := by
  obtain ⟨u,H⟩ := h
  obtain ⟨v,J⟩ := j
  exact ⟨u+v,H.add J⟩
lemma has.sub (h : has f) (j : has g) : has (fun b => f b - g b) := by
  obtain ⟨u,H⟩ := h
  obtain ⟨v,J⟩ := j
  exact ⟨u-v,H.sub J⟩
lemma has.mul (h : has f) (j : has g) : has (fun b => f b * g b) := by
  obtain ⟨u,H⟩ := h
  obtain ⟨v,J⟩ := j
  exact ⟨u*v,H.mul J⟩
lemma has.scale (h : has f) (c : ℂ) : has (fun b => c * f b) := (constant c).mul h
lemma has.divide (h : has f) (c : ℂ) : has (fun b => f b / c) := by
  obtain ⟨u,H⟩ := h
  exact ⟨u/c,H.div_const c⟩
lemma has.same (h : has f) (e : ∀ᶠ b in future, f b = g b) : has g := by
  obtain ⟨u,H⟩ := h
  exact ⟨u,H.congr' e⟩
lemma has.out (h : has f) : Tendsto f future (𝓝 (limUnder future f)) := by
  obtain ⟨u,H⟩ := h
  rw [H.limUnder_eq]
  exact H
variable {k m a t v : ℝ} {u du F : Wave}
lemma plain (ha : a<0) (i : IntervalIntegrable F volume a 0) :
    has (fun x => ∫ t in a..x, F t) := by
  have e := (intervalIntegral.continuousWithinAt_primitive (b₀ := 0) (b₁ := a)
    (b₂ := 0) (a := a) (f := F) (μ := volume)
    (measure_singleton 0) (by simpa [max_eq_right ha.le] using i)).tendsto
  exact ⟨_,e.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT ha))⟩

def complete : Packet → Prop
| .atom coeff0 _ _ => has coeff0.f
| .join l1 l2 => complete l1 ∧ complete l2
lemma convolution (h : Free k (Δ m) u du) (hm : m ≠ 0) (ha : a < 0)
    (l : ℝ) {z : ℂ} (U V : Q z) : has (remInt h hm ha l U V).f := by
  have j : quad (modulate l U - modulate l V) := by
    apply ((residual k l m U).sub (residual k l m V)).congr_left
    intro t
    simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
  exact plain ha (density_int h hm ((rmod l U).sub (rmod l V)) j ha)
lemma complete_line (L : Kernel k (Δ m)) (hm : m ≠ 0) (ha : a < 0)
    (l : ℝ) (B : ℂ) {z : ℂ} (U V : Q z) :
    complete (MWZ.Late.line L hm ha l (fixed B) U V) :=
  ⟨constant B,(convolution L.hu hm ha l U V).scale B,
    (convolution L.hv hm ha l U V).scale B⟩

lemma packet (hv : v≠0) (ht : t<0) (U : Q 0) (l : ℝ) (P : Packet) (b : Bool)
    (g : complete P) :
    has (fun d => ∫ x in t..d, Trace.form v U l P b d x) := by
  induction P with
  | atom B F G =>
    have f : has B.f := g
    apply (f.mul (plain ht (Trace.atom hv U l (if b then F else G) ht))).same
    filter_upwards with d
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Trace.form,density,Packet.atSK]
    ring
  | join P Q hp hq =>
    apply ((hp g.1).add (hq g.2)).same
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [← intervalIntegral.integral_add (Trace.closed (v:=v) U l P b d ht hd)
      (Trace.closed (v:=v) U l Q b d ht hd)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Trace.form,density,Packet.atSK]
    ring
end MWZ.Inner
