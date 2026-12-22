module
public import MWZ.JoinAnchor
/-! At finite endpoints the input is the physical local channel of the
four-point Dyson integral. Its sign combination includes the commutator. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Join
open MWZ.Window MWZ.Window.Split MWZ.Moving MWZ.FiniteCollapsed MWZ.Probe
open MWZ.Order MWZ.Span MWZ.Spectrum
variable (w : Cutoffs) (p : Model) (q u : Bool) {n : ℕ} {e h : ℝ}

open MWZ.Window.Late
variable {Y : ℝ → MWZ.Late.Legs} {X : ℝ → Mom} {a d D : ℝ} (H : Family Y X a d D)
open Clock.Paper

lemma ordered_quad {k r : ℝ} (hk : 0<k) (hr : 0<r) (kr : k≤r) :
    flipAt (Geometry.quad k r 0) = false := by
  obtain ⟨a,b,c,d⟩ := Geometry.lengths hk hr (left_mem_Icc.mpr (lt_min hk hr).le)
  simp [flipAt,Geometry.quad,Link.mom,a,b,c,d,not_lt.mpr (add_le_add kr kr)]

def Recovery (Y : ℝ → MWZ.Late.Legs) (B K : Mom) (hh : 0<h) :=
  ∀ w : Cutoffs, let V := phys w hh
    integral w p K 0 h = Switch.independent V p 0 B ∧
    (∀ s : ℝ, 0<s → leadingOrders collapsed V p s B =
      integral w p K 0 h + Probe.diagonal p s B V V) ∧
    Tendsto (fun x : ℝ × ℝ => Link.dyson4 V p p.BG (Y x.1) - integral w p K x.2 h -
      Probe.diagonal p x.1 B V V - Link.complementary V p B) (pos0 ×ˢ pos0) (𝓝 0)

include H in
lemma recover (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (K : Mom) (hh : 0<h) (hf : flipAt (X 0) = false) (m : X 0 = Span.change K h) :
    Recovery p Y (X 0) K hh := by
  intro W V
  have M : sortedMom (X 0) = Span.change K h := by rw [sortedMom,hf];exact m
  have j (n : ℕ) (hn : n < 4) (hk : 2 ≤ n) : 0<mag (K n) := by
    have v := Trace.pos H n hn
    rw [M,Span.change,ite_eq_right (not_lt.mpr hk),Mean.size hh,lt_div_iff₀ hh,zero_mul] at v
    exact v
  have k2 := j 2 (by decide) le_rfl
  have k3 := j 3 (by decide) (by decide)
  have r (e : ℝ) := regroup W p (e:=e) K k2 k3 hh
  have f : adjusted W p K 0 h = Common.factor p (X 0) V V := by
    rw [m] at hf ⊢
    exact at_zero W p K hh hf
  obtain ⟨A,B⟩ := Common.recombine p H g pot hg W K hh M
  have c (s : ℝ) (hs : 0<s) :
      leadingOrders collapsed V p s (X 0) = integral W p K 0 h + Probe.diagonal p s (X 0) V V := by
    rw [A s hs,r,f,Common.kept]
    abel
  have y := show X 0 0 + X 0 1 + (X 0 2 + X 0 3) = 0 by rw [H.zero.1,H.zero.2,add_zero]
  refine ⟨?_,c,?_⟩
  · have t := Common.trees p V (X 0) one_pos H.lower H.refband y
    rw [c _ one_pos,Common.kept] at t
    rw [(Switch.zero_split V p one_pos H.lower H.refband y).2]
    linear_combination t
  · have G := (switch_limit W p K k2 k3 hh).comp
      (show Tendsto Prod.snd (pos0 ×ˢ pos0) pos0 from tendsto_snd)
    rw [f] at G
    have U := B.sub (G.sub_const (Common.factor p (X 0) V V))
    rw [sub_self,sub_zero] at U
    apply U.congr
    intro x
    rw [r,Common.kept]
    dsimp only [Function.comp_apply,V]
    abel

theorem realization (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    {k r : ℝ} (hk : 0<k) (hr : 0<r) (hh : 0<h) (kr : k≤r/h) :
    ∃ Y, Family Y (Geometry.quad k (r/h)) (min k (r/h)) (min k (r/h)) (max k (r/h)) ∧
      Recovery p Y (Geometry.quad k (r/h) 0) (Geometry.quad k r 0) hh := by
  obtain ⟨Y,F,m⟩ := Common.physical hk hr hh kr
  rw [Common.sorted_quad hk (div_pos hr hh) kr] at m
  exact ⟨Y,F,recover p F g pot hg _ hh (ordered_quad hk (div_pos hr hh) kr) m⟩
end MWZ.Join
