module
public import MWZ.OrdersAxis

/-! Restore the complete fixed-ratio SK prescription, the edge term and
the two ordered kernels. All use the same independent early and late caps. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Axis
open MWZ.Spectrum MWZ.Window
open MWZ.Orders.Sector (twoTimes bar)
set_option maxHeartbeats 1300000
def strip (p q : End) (R a b : ℝ) : Field := fun e W =>
  (∫ x in -W.2..-W.1, ∫ y in -W.2..-W.1,
    contour p q R a b e x y - InIn.commutator p q R a b e x y) +
  ((a:ℂ)*p.ct (-W.2)-(b:ℂ)*p.ct (-W.2))*
    (conj (∫ y in -W.2..-W.1, q.k I e y) - conj (∫ y in -W.2..-W.1, q.k (-I) e y))

lemma decompose (p q : End) (R a b e T r : ℝ) (hr : 0< -r) (hs : 0< -T) :
    strip p q R a b e (T,r) = (a*raw p I e (T,r)-b*raw p (-I) e (T,r)) *
      conj (raw q I e (T,r)-raw q (-I) e (T,r)) := by
  let C := ∫ y in (-r)..(-T), conj (q.k I e y) - conj (q.k (-I) e y)
  have ig (j : ℂ) : IntervalIntegrable (fun y => conj (q.k j e y)) volume (-r) (-T) :=
    ⟨conjCLE.toContinuousLinearMap.integrable_comp (finite q _ _ hr hs j e).1,
      conjCLE.toContinuousLinearMap.integrable_comp (finite q _ _ hr hs j e).2⟩
  have inner (x : ℝ) : (∫ y in (-r)..(-T), contour p q R a b e x y - InIn.commutator p q R a b e x y) =
      (a*p.k I e x-b*p.k (-I) e x)*C := by
    unfold C
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [contour,InIn.commutator,time_split,add_sub_cancel_right]
    ring
  have hc (j : ℂ) : (∫ y in (-r)..(-T), conj (q.k j e y)) = conj (∫ y in (-r)..(-T), q.k j e y) :=
    conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (finite q _ _ hr hs j e)
  have hC : C = conj (∫ y in (-r)..(-T), q.k I e y) - conj (∫ y in (-r)..(-T), q.k (-I) e y) := by
    unfold C
    rw [intervalIntegral.integral_sub (ig _) (ig _),hc,hc]
  unfold strip
  dsimp only
  simp_rw [inner]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
    ((finite p _ _ hr hs _ e).const_mul _) ((finite p _ _ hr hs _ e).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hC]
  simp only [raw,map_sub,map_add]
  ring

lemma diagonal_strip (p q : End) (R a b e r : ℝ) :
    strip p q R a b e (diagonal r) = inin p q R a b e r := by
  simp only [strip,diagonal,neg_neg,inin,subtractions]

lemma strip_result (p q : End) (R a b : ℝ) :
    ∃ z, Proven (strip p q R a b) z := by
  have x := (hard p (.inl rfl)).scale a
  have y := (hard p (.inr rfl)).scale b
  have t := bar ((hard q (.inl rfl)).sub (hard q (.inr rfl)))
  refine ⟨_, ((x.sub y).mul t).congr ?_⟩
  intro e _ T r ht _ hn
  exact (decompose p q R a b e T r (neg_pos.mpr hn) (neg_pos.mpr (ht.trans neg_one_lt_zero))).symm

variable (p : Model) (n : ℕ) (K : Mom)
def along (h : ℝ) (u : Bool) : Field := fun e W =>
  let E := Central.endAt p u
  cis (E.w * Real.log (1/h)) *
    strip E E (Real.exp (Real.log (1/h))) (Central.left p u) (Central.right p u) e W +
    (Central.factor h)⁻¹ * twoTimes p n u h e W

lemma along_result {h : ℝ} (hh : 0<h) (lh : h≤1) (u : Bool) :
    ∃ z, Proven (along p n h u) z := by
  let E := Central.endAt p u
  obtain ⟨_,k⟩ := strip_result E E (Real.exp (Real.log (1/h))) (Central.left p u) (Central.right p u)
  exact ⟨_,(k.scale (cis (E.w * Real.log (1/h)))).add
    ((Sector.one p n u hh lh).scale (Central.factor h)⁻¹)⟩

def joint (s : ℝ) : Field := fun e W =>
  let h := Central.ratio K
  let L := Real.log (1/h)
  let z := conj (BD.late (-p.m))*BD.late p.m*Central.mixedPhase p K s
  let D := along p n h false e W + along p n h true e W +
    (cis (p.l*L)*z)*strip (Central.endAt p true) (Central.endAt p false) (Real.exp L) 1 1 e W +
    (cis (p.l*L)*conj z)*strip (Central.endAt p false) (Central.endAt p true) (Real.exp L) 1 1 e W
  Central.units (Central.low K) (Central.high K) * (D + conj D)

lemma joint_link (s : ℝ) (hh : 0<Central.ratio K) (e r : ℝ) :
    joint p n K s e (diagonal r)=Central.joint p n K s e r := by
  simp only [joint,along,diagonal_strip,Sector.diagonal_eq,
    Central.joint,Central.diagonalSK,Central.triangular_eq p n hh,Central.cross_eq,
    Central.fixed_eq _ _ (Real.exp (Real.log (1/Central.ratio K))),div_eq_inv_mul]

theorem joint_read (s : ℝ) (hh : 0<Central.ratio K) (lh : Central.ratio K≤1)
    {x : ℂ} (t : Evaluates (Central.joint p n K s) x) : Proven (joint p n K s) x := by
  let L := Real.log (1/Central.ratio K)
  let z := conj (BD.late (-p.m))*BD.late p.m*Central.mixedPhase p K s
  obtain ⟨_,a⟩ := along_result p n hh lh false
  obtain ⟨_,b⟩ := along_result p n hh lh true
  obtain ⟨_,u⟩ := strip_result (Central.endAt p true) (Central.endAt p false) (Real.exp L) 1 1
  obtain ⟨_,v⟩ := strip_result (Central.endAt p false) (Central.endAt p true) (Real.exp L) 1 1
  have w := ((a.add b).add (u.scale (cis (p.l*L)*z))).add (v.scale (cis (p.l*L)*conj z))
  exact linkedValue ((w.add (bar w)).scale (Central.units (Central.low K) (Central.high K)))
    t (fun e r _ _ => joint_link p n K s hh e r)

end MWZ.Orders.Axis
