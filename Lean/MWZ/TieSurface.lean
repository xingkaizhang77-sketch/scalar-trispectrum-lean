module
public import MWZ.OpenRead
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Carry the finite current calculation of OpenResults into the main proof. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k=mag l) (q a : Bool)
  (hz : k+l=0) (hp : 0<p.l) (u : Bool) (v : ℝ)
include hl eq in
lemma split_three {b t : ℝ} (hb : -1<b ∧ b<0) (ht : b<t ∧ t<0) :
    let U := restrictTo (-1) b (by norm_num) hb.2
    let V := restrictTo b t hb.2 ht.2
    let X := restrictTo (-1) t (by norm_num) ht.2
    triplet X p k l q a v = triplet U p k l q a v + triplet V p k l q a v := by
  intro U V X
  let h := Dyson.leg (mag l) a
  have r (F : Wave) (g : Bulk.Reg F) :
      (X.window (freq p q) v).avg F = (U.window (freq p q) v).avg F + (V.window (freq p q) v).avg F :=
    (intervalIntegral.integral_add_adjacent_intervals ((U.window (freq p q) v).int g)
      ((V.window (freq p q) v).int g)).symm
  rw [direct_three _ p (show X.a ≤ X.b from hb.1.le.trans ht.1.le) hl eq,
    direct_three _ p (show U.a ≤ U.b from hb.1.le) hl eq,
    direct_three _ p (show V.a ≤ V.b from ht.1.le) hl eq]
  simp only [contact,gradient]
  rw [r _ (h.cf.mul h.cf), r _ (ccross h h (scalar k l))]
  ring

include hl eq hz in
lemma future_difference (hv : v≠0) {b : ℝ} (hb : -1 < b ∧ b < 0) :
    Join.past (Branch.three p k l q a v) (-1) =
      triplet (restrictTo (-1) b (by norm_num) hb.2) p k l q a v +
      Join.past (Branch.three p k l q a v) b := by
  have c := (direct_first v a p hl eq q hz hv).converges
  apply tendsto_nhds_unique (c _ (by norm_num))
  apply ((c _ hb.2).const_add _).congr'
  filter_upwards [Ioo_mem_nhdsLT hb.2] with t ht
  rw [Join.closing,Join.closing,dite_eq_left ⟨hb.2,ht.2⟩,
    dite_eq_left ⟨by norm_num,ht.2⟩,Branch.three,Branch.three,split_three p hl eq q a v hb ht]
  rw [add_assoc]
  rfl

include hl eq hz in
theorem contact_future (hv : v ≠ 0) :
    Tendsto (fun b => contactAt v a p q b k l + ctAt v a p q l (-b)) future
      (𝓝 (Branch.fixed p l q a v)) := by
  have j := (direct_first v a p hl eq q hz hv).converges (-1) (by norm_num)
  have h := (j.sub_const (Join.past (Branch.three p k l q a v) (-1))).const_add (Branch.fixed p l q a v)
  rw [sub_self,add_zero] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with b hb
  rw [future_difference p hl eq q a hz v hv hb,Join.closing,dite_eq_left ⟨by norm_num,hb.2⟩]
  simp only [contactAt,ctAt,Branch.three,Branch.subterm,ct,restrictTo]
  abel
include hz hp in
theorem mixed_future :
    Tendsto (fun b => mixedBlock p hl eq q b a (index p.m u)) future
      (𝓝 ((out p l q - Flux.residue p (mag l) q) a (index p.m u) -
        Branch.fixed p l q a (index p.m u))) := by
  have j : Tendsto Prod.fst (future ×ˢ pos0) (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have s := simultaneous p hl eq q a hz hp u tendsto_snd j
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have f := Metric.tendsto_nhds.mp (s.mono_left curry_le_prod) (ε/2) (by positivity)
  rw [eventually_curry_iff] at f
  filter_upwards [f,Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with b h hb
  have m := all_four p hl eq q a hz hp u (fixed hb.1.le)
  exact lt_of_le_of_lt (le_of_tendsto (m.dist tendsto_const_nhds)
    (h.mono fun _ hx => hx.le)) (by linarith)

def shifted (b : ℝ) : Block := fun a v =>
  directBlock p q b k l a v + ctAt v a p q l (-b) + mixedBlock p hl eq q b a v

include hz hp in
theorem earlier_future :
    Tendsto (fun b => shifted p hl eq q b a (index p.m u)) future (𝓝 (Common.arm p l q a (index p.m u))) := by
  have t := (contact_future p hl eq q a hz _ (Moving.ne p (Flux.index_sq u p))).add
    (mixed_future p hl eq q a hz hp u)
  have i (a b : ℂ) : a + (b - a) = b := by abel
  rw [i] at t
  exact t

include hz hp in
theorem packet_future :
    Tendsto (fun b => Join.packet p u (shifted p hl eq q b)) future
      (𝓝 (Join.packet p u (Common.arm p l q))) := by
  unfold Join.packet
  exact tendsto_finsetSum _ fun b _ => (earlier_future p hl eq q (!b) hz hp u).const_mul _

end MWZ.Tie

