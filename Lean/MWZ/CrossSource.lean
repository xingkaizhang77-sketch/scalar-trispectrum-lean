module
public import MWZ.CrossPart
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Cross
open MWZ.Window MWZ.Window.Late
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe
open MWZ.Tie MWZ.Wedge
open MWZ.Moment (path)
variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k=mag l) (q y a : Bool) (v : ℝ)

def blockAt (p : Model) (k l : Vec) (q y a : Bool) (v e b : ℝ) :=
  Rate.sliced (Rate.source p q y a v e false k l) b false 0

include hl eq in
lemma compensate {B : ℝ × ℝ → ℝ} (j : Tendsto B Wedge.joint (𝓝 0)) :
    near (fun x => Branch.mixedValue p k l q y a v (2*x.1)⁻¹ -
      blockAt p k l q y a v x.1 (B x)) := by
  have g := OpenEnd.sample_diff p hl eq q y a v (OpenEnd.joint Wedge.ht j)
  rw [OpenEnd.edge_zero] at g
  have r : near (fun x => blockAt p k l q y a v x.1 (B x) -
      OpenEnd.sample p q y a v k l x.1 (B x)) := by
    apply squeeze_zero_norm' _ ((Rate.amount_limit p hl eq q y a v one_pos).comp Wedge.ht)
    filter_upwards [Wedge.ht.eventually (Ioo_mem_nhdsGT one_pos)] with x he
    have u (z : Bool) := Rate.source_int p hl eq q y a v x.1 z he.1 he.2.le
    have b := Rate.bound p hl eq q y a v one_pos he.1 he.2.le (B x) 0 false
    rw [← Rate.source_diff] at b
    simp only [Pi.sub_apply,Rate.weight,Bool.false_eq_true,ite_false,mul_zero,neg_zero,Real.exp_zero,one_mul,
      integral_sub (u false).integrableOn (u true).integrableOn] at b
    exact b
  unfold near at *
  simpa only [sub_sub_sub_cancel_right,sub_zero] using g.sub r

include hl eq in
lemma block_limit :
    near (fun x => blockAt p k l q y a v x.1 x.2 -
      blockAt p k l q y a v x.1 0) := by
  have h := compensate p hl eq q y a v (Wedge.bt.mono_right nhdsWithin_le_nhds)
  have i := compensate p hl eq q y a v (B:=fun _ => 0) tendsto_const_nhds
  apply (i.sub h).congr
  filter_upwards with x
  abel

lemma signs (k l : Vec) (e : ℝ) :
    (∑ a, Rate.source p q y a v e false k l) =
      Tilt.signed e v (Split.mixed p k l q y) 0 := by
  funext t
  simp only [Finset.sum_apply,Rate.expand,Tilt.signed,Tilt.signedEnd,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  have h : ∑ a, Branch.mask a (i 0) = 1 := by simp [Branch.mask]
  rw [h,one_mul]
  simp [Rate.tilt,Rate.switch,mul_assoc]

end MWZ.Cross
