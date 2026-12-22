module
public import MWZ.MomentBox
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Moment
open MWZ.LogPlane MWZ.Window MWZ.Sector MWZ.Pure MWZ.Spectrum
open MWZ.OpenEnd MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Past MWZ.Window.Split

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a : Bool) (v : ℝ)

include hl eq in
lemma corner_rate : stripBound (Shore.piece p q y a v k l) := by
  obtain ⟨R⟩ := Window.Late.available p
  have h : Window.Late.Band (mag l) (mag l) l := ⟨le_rfl,le_rfl⟩
  have i : Window.Late.Band (mag l) (mag l) k := ⟨eq.ge,eq.le⟩
  let C := |Tilt.armB R (mag l) (mag l) 1|
  have u : 0≤C := abs_nonneg _
  have j := integral_nonneg_of_ae (μ:=Rate.space) (f:=cover) (.of_forall cover_nonneg)
  refine ⟨C * ∫ x, cover x ∂Rate.space,mul_nonneg u j,?_⟩
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with c hc b hb _
  have bound (x : Times 2) : ‖corner p q y a v true k l 0 b c x‖ ≤
      C * |c|^((1:ℝ)/8) * cover x := by
    rw [corner,indicator_indicator]
    by_cases d : x ∈ (Rate.free true)ᶜ ∩ gate b c true
    · rw [indicator_of_mem d,OpenEnd.arm,show simple 0 ‖x‖ = 1 by simp [simple],one_mul]
      obtain ⟨f,g,t⟩ := (Shore.corner_box x hc.1.le).mp d
      have hx : ∀ m, x m ∈ Ico (-1:ℝ) 0 :=
        Fin.forall_fin_two.mpr ⟨⟨f.1,f.2.trans_lt hb⟩,⟨g.1,g.2.trans_lt hb⟩⟩
      have z := Branch.double R hl hl i h q a v y le_rfl x hx
      apply z.trans
      rw [mul_assoc C]
      exact mul_le_mul (le_abs_self _) (cover_box hx t)
        (Finset.prod_nonneg fun m _ => pow_nonneg (Window.Late.rp one_pos (hx m).2).le _)
        u
    rw [indicator_of_notMem d,norm_zero]
    exact mul_nonneg (by positivity) (cover_nonneg x)
  apply (norm_integral_le_of_norm_le (cover_int.const_mul (C * |c|^((1:ℝ)/8)))
    (.of_forall bound)).trans
  rw [integral_const_mul]
  exact le_of_eq (by ring)

include hl eq in
theorem mixed : decay (fun b => OpenEnd.edge (b:=b) p hl eq q y a v true) := by
  apply decay_of_strip (Tie.edge_small p hl eq q y a v)
  obtain ⟨C,hC,u⟩ := corner_rate p hl eq q y a v
  obtain ⟨D,hD,r⟩ := Shore.shells_bound p hl eq q y a v
  refine ⟨D+C,by positivity,?_⟩
  filter_upwards [u,Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with t ht he b hb e
  rw [OpenEnd.edge,ite_eq_left rfl,add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (ht b hb e)
  apply (r b t he.1.le he.2).trans
  apply mul_le_mul_of_nonneg_left _ hD
  change t^2 ≤ _
  rw [abs_of_neg he.2,← neg_sq t,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (neg_pos.mpr he.2) (by linarith [he.1]) (by norm_num)

end MWZ.Moment

