module
public import MWZ.CommonTransport
public import MWZ.OrdersAverage
/-! An existence variant of Orders.switched. A fixed negative observation
surface is sufficient to fix the integration constant in the Abel limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum
variable {a : Bool} {r b t : ℝ}
set_option maxHeartbeats 1500000

theorem anchored {W : ℝ → Wave} {C l : Wave}
    (h : Test W) (j : ∀ e, 0<e → Tendsto (integral (W e) C) Tilt.ends (𝓝 (l e)))
    {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 0) {x : ℂ}
    (p : Twice pos0 atBot (fun e T => ∫ u in T..c, W e u) x) :
    ∃ L, Proven (fun e => integral (W e) C) L := by
  let U := fun e => integral (W e) C
  have a (e : ℝ) (he : 0<e) := integral_ends (h.localInt e he) (j e he)
  have b {e r : ℝ} (he : e ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (-1:ℝ) 0) :
      past (U e) r = past (U 1) r + (l e-l 1) - tail W e r := by
    have l₁ := ((a e he.1).1 r hr.2).comp (tendsto_fst (g:=future))
    have l₂ := ((a 1 one_pos).1 r hr.2).comp (tendsto_fst (g:=future))
    have w := ((l₂.add ((j e he.1).sub (j 1 one_pos))).sub
      (tendsto_const_nhds (x:=tail W e r))).add ((h.shrink he.1.le he.2.le).comp tendsto_snd)
    rw [add_zero] at w
    apply tendsto_nhds_unique l₁
    apply w.congr'
    filter_upwards [Tilt.allowed_ends, (show Tendsto Prod.snd Tilt.ends future from tendsto_snd).eventually
      (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0))] with d hd hd'
    have g (u : ℝ) (hu : 0<u) := intervalIntegral.integral_add_adjacent_intervals
      (h.localInt u hu d.1 r hd.1 hr.2) (h.localInt u hu r d.2 hr.2 hd.2)
    have i : IntervalIntegrable (Change W e) volume r d.2 :=
      (h.localInt e he.1 r d.2 hr.2 hd.2).sub (h.localInt 1 one_pos r d.2 hr.2 hd.2)
    have m := intervalIntegral.integral_add_adjacent_intervals i (h.int he.1.le he.2.le hd')
    have y : (∫ t in r..d.2, Change W e t) =
        (∫ t in r..d.2, W e t) - (∫ t in r..d.2, W 1 t) :=
      intervalIntegral.integral_sub (h.localInt e he.1 r d.2 hr.2 hd.2)
        (h.localInt 1 one_pos r d.2 hr.2 hd.2)
    simp only [Function.comp_apply,integral,tail]
    rw [←g e he.1,←g 1 one_pos,←m,y]
    abel

  obtain ⟨_,v,m⟩ := p
  refine ⟨_, switched h j (((((v.add_const (C c)).sub_const (past (U 1) c)).add_const
     (l 1)).add (h.release hc)).congr' ?_)⟩
  filter_upwards [m,Ioo_mem_nhdsGT one_pos] with e he ho
  have eq := (he.add_const (C c)).limUnder_eq
  change past (U e) c = _ at eq
  rw [← eq,b ho hc]
  abel

end MWZ.Orders
namespace MWZ.CommonTransport
open MWZ.Spectrum MWZ.BDOrderBC MWZ.Orders
variable {a : Bool} {r : ℝ} {W : Wave} {F G : Kernel}

lemma atom_limit (l : Admits a r W) (n : r<0)
    (i : ∀ e : ℝ, 0<e → IntegrableOn (fun x => damping e (-x)*W x) (Iio 0)) :
    ∃ L, Proven (fun e w => ∫ x in w.1..w.2, damping e (-x)*W x) L := by
  let U := fun e x => damping e (-x)*W x
  have t := Test.of_integrable (W:=U) (by intro e t _; simp [U,damp_zero]) i
  have j (e : ℝ) (he : 0<e) : Tendsto (Orders.integral (U e) (fun _ => 0)) Tilt.ends
      (𝓝 (∫ x in Iio (0:ℝ), U e x)) := by
    unfold Orders.integral
    simpa only [U,add_zero] using (plain_ends (i e he)).joint
  obtain ⟨L,y⟩ := anchored t j (show (-1/2:ℝ) ∈ Ioo (-1:ℝ) 0 by constructor <;> norm_num)
    (l.lift.switched n (by norm_num))
  exact ⟨L,y.congr (by intro e he T b _ _ _;simp [Orders.integral,U])⟩

def Live (U : Kernel) : Prop :=
  ∀ e : ℝ, 0<e → ∀ b : ℝ, b<0 → IntegrableOn (U e b) (Iic b)

lemma Live.int (l : Live F) {e b T : ℝ} (he : 0<e) (hb : b<0) (hT : T≤b) :
    IntervalIntegrable (F e b) volume T b := by
  apply intervalIntegrable_iff.mpr
  rw [uIoc_of_le hT]
  exact (l e he b hb).mono_set Ioc_subset_Iic_self

theorem Vanish.result (h : Vanish F) : Live F ∧ Proven (CommonOuter.cut F) 0 := by
  induction h with
  | zero =>
    refine ⟨fun _ _ _ _ => integrableOn_zero,(fixed 0).congr ?_⟩
    intro _ _ _ _ _ _ _;simp [CommonOuter.cut]
  | atom z l n i =>
    obtain ⟨_,p⟩ := atom_limit l n i
    have t := (Orders.Closing z).mul p
    rw [zero_mul] at t
    refine ⟨fun e he _ hb => ((i e he).mono_set (Iic_subset_Iio.mpr hb)).const_mul _,t.congr ?_⟩
    intro _ _ _ _ _ _ _;rw [CommonOuter.cut,intervalIntegral.integral_const_mul]
  | add _ _ f g =>
    have t := f.2.add g.2
    rw [add_zero] at t
    refine ⟨fun e he b hb => (f.1 e he b hb).add (g.1 e he b hb),t.congr ?_⟩
    intro e he T b hT h hb
    rw [CommonOuter.cut,CommonOuter.cut,CommonOuter.cut,intervalIntegral.integral_add
      (f.1.int he hb (hT.trans h).le) (g.1.int he hb (hT.trans h).le)]
  | sub _ _ f g =>
    have t := f.2.sub g.2
    rw [sub_zero] at t
    refine ⟨fun e he b hb => (f.1 e he b hb).sub (g.1 e he b hb),t.congr ?_⟩
    intro e he T b hT h hb
    rw [CommonOuter.cut,CommonOuter.cut,CommonOuter.cut,intervalIntegral.integral_sub
      (f.1.int he hb (hT.trans h).le) (g.1.int he hb (hT.trans h).le)]
  | scale _ t f =>
    have u := (Orders.Closing t).mul f.2
    rw [mul_zero] at u
    refine ⟨fun e he b hb => (f.1 e he b hb).const_mul _,u.congr ?_⟩
    intro _ _ _ _ _ _ _;rw [CommonOuter.cut,CommonOuter.cut,intervalIntegral.integral_const_mul]
  | congr _ eq f =>
    refine ⟨fun e he b hb => (f.1 e he b hb).congr
      ((ae_restrict_mem measurableSet_Iic).mono (fun x hx => eq e he b hb x hx)),f.2.congr ?_⟩
    intro e he T b hT h hb
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (hT.trans h).le] at hx
    exact eq e he b hb x hx.2

end MWZ.CommonTransport
