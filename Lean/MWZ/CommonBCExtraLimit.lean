module
public import MWZ.CommonBCExtraBase
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonBC
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged MWZ.BDOrderBC
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

lemma nice_left (p : Model) (hk : 0<k) (ht : 0<t) (hi : 0<mag i) (a d b : Bool) :
    Nice (density (leftMode p a k) (extra p t i d b)) := by
  obtain ⟨M,hM,l⟩ := field_bound p
  exact linearExtra p ht hi d b (large_mode p a hk).reg hM
    (fun x hx => (l a k hk x hx).1)

lemma nice_right (p : Model) (hk : 0<k) (ht : 0<t) (hi : 0<mag i) (a d b : Bool) :
    Nice (density (rightMode p a k) (extra p t i d b)) := by
  obtain ⟨M,hM,l⟩ := field_bound p
  exact linearExtra p ht hi d b (small_mode p a hk).reg hM
    (fun x hx => (l a k hk x hx).2)

lemma nice_tail {U H : Wave} {F : Hol} {r : ℝ} (h : Nice (density U H))
    (f : Lift a r (density U H) F) (hr : r<0) (hx : x<0) :
    Tendsto (weighted U H x) pos0 (𝓝 (primi U H x)) ∧
      primi U H x = BDOrderBC.tail a (vol F) (LogPlane.edge x) := by
  obtain ⟨g,t,l⟩ := f.switched hr hx
  have s : Tendsto (weighted U H x) pos0 (𝓝 (BDOrderBC.tail a (vol F) (LogPlane.edge x))) := by
    apply t.congr'
    filter_upwards [l,self_mem_nhdsWithin] with e j he
    apply tendsto_nhds_unique j
    apply (intervalIntegral_tendsto_integral_Iic x (h.past hx e he) (tendsto_id (x:=atBot))).congr'
    filter_upwards [eventually_le_atBot x] with T hT
    apply intervalIntegral.integral_congr
    intro y hy
    rw [id_eq,uIcc_of_le hT] at hy
    dsimp only
    rw [abs_of_neg (hy.2.trans_lt hx)]
  have e : primi U H x = _ := s.limUnder_eq
  exact ⟨e.symm ▸ s,e⟩

lemma nice_gap (p : Model) (hk : 0<k) (ht : 0<t) (hi : 0<mag i) (a d : Bool) (hx : x<0) :
    ExtraGap p k t i a d x := by
  let M := extra p t i d
  have e : gapWave (leftMode p a k) (M a) (M (!a)) =
      density (leftMode p a k) (M a) - density (leftMode p a k) (M (!a)) := by
    funext y
    simp only [Pi.sub_apply,gapWave,density,mul_sub,sub_div]
  rw [ExtraGap,e]
  exact ((nice_left p hk ht hi a d a).late hx).sub ((nice_left p hk ht hi a d (!a)).late hx)

lemma nice_release (p : Model) (hk : 0<k) (ht : 0<t) (hi : 0<mag i) (a d : Bool) :
    let M := extra p t i d
    ExtraInside p k t i a d ∧ ∀ x<0, hard p k a M x =
      leftMode p a k x * primi (rightMode p a k) (M a) x +
      rightMode p a k x * (span (leftMode p a k) (M a) (M (!a)) x -
        primi (leftMode p a k) (M (!a)) x) := by
  let M := extra p t i d
  choose S l using branchExtra p ht hi d
  have j := nice_right p hk ht hi a d a
  have v := nice_left p hk ht hi a d (!a)
  have c (x : ℝ) (hx : x<0) := ExchangeCharged.release (M:=M) hx (nice_gap p hk ht hi a d hx)
    (j.past hx) (v.past hx)
    (nice_tail j ((small_mode p a hk).density (l a)) (by linarith) hx).1
    (nice_tail v ((other_mode p a hk).density (l (!a))) (by linarith) hx).1
  exact ⟨fun x hx => ⟨(c x hx).1,(c x hx).2.1⟩,fun x hx => (c x hx).2.2⟩
end MWZ.CommonBC
