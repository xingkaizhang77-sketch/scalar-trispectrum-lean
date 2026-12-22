module
public import MWZ.BDMoving
import all Clock.OuterCutLimit
/-! A common future cutoff for both original interaction times. The past averaging remains nested. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge.Raw
variable (P : MWZ.Window.Model) {r m : ℝ} (w : Cutoffs) (V : Vacuum r m)
    (p : MWZ.Window.Vec)

theorem shared_mean (hm : m ≠ 0) (hp : MWZ.Window.mag p = r) :
    Tendsto (fun e => ∫ T in Ioi (-w.a), weightAt e T * joined P w V.kernel p T w.b) (𝓝[>] 0) (𝓝 (1/(P.Λ:ℂ) * (coef P w r m + sharedEdge P V w))) := by
  let R := -w.a
  have hR : 0 < R := neg_pos.mpr w.ha
  let a := A P w V.kernel
  let b := B P w V.kernel
  have hd : Tendsto (fun e => damping e R) (𝓝[>] 0) (𝓝 1) := by
    have c : Continuous (fun e => damping e R) := by unfold damping;fun_prop
    simpa [damping] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have j := (((hd.mul_const (coef P w r m + sharedEdge P V w)).add ((Past.initial_zero V a b hR).const_mul I)).add
    ((OuterCut.initial_zero V a b hR).const_mul (scale P m))).const_mul (1/(P.Λ:ℂ))
  simp only [one_mul,mul_zero,add_zero] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have i₁ := (OuterCut.weight_int hR he).mul_const (coef P w r m + sharedEdge P V w)
  have i₂ := (Past.initial_int V a b hR he).const_mul I
  have i₃ := (OuterCut.initial_int V a b hR he).const_mul (scale P m)
  rw [← OuterCut.weight_mass hR he,← integral_mul_const,← integral_const_mul,← integral_const_mul,
    ← integral_add i₁ i₂]
  erw [← integral_add (i₁.add i₂) i₃,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T ht
  simp only [Pi.add_apply]
  rw [finite P w V.kernel p hm hp (hR.trans ht) w.hb,sharedEdge]
  unfold incoming a b
  ring

def shared (b : Cutoffs) := -(4*(r:ℂ)^6) * limUnder (𝓝[>] (0:ℝ))
    (fun e => ∫ T in Ioi (-b.a), weightAt e T * joined P b V.kernel p T b.b)

theorem shared_read (hm : m ≠ 0) (hp : MWZ.Window.mag p = r) :
    Reads (shared P V p) (readValue (fromAction P V p)) := by
  have a := reads_raw P V p hm hp
  have z := (shared_zero P V hm).scale (-(4*(r:ℂ)^6) * (1/(P.Λ:ℂ)))
  have j := a.add z
  rw [mul_zero,add_zero] at j
  rw [readValue,abel_eq a.2]
  apply reads_window j
  intro b _
  simp only [shared,(shared_mean P b V p hm hp).limUnder_eq,Pi.add_apply,
    action_eval P b V p hm hp,Pi.smul_apply,smul_eq_mul]
  ring

def commonMixed (y : ℝ) (hn : y ≠ 0) :=
  readValue (shared P (BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn) p)

theorem agree (hp : MWZ.Window.mag p = 1/2) (y : ℝ) (hn : y ≠ 0) :
    commonMixed P p y hn = mixed P p y hn := by
  let V := BD.Schlafli.vacuum (show (0:ℝ)<1/2 by norm_num) hn
  exact abel_eq (shared_read P V p hn hp).2
end MWZ.Original.Bridge.Raw
