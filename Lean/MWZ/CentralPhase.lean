module
public import MWZ.CentralFold
public import MWZ.CutConj
open Complex Set Clock Clock.Bulk Clock.InIn
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Central
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Original.Bridge
variable (p : Model) {k l t : ℝ} (b u : Bool)

def endAt (u : Bool) := endpoint p true (index p.m u)
def amplitude (k w : ℝ) := 2*(k:ℂ)*extNorm k^2*(2*(k:ℂ))^(-s w)
def coord (k t : ℝ) := 2*k*(-t)

lemma on_real (E : End) {j : ℂ} (hb : branch j) {x : ℝ} (hx : 0 < x) :
    Ray.density E j x = E.k j 0 x := by
  simpa [Ray.slope,End.k] using Ray.rotate E hb 0 hx

lemma on_conjugate (E : End) {j : ℂ} (hb : branch j) {x : ℝ} (hx : 0 < x) :
    Ray.density (Ray.reflected E) (conj j) x = conj (Ray.density E j x) := by
  have f : s (Ray.reflected E).w = conj (s E.w) := by simp [Ray.reflected,s,ix,map_ofNat]
  have h := Ray.ray_conj 0 hb hx (s E.w-1)
  simp only [Ray.slope,ofReal_zero,mul_zero,sub_zero,one_mul,map_sub,map_one] at h
  simp only [Ray.density,f,h]
  simp [Ray.reflected,← exp_conj,map_ofNat]

lemma forward (hk : 0 < k) (ht : t < 0) :
    legAt p k true b u t =
    I * MWZ.sign b * (amplitude k (endAt p u).w *
      (endAt p u).k (I*MWZ.sign b) 0 (coord k t)) := by
  have h : branch (I*MWZ.sign b) := by cases b <;> simp [branch,MWZ.sign]
  rw [← on_real _ h (show 0 < coord k t by exact mul_pos (mul_pos two_pos hk) (neg_pos.mpr ht))]
  simp [coord,legAt,Split.scaled,amplitude,endAt]

lemma backward (hk : 0 < k) (ht : t < 0) :
    legAt p k false b (!u) t = conj (legAt p k true (!b) u t) := by
  have hb : branch (I*MWZ.sign (!b)) := by cases b <;> simp [branch,MWZ.sign]
  have h : I*MWZ.sign b = conj (I*MWZ.sign (!b)) := by cases b <;> simp [MWZ.sign]
  have r : (2*(k:ℂ)).arg ≠ Real.pi :=
    slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (.inl (by simp [hk])))
  have d : index p.m (!u) = -index p.m u := by cases u <;> simp [index]
  have v (z : ℝ) : -s (-z) = conj (-s z) := by simp [s,ix,map_ofNat]
  have f := on_conjugate (endAt p u) hb (show 0 < coord k t by exact mul_pos (mul_pos two_pos hk) (neg_pos.mpr ht))
  simp only [coord,ofReal_mul,ofReal_neg,ofReal_ofNat] at f
  simp only [legAt,Split.scaled,d,Ray.reverse_end,h,v,cpow_conj _ _ r]
  simp only [endAt,Ray.reflected] at f
  rw [f]
  simp [extNorm,map_ofNat]

def norm (k l : ℝ) : ℂ := 2*k*2*l*(hardScale k k:ℂ)*hardScale l l

lemma phase (hk : 0 < k) (hl : 0 < l) (w : ℝ) :
    amplitude k w * conj (amplitude l w) =
    norm k l * cis (w*Real.log (1/(k/l))) := by
  have h {r : ℝ} (hr : 0 < r) :
      amplitude r w = 2*r * (hardScale r r:ℂ) * Modes.osc w (1/(r+r)) := by
    have z := Ray.scale_phase hr w 0
    simp only [add_zero,show Modes.osc 0 (1/(r+r)) = 1 by simp [Modes.osc,ix],mul_one] at z
    rw [amplitude,mul_assoc,mul_assoc (2*(r:ℂ)),z]
  rw [h hk,h hl,map_mul,map_mul,map_mul,conj_ofReal,map_ofNat,conj_ofReal,← Modes.osc_cis]
  have f : Modes.osc w (1/(k+k)) * conj (Modes.osc w (1/(l+l))) =
      Modes.osc w (1/(k/l)) := by
    rw [Modes.osc,Modes.osc,Modes.osc,← exp_conj,← Complex.exp_add]
    rw [show 1/(k/l) = (l+l)/(k+k) by field_simp,
        Real.log_div (show l+l ≠ 0 by positivity) (by positivity),one_div,one_div,
        Real.log_inv,Real.log_inv]
    simp only [ix,ofReal_mul,ofReal_neg,ofReal_sub,map_neg,map_mul,conj_ofReal,conj_I]
    congr 1
    ring
  rw [← f,norm]
  ring
end MWZ.Central
