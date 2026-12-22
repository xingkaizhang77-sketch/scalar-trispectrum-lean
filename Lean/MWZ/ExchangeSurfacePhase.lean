module
public import MWZ.ExchangeSurfaceMixRate
public import MWZ.ExchangeCarrierMean
/-! A primitive for a homogeneous leg paired with the two hard
plane waves.  Two terms are enough to leave a square-root envelope. -/
open Complex Filter Asymptotics MeasureTheory Set Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSurface
open ExchangeMode ExchangeSurfaceMix Clock.Bulk.SK
variable {r m s : ℝ} {u du : Wave} {z w : ℂ}

def wave (z w : ℂ) (t : ℝ) := Bulk.power z t * exp (w*t)
def mode (u : Wave) (t : ℝ) := u t / t
def out (z w : ℂ) (u : Wave) (t : ℝ) := wave z w t * mode u t
def part (z k : ℂ) (t : ℝ) := 1/k - z/(t*k^2)
def lead (z w k : ℂ) (u : Wave) (t : ℝ) := out z w u t * part z k t
def rest (z k : ℂ) (u R : Wave) (t : ℝ) :=
  (z*(1-z)/k^2) * (mode u t / (t:ℂ)^2) + R t / k - (z/k^2) * (R t / t)

lemma mode_deriv (hu : Free r (Δ m) u du) (s : ℝ) {x : ℝ} (hx : x<0) :
    HasDerivAt (mode u) (drift r s u du x + freq r s*mode u x) x := by
  have hn := ofReal_ne_zero.mpr hx.ne
  apply ((hu.d x hx).div (dreal x) hn).congr_deriv
  simp only [drift,mode]
  field_simp
  ring

lemma phase_deriv (z w : ℂ) {x : ℝ} (hx : x<0) :
    HasDerivAt (wave z w) (wave z w x * (z/x + w)) x := by
  apply ((power_deriv z x hx).mul ((dreal x).const_mul w).cexp).congr_deriv
  rw [wave]
  ring

set_option maxHeartbeats 900000 in
lemma lead_deriv (hu : Free r (Δ m) u du) (s : ℝ) (z : ℂ)
    (hn : w + freq r s ≠ 0) {x : ℝ} (hx : x<0) :
    HasDerivAt (lead z w (w+freq r s) u)
      (out z w u x + wave z w x * rest z (w+freq r s) u (drift r s u du) x) x := by
  have ht := ofReal_ne_zero.mpr hx.ne
  apply (((phase_deriv z w hx).mul (mode_deriv hu s hx)).mul
    (((hasDerivAt_const x z).div ((dreal x).mul_const ((w+freq r s)^2))
      (mul_ne_zero ht (pow_ne_zero _ hn))).const_sub (1/(w+freq r s)))).congr_deriv
  simp only [rest,out,Pi.div_apply,Pi.mul_apply]
  field_simp
  ring

lemma gains (h : BDData r s u du) (d : Decay 2 (drift r s u du)) (z k : ℂ) :
    Decay 2 (rest z k u (drift r s u du)) := by
  have j : Decay 0 (mode u) := Decay.zero h.incoming.1
  apply ((((j.division 2).scale (z*(1-z)/k^2)).add (d.scale k⁻¹)).sub
    ((d.byTime.lower (by decide : 2≤3)).scale (z/k^2))).change
  intro t _
  unfold rest
  ring

lemma amplitude (hu : Free r (Δ m) u du) (h : BDData r s u du)
    (d : Decay 2 (drift r s u du)) :
    ∃ C : ℂ, Decay 1 (fun t => mode u t - C*exp (freq r s*t)) := by
  obtain ⟨C,j,_⟩ := h
  let v (t : ℝ) := exp (-(freq r s)*t)
  have e : Decay 1 (fun t => mode u t*v t - C) := by
    apply tail_est (g:=fun t => v t * drift r s u du t) _ (by simpa only [sub_self,mode,v] using j.sub_const C)
      (by decide) (d.timesBound (boundedPhase (by simp [freq])))
    intro t ht
    apply (((mode_deriv hu s ht).mul ((dreal t).const_mul (-(freq r s))).cexp).sub_const C).congr_deriv
    unfold v
    ring
  refine ⟨C,(e.timesBound (boundedPhase (u:=freq r s) (by simp [freq]))).change ?_⟩
  intro x _
  unfold v
  rw [mul_sub,mul_left_comm,←exp_add,neg_mul,add_neg_cancel,exp_zero]
  ring

lemma mode_lead (hu : Free r (Δ m) u du) (h : BDData r s u du)
    (d : Decay 2 (drift r s u du)) (z k : ℂ) :
    ∃ C : ℂ, Decay 1 (fun t => mode u t * part z k t - C*exp (freq r s*t)) := by
  obtain ⟨C,b⟩ := amplitude hu h d
  have j : Decay 0 (mode u) := Decay.zero h.incoming.1
  refine ⟨C/k,((b.scale k⁻¹).sub (j.byTime.scale (z/k^2))).change ?_⟩
  intro t _
  unfold part
  ring

end MWZ.ExchangeSurface
