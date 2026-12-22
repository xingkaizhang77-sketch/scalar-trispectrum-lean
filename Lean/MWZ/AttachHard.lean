module
public import MWZ.AttachPath
/-! In the second contraction in class (c) the hard line itself
depends on the soft momentum. Only its continuity is needed after
subtracting the particular soft solution at the actual hard routing. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Attach
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad
variable {p : Model} {j : Vec} {k : Mom} {m r t : ℝ}

def route (K : Mom) (s : ℝ) : Mom := fun n => if n=3 then ray s else K n
lemma shifted (j : Vec) : Tendsto (fun s => mag (j+ray s)) pos0 (𝓝 (mag j)) := by
  have a : Continuous (fun s => mag (j+ray s)) := by
    simp [mag,scalar,Fin.sum_univ_succ,ray]
    fun_prop
  have e : ray 0 = 0 := by funext i;fin_cases i <;> rfl
  simpa only [e,add_zero] using (a.continuousAt (x := (0:ℝ))).tendsto.mono_left
    (show pos0 ≤ 𝓝 0 from nhdsWithin_le_nhds)

lemma mode_cont (hm : m ≠ 0) (hr : 0<r) (ht : t<0) :
    ContinuousAt (fun k => BD.Schlafli.mode k m t) r := by
  have e (k : ℝ) (u : (k*t)<0) : BD.Schlafli.mode k m t =
      Bulk.power (3/2) t * (BD.Schlafli.mode 1 m (k*t) / Bulk.power (3/2) (k*t)) := by
    have n : Bulk.power (3/2) (k*t) ≠ 0 :=
      cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr u).ne'))
    rw [BD.Schlafli.mode,BD.Schlafli.mode,neg_mul,neg_one_mul,mul_div_cancel_left₀ _ n]
  have h : r*t < 0 := mul_neg_of_pos_of_neg hr ht
  have f : ContinuousAt (fun k => k*t) r := continuousAt_id.mul continuousAt_const
  have v := (BD.Schlafli.free (by norm_num : (0:ℝ)<1) hm).d (r*t) h
  have w := power_deriv (3/2) (r*t) h
  have z : Bulk.power (3/2) (r*t) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr h).ne'))
  apply (continuousAt_const (y := Bulk.power (3/2) t) |>.mul
    ((v.continuousAt.div w.continuousAt z).comp (f := fun k => k*t) f)).congr
  filter_upwards [f.eventually (gt_mem_nhds h)] with x hx
  exact (e x hx).symm

lemma moving_prop (p : Model) (hj : 0<mag j) (a : Signs 3) (t : Times 3)
    (ht : ∀ i, t i < 0) :
    Tendsto (fun s => prop p (j+ray s) a t 0 1) pos0 (𝓝 (prop p j a t 0 1)) := by
  have h (i : Fin 3) : Tendsto (fun s => BD.Schlafli.mode (mag (j+ray s)) p.m (t i)) pos0
      (𝓝 (BD.Schlafli.mode (mag j) p.m (t i))) :=
    (mode_cont (m := p.m) (Action.mu_pos p.principal).ne' hj (ht i)).tendsto.comp (shifted j)
  have u := (h 0).mul (h 1).star
  have v := (h 0).star.mul (h 1)
  simp only [prop,Dline,heavy_eq]
  cases a 0 <;> cases a 1 <;> cases h' : decide (t 1 < t 0) <;>
    simp only [QFT.InIn.propagator,ite_true,Bool.false_eq_true,ite_false] <;>
    first | exact u | exact v

theorem moving (p : Model) (hj : 0<mag (k 0)) (q d : Bool)
    (a : Signs 3) (t : Times 3) (ht : ∀ i, t i<0) :
    Tendsto (fun s => rightC p (Attach.route k s) q d a t) pos0
      (𝓝 (rightC p (Attach.route k 0) q d a t)) := by
  have e : ray 0 = 0 := by funext i;fin_cases i <;> rfl
  change Tendsto (fun s => HC p k q d a t * prop p (k 0+ray s) a t 0 1 * prop p (k 1) a t 1 2)
    pos0 (𝓝 (HC p k q d a t * prop p (k 0+ray 0) a t 0 1 * prop p (k 1) a t 1 2))
  rw [e,add_zero]
  exact ((moving_prop p hj a t ht).const_mul _).mul_const _
end MWZ.Attach
