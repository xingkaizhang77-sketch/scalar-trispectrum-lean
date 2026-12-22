module
public import MWZ.OrdersDirectA
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum

def mean (F : Cutoffs → ℂ) : Field := fun e w =>
  let g := sampleAt F (-w.2)
  damping e (-w.1) * g (-w.1) + ∫ x in -w.2..-w.1, InIn.weightAt e x * g x

lemma mean_eq (F : Cutoffs → ℂ) (e r : ℝ) :
    mean F e (diagonal r) = observation F e r := by
  simp only [diagonal,mean,neg_neg];rfl

structure Stable (F : Cutoffs → ℂ) (x : ℂ) : Prop where
  reg : ∀ r, 0<r → ContinuousOn (sampleAt F r) (Ici r)
  result : Proven (mean F) x

lemma Closing {f : Wave} {l : ℂ} (hf : Tendsto f future (𝓝 l)) :
    Proven (fun _ w => f w.2) l := by
  refine ⟨⟨fun _ => l,tendsto_const_nhds,.of_forall fun _ =>
    ⟨fun _ => l,tendsto_const_nhds,.of_forall fun _ => hf⟩⟩,
    ⟨fun _ => l,tendsto_const_nhds,.of_forall fun _ =>
    ⟨f,hf,.of_forall fun _ => tendsto_const_nhds⟩⟩,
    ⟨f,hf,.of_forall fun x =>
    ⟨fun _ => f x,tendsto_const_nhds,.of_forall fun _ => tendsto_const_nhds⟩⟩,
    fun _ => l,tendsto_const_nhds,.of_forall fun _ => hf.comp tendsto_snd⟩

lemma Timed {f : ℝ → Wave} {g u : Wave} {l : ℂ}
    (a : ∀ e, 0<e → Tendsto (f e) future (𝓝 (g e)))
    (b : Tendsto g pos0 (𝓝 l))
    (c : ∀ r, r<0 → Tendsto (fun e => f e r) pos0 (𝓝 (u r)))
    (d : Tendsto u future (𝓝 l)) :
    Proven (fun e w => f e w.2) l := by
  refine ⟨⟨_,b,Eventually.mono self_mem_nhdsWithin fun e he =>
    ⟨fun _ => g e,tendsto_const_nhds,.of_forall fun _ => a e he⟩⟩,
    ⟨_,b,Eventually.mono self_mem_nhdsWithin fun e he =>
    ⟨_,a e he,.of_forall fun _ => tendsto_const_nhds⟩⟩,
    ⟨_,d,negTop.mono fun x hx =>
    ⟨_,c x hx,.of_forall fun _ => tendsto_const_nhds⟩⟩,
    _,b,Eventually.mono self_mem_nhdsWithin fun e he => (a e he).comp tendsto_snd⟩

namespace Stable
variable {F G : Cutoffs → ℂ} {x y : ℂ}

lemma congr (h : Stable F x) (e : ∀ w : Cutoffs, w.a≤w.b → G w = F w) :
    Stable G x := by
  have a (r : ℝ) (hr : 0<r) : EqOn (sampleAt G r) (sampleAt F r) (Ici r) := by
    intro t ht
    rw [sampleAt,sampleAt,dite_eq_left ⟨hr,hr.trans_le ht⟩,dite_eq_left ⟨hr,hr.trans_le ht⟩]
    exact e _ (neg_le_neg ht)
  refine ⟨fun r hr => (h.reg r hr).congr (a r hr),h.result.congr ?_⟩
  intro ε _ T r ht hr hn
  have g := a (-r) (neg_pos.mpr hn)
  have t := neg_le_neg (ht.le.trans hr.le)
  simp only [mean,g t]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le t] at hz
  dsimp only;rw [g hz.1]

lemma add (h : Stable F x) (k : Stable G y) : Stable (fun w => F w + G w) (x+y) := by
  have v (a t : ℝ) : sampleAt (fun w => F w + G w) a t = sampleAt F a t + sampleAt G a t := by
    unfold sampleAt; split <;> simp
  constructor
  · intro r hr; rw [show sampleAt (fun w => F w + G w) r = _ from funext (v r)]
    exact (h.reg r hr).add (k.reg r hr)
  refine (h.result.add k.result).congr ?_
  intro e _ T r ht hr hn
  have t := neg_le_neg (ht.le.trans hr.le)
  have s : uIcc (-r) (-T) ⊆ Ici (-r) := by rw [uIcc_of_le t];exact Icc_subset_Ici_self
  have a := (show Continuous (InIn.weightAt e) by unfold InIn.weightAt;fun_prop).continuousOn
    (s:=uIcc (-r) (-T))
  simp only [mean,v,mul_add]
  rw [intervalIntegral.integral_add (f:=fun t => InIn.weightAt e t * sampleAt F (-r) t)
    (g:=fun t => InIn.weightAt e t * sampleAt G (-r) t)
    (a.mul ((h.reg _ (neg_pos.mpr hn)).mono s)).intervalIntegrable
    (a.mul ((k.reg _ (neg_pos.mpr hn)).mono s)).intervalIntegrable]
  ring

lemma mul (h : Stable F x) {B : Wave} (u : Tendsto B future (𝓝 y)) :
    Stable (fun w => B w.b * F w) (y*x) := by
  have a (r : ℝ) : sampleAt (fun w => B w.b * F w) r = fun t => B (-r) * sampleAt F r t := by
    funext t;unfold sampleAt;split <;> simp
  constructor
  · intro r hr; rw [a]
    exact continuousOn_const.mul (h.reg r hr)
  refine ((Closing u).mul h.result).congr ?_
  intro e _ T r _ _ _
  simp only [mean,a,neg_neg,mul_left_comm (InIn.weightAt e _) (B r),intervalIntegral.integral_const_mul]
  ring

lemma scale (h : Stable F x) (c : ℂ) : Stable (fun w => c * F w) (c*x) :=
  h.mul (B:=fun _ => c) tendsto_const_nhds

lemma sub (h : Stable F x) (k : Stable G y) : Stable (fun w => F w - G w) (x-y) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using h.add (k.scale (-1))

lemma future {B : Wave} (u : Tendsto B Clock.Bulk.future (𝓝 y)) :
    Stable (fun w => B w.b) y := by
  have a (r t : ℝ) (hr : 0<r) (ht : 0<t) :
      sampleAt (fun w => B w.b) r t = B (-r) := by rw [sampleAt,dite_eq_left ⟨hr,ht⟩]
  have n (e) : Continuous (damping e) := by unfold damping;fun_prop
  constructor
  · exact fun r hr => continuousOn_const.congr fun t ht => a _ _ hr (hr.trans_le ht)
  have k := Timed (f:=fun e t => damping e (-t) * B t) (g:=fun _ => y) (u:=B)
    (fun e _ => by
      have z := (((n e).tendsto 0).comp (neg_of_future.mono_right nhdsWithin_le_nhds)).mul u
      simpa [Function.comp_def,damping] using z)
    tendsto_const_nhds (fun r _ => by
      have v : Continuous (fun e => damping e (-r)*B r) := by unfold damping;fun_prop
      simpa [damping] using ((v.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))) u
  refine k.congr ?_
  intro e _ T r ht hr hn
  have i := (show Continuous (InIn.weightAt e) by unfold InIn.weightAt;fun_prop).intervalIntegrable (-r) (-T) (μ:=volume)
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=damping e) (f':=fun t => -InIn.weightAt e t)
    (fun t _ => damping_deriv e t) i.neg
  rw [intervalIntegral.integral_neg] at z
  have w : (∫ t in -r..-T, InIn.weightAt e t * sampleAt (fun w => B w.b) (-r) t) =
      (∫ t in -r..-T, InIn.weightAt e t * B r) := by
    apply intervalIntegral.integral_congr
    intro t h
    dsimp only
    rw [a _ _ (neg_pos.mpr hn) (General.uIcc_subset_Ioi (neg_pos.mpr hn)
      (neg_pos.mpr (ht.trans neg_one_lt_zero)) h),neg_neg]
  rw [mean]
  dsimp only
  rw [w,a _ _ (neg_pos.mpr hn) (neg_pos.mpr (ht.trans neg_one_lt_zero)),neg_neg,
    intervalIntegral.integral_mul_const]
  linear_combination B r*z

end Stable
end MWZ.Orders
