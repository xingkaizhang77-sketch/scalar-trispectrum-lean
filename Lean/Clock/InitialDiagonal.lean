module
public import Clock.InitialSurface
public import Clock.InitialAbel
/-! Resolve each initial SK surface into its total-energy and folded
frequencies, including the light-leg polynomial at the external energy x. -/
open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK.Initial
open InIn

def shape (r m s d x T : ℝ) :=
  ((x:ℂ)^2 - (Δ m-1)*I*s*x/T + (Δ m-1)/(T:ℂ)^2) +
    ((1/(T:ℂ)-I*s*x)*(d*I*r))

def part (l r m s d : ℝ) (u du v : Wave) (x T : ℝ) :=
  shape r m s d x T * demod r d u du T * C l r v (-T) 0

def freqAt (r s d x : ℝ) := s*x-d*r

variable {r m s : ℝ} {u du : Wave}

private theorem undo (s d x r T : ℝ) (u du : Wave) :
    exp (I*(freqAt r s d x:ℂ)*T) * demod r d u du T =
      exp (I*x*s*T) * D r d u du T := by
  unfold demod freqAt
  rw [← mul_assoc,← exp_add]
  congr 2
  push_cast
  ring

theorem resolve_single (m x e T : ℝ) (u du : Wave) (hr : 0 < r) (hs : s^2=1) :
    weightAt e T * single m x s u du T =
      tail m e (freqAt r s s x) (fun t => shape r m s s x t * demod r s u du t) T +
      tail m e (freqAt r s (-s) x) (fun t => shape r m s (-s) x t * demod r (-s) u du t) T := by
  have eq (d : ℝ) : tail m e (freqAt r s d x) (fun t => shape r m s d x t * demod r d u du t) T =
      weightAt e T * ((T:ℂ)^Δ m * exp (I*x*s*T) *
        (shape r m s d x T * D r d u du T)) := by
    unfold tail
    linear_combination weightAt e T * (T:ℂ)^Δ m * shape r m s d x T *
      undo s d x r T u du
  rw [eq,eq,← mul_add,← mul_add,single]
  congr 2
  have hr' := ofReal_ne_zero.mpr hr.ne'
  have hs' : (s:ℂ)^2=1 := by exact_mod_cast hs
  unfold shape D
  rw [ofReal_neg]
  generalize (x:ℂ)^2 - (Δ m-1)*I*s*x/T + (Δ m-1)/(T:ℂ)^2 = A
  generalize 1/(T:ℂ)-I*s*x = B
  field_simp
  ring_nf
  simp only [hs']
  ring

theorem resolve (l m x e T : ℝ) (u du v : Wave) (hr : 0 < r) (hs : s^2=1) :
    weightAt e T * (single m x s u du T * C l r v (-T) 0) =
      tail m e (freqAt r s s x) (part l r m s s u du v x) T +
      tail m e (freqAt r s (-s) x) (part l r m s (-s) u du v x) T := by
  have e1 := congrArg (· * C l r v (-T) 0) (resolve_single m x e T u du hr hs)
  simpa only [tail,part,add_mul,mul_assoc] using e1

private theorem cd {f g : Wave} (h : ∀ T : ℝ, 0 < T → HasDerivAt f (g T) T)
    (hg : ContinuousOn g (Ioi 0)) : ContDiffOn ℝ 1 f (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,
    contDiffOn_zero]
  exact ⟨fun T ht => (h T ht).differentiableAt.differentiableWithinAt,by simp,
    hg.congr fun T ht => (h T ht).deriv⟩

theorem C_regular (l : ℝ) (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0) :
    ContDiffOn ℝ 1 (fun t => C l r u (-t) 0) (Ioi 0) := by
  exact cd (g := fun T => integrand l r u (-T))
    (fun _ h => time_deriv l hu bd hm h le_rfl)
    ((integrand_cont l hu).comp continuous_neg.continuousOn fun _ h => neg_lt_zero.mpr h)

theorem demod_regular {d : ℝ} (hu : Free r (Δ m) u du) (hr : 0 < r) (hd : d^2=1) :
    ContDiffOn ℝ 1 (demod r d u du) (Ioi 0) := by
  apply cd (g := fun T => exp (I*r*d*T) * ((d:ℂ)*extra m/(2*I*r)) * H u T / (T:ℂ)^2)
    (fun _ h => demod_deriv hu hr hd h)
  have c : ContinuousOn (H u) (Ioi 0) :=
    fun t ht => (H_deriv hu ht).continuousAt.continuousWithinAt
  exact (((show Continuous (fun T : ℝ => exp (I*r*d*T)) by fun_prop).continuousOn.mul
    continuousOn_const).mul c).div (continuous_ofReal.pow 2).continuousOn fun _ h =>
      pow_ne_zero _ (ofReal_ne_zero.mpr (mem_Ioi.mp h).ne')

theorem demod_rate {d : ℝ} (hu : Free r (Δ m) u du) (bd : BDData r s u du)
    (hr : 0 < r) (hd : d^2=1) :
    deriv (demod r d u du) =O[atTop] fun T : ℝ => (T^2)⁻¹ := by
  have e : (fun T : ℝ => exp (I*r*d*T)) =O[atTop] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound 1
    exact .of_forall fun _ => by simp [norm_exp]
  have a := e.mul ((H_bound bd).const_mul_left ((d:ℂ)*extra m/(2*I*r)))
  have b : (fun T : ℝ => ((T:ℂ)^2)⁻¹) =O[atTop] fun T : ℝ => (T^2)⁻¹ := by
    apply IsBigO.of_bound 1
    exact .of_forall fun _ => by simp
  have h := a.mul b
  simp only [one_mul] at h
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [(demod_deriv hu hr hd hT).deriv,div_eq_mul_inv]
  ring

end Clock.Bulk.SK.Initial
