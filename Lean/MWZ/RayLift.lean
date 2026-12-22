module
public import MWZ.SectorPast
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Boundary values of the outgoing Bessel integral in logarithmic time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Ray
open MWZ.LogPlane

open Clock.BD.Schlafli
variable {k m x y : ℝ}
def point (x y : ℝ) := (x:ℂ) + y*I
def argZ (k : ℝ) (z : ℂ) := beta * k * exp z
def powerZ (z : ℂ) := exp (3/2*z)*BD.Schlafli.factor
def data (k m : ℝ) (z : ℂ) : State :=
  let w := argZ k z
  let a := powerZ z
  (a*continuation m w,a*(3/2*continuation m w + w*BD.Schlafli.speed m w))

lemma positive (hk : 0<k) (hy : 0<y) (hy' : y<Real.pi) (x : ℝ) :
    0 < (argZ k (point x y)).re := by
  have s := Real.sin_pos_of_pos_of_lt_pi hy hy'
  simp [argZ,beta,point,mul_re,exp_im]
  nlinarith [mul_pos hk (mul_pos (Real.exp_pos x) s)]

lemma bottom (k x : ℝ) : argZ k (point x 0) = BD.Schlafli.edge (-k*time x) := by
  simp [point,argZ,beta,BD.Schlafli.edge,time,ofReal_exp]
  ring

lemma base (k m x : ℝ) :
    data k m (point x 0) = LogPlane.dataAt (BD.Schlafli.mode k m) (dmode k m) x := by
  have h : (↑(-time x):ℂ)^(3/2:ℂ) = exp (3/2*point x 0) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (neg_pos.mpr (negative x)).ne')]
    rw [time,neg_neg,← ofReal_log (Real.exp_pos x).le,Real.log_exp]
    simp [point,mul_comm]
  have b : BD.Schlafli.edge (-k*time x) = beta*(-(k:ℂ))*time x := by
    simp [BD.Schlafli.edge,beta]
    ring
  simp only [data,bottom,LogPlane.dataAt,BD.Schlafli.mode,dmode,Bulk.power,h,outgoing,powerZ,b]
  have f := ofReal_ne_zero.mpr (negative x).ne
  congr 1
  · ring
  · field_simp

lemma half (hk : 0<k) (x : ℝ) :
    ContinuousOn (fun y => data k m (point x y)) (Ico 0 Real.pi) := by
  let u := fun y => argZ k (point x y)
  have e : Continuous u := by unfold u argZ point;fun_prop
  have a (y) (h : y ∈ Ico 0 Real.pi) : u y ∈ rightSide ∧ u y ∈ slitPlane := by
    rcases h.1.eq_or_lt with z|z
    · subst y
      unfold u
      rw [bottom]
      exact ⟨by simp [rightSide,BD.Schlafli.edge],edge_slit (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) (negative _))⟩
    have i := positive hk z h.2 x
    exact ⟨i.le,mem_slitPlane_iff.mpr (.inl i)⟩
  have c : ContinuousOn (fun y => continuation m (u y)) (Ico 0 Real.pi) :=
    fun y hy => (continuation_cont m (a y hy).2).comp e.continuousWithinAt (fun t ht => (a t ht).1)
  have d : ContinuousOn (fun y => BD.Schlafli.speed m (u y)) (Ico 0 Real.pi) :=
    fun y hy => (speed_cont m (a y hy).2).comp e.continuousWithinAt (fun t ht => (a t ht).1)
  have b : Continuous (fun y => powerZ (point x y)) := by unfold powerZ point;fun_prop
  exact (b.continuousOn.mul c).prodMk (b.continuousOn.mul ((continuousOn_const.mul c).add (e.continuousOn.mul d)))

lemma inside (m : ℝ) (hm : m≠0) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (continuation m) (BD.Schlafli.speed m w) w ∧
    HasDerivAt (BD.Schlafli.speed m) (acceleration m w) w := by
  have o : ∀ᶠ u : ℂ in 𝓝 w, 0 < u.re := continuous_re.continuousAt.eventually (lt_mem_nhds hw)
  obtain ⟨a,b⟩ := equation m hm hw
  rw [kernel_eq m hm hw,speed_eq m hm hw] at b
  rw [speed_eq m hm hw] at a
  exact ⟨a.congr_of_eventuallyEq (o.mono fun _ h => (kernel_eq m hm h).symm),
      b.congr_of_eventuallyEq (o.mono fun _ h => (speed_eq m hm h).symm)⟩
end MWZ.Ray
