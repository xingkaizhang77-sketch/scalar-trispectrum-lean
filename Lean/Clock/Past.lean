module
public import Clock.ShiftEndpoint
/-! At the past end the Wronskian is between two modes of the same
frequency. Its leading plane waves cancel. This statement concerns
the derivative-mixing shift, not a generic SK integration by parts. -/
open Complex Filter Asymptotics
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

abbrev pastBound (f : Wave) := f =O[atBot] fun _ => (1:ℝ)
def freq (k s : ℝ) : ℂ := -I*k*s

/-- Positive frequency and its canonical momentum at past infinity,
or their conjugates. The constant includes the Wronskian convention. -/
def BDData (k s : ℝ) (u v : Wave) : Prop :=
  ∃ C : ℂ, Tendsto (fun x : ℝ => u x / x * exp (-freq k s*x)) atBot (𝓝 C) ∧
    Tendsto (fun x : ℝ => v x / x * exp (-freq k s*x)) atBot (𝓝 (freq k s*C))

def Incoming (k s : ℝ) (u v : Wave) : Prop :=
  pastBound (fun x : ℝ => u x/x) ∧
  Tendsto (fun x : ℝ => (v x-freq k s*u x)/x) atBot (𝓝 0)

private lemma plane_bound (k s : ℝ) :
    pastBound (fun x : ℝ => exp (freq k s*x)) := by
  apply IsBigO.of_bound 1
  exact .of_forall fun x => by simp [freq,Complex.norm_exp]

private lemma vanishes {f g : Wave} (h : Tendsto f atBot (𝓝 0)) (k : pastBound g) :
    Tendsto (fun x => f x*g x) atBot (𝓝 0) :=
  h.zero_mul_isBoundedUnder_le ((isBigO_one_iff ℝ).mp k)

theorem BDData.incoming {k s : ℝ} {u v : Wave} (h : BDData k s u v) :
    Incoming k s u v := by
  obtain ⟨C,hc,hv⟩ := h
  have e (x : ℝ) : exp (-freq k s*x) * exp (freq k s*x) = 1 := by
    rw [← exp_add,neg_mul,neg_add_cancel,exp_zero]
  constructor
  · have w := (hc.isBigO_one ℝ).mul (plane_bound k s)
    simpa only [mul_assoc,e,mul_one,one_mul] using w
  · have w := hv.sub (hc.const_mul (freq k s))
    rw [sub_self] at w
    apply (vanishes w (plane_bound k s)).congr'
    exact .of_forall fun x => by
      simp only [sub_mul,mul_assoc,e,mul_one]
      ring

private lemma past_inv : Tendsto (fun x : ℝ => (x:ℂ)⁻¹) atBot (𝓝 0) := by
  simpa using (tendsto_inv_atBot_zero (𝕜 := ℝ)).ofReal

theorem light_incoming (k s : ℝ) (N : ℂ) (hs : (s:ℂ)^2=1) :
    Incoming k s (light k s N hs).f (light k s N hs).v := by
  apply BDData.incoming
  refine ⟨I*k*s*N,?_,?_⟩
  · have e := ((past_inv.add_const (I*k*s)).mul_const N)
    rw [zero_add] at e
    apply e.congr'
    filter_upwards [eventually_lt_atBot 0] with x hx
    have n := ofReal_ne_zero.mpr hx.ne
    simp only [light,plane,freq,neg_mul,neg_neg]
    field_simp
    simp only [mul_assoc, ← exp_add, neg_add_cancel, exp_zero]
    ring
  · have e : freq k s*(I*k*s*N) = (k:ℂ)^2*N := by
      unfold freq
      ring_nf
      simp [I_sq,hs]
    rw [e]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot 0] with x hx
    have n := ofReal_ne_zero.mpr hx.ne
    simp only [light,plane,freq,neg_mul,neg_neg]
    field_simp
    simp only [mul_assoc, ← exp_add, neg_add_cancel, exp_zero]
    ring

def earlyBracket (l : ℝ) (U : Leg) (u v : Wave) (x : ℝ) :=
  ((ix l*power (ix l) x/x*U.f x+power (ix l) x*U.v x)*u x -
    power (ix l) x*U.f x*v x)/(x:ℂ)^2

theorem early_zero {k s : ℝ} {U : Leg} {u v : Wave} (l : ℝ)
    (h : Incoming k s U.f U.v) (g : Incoming k s u v) :
    Tendsto (earlyBracket l U u v) atBot (𝓝 0) := by
  have hp : pastBound (power (ix l)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_lt_atBot 0] with x hx
    rw [power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr hx)]
    simp [ix]
  have v0 := h.2.add ((vanishes past_inv h.1).const_mul (ix l))
  rw [mul_zero,add_zero] at v0
  have a := vanishes v0 g.1
  have b := vanishes g.2 h.1
  have c := a.sub b
  rw [sub_zero] at c
  apply (vanishes c hp).congr'
  filter_upwards [eventually_lt_atBot 0] with x hx
  have n := ofReal_ne_zero.mpr hx.ne
  unfold earlyBracket
  field_simp
  ring


/-- Difference of the two *ordered* integrals and the local shift for
the physical light legs. Both cross-branch contractions are present. -/
def shiftError {r m : ℝ} (l s : ℝ) (hs : (s:ℂ)^2=1) (N d h : ℂ)
    (D : Kernel r (Δ m)) (x : ℝ) (c : Cutoffs) :=
  let w := c.window l m
  let U := light r s N hs
  let V := light r (-↑s) N (by simpa using hs)
  let G := w.solve (forward w D (charge w V)) _ (ccharge w U)
  (w.solve (forward w D (full w V d l h)) _ (cfull w U d l h)).f x -
    ((1-d)*G.f x + (-I*d*h)*(power (ix l) x*U.f x))

/-- No hierarchy between the two cutoffs is needed. The equality is
pointwise at each fixed outer time, prior to integration at that vertex. -/
theorem shiftError_zero {r m : ℝ} (l s : ℝ) (hs : (s:ℂ)^2=1) (N d h : ℂ)
    (D : Kernel r (Δ m)) (hm : m ≠ 0)
    (inU : BDData r (-s) D.u D.du) (inV : BDData r s D.v D.dv)
    (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1) (x : ℝ) (hx : x < 0)
    {ι : Type} {f : Filter ι} (C : ι → Cutoffs)
    (ha : Tendsto (fun i => (C i).a) f atBot)
    (hb : Tendsto (fun i => (C i).b) f future) :
    Tendsto (fun i => shiftError l s hs N d h D x (C i)) f (𝓝 0) := by
  let U := light r s N hs
  let V := light r (-↑s) N (by simpa using hs)
  have jp : Incoming r s U.f U.v := light_incoming r s N hs
  have jm : Incoming r (-s) V.f V.v := by
    simpa only [ofReal_neg] using light_incoming r (-s) N (by simpa using hs)
  have a := (((early_zero l jp inV.incoming).comp ha).const_mul (-D.u x)).add
    (((early_zero l jm inU.incoming).comp ha).const_mul (D.v x))
  have b := (futureShift_zero l D hm (-1) (by norm_num) x s N hs).comp hb
  have e := (a.add b).const_mul (-I*d*h)
  simp only [mul_zero,add_zero] at e
  apply e.congr'
  refine .of_forall fun i => ?_
  simp only [Function.comp_apply,dite_eq_left (C i).hb]
  have eq := shift_contour ((C i).window l m) U V D rfl d l h rfl hh x hx
  unfold shiftError
  dsimp only
  dsimp only [U,V] at eq
  erw [eq,add_sub_cancel_left]
  simp only [pastShift,futureShift,shiftBracket,rate,Cutoffs.window,
    earlyBracket,U,V,Pi.mul_apply]
end Clock.Bulk
