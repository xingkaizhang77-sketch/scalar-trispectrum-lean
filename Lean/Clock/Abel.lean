module
public import Clock.RealTime

/-! Two successive operations. First remove the time cutoffs at fixed
ε>0, then take the Abel boundary value. Each inner limit is proved. -/
open Complex MeasureTheory Filter Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Clock.InIn
abbrev Reg := ℝ → ℝ → ℂ

def Evaluates (F : Reg) (v : ℂ) : Prop :=
  ∃ L : Wave, (∀ ε : ℝ, 0 < ε → Tendsto (F ε) (𝓝[>] 0) (𝓝 (L ε))) ∧
    Tendsto L (𝓝[>] 0) (𝓝 v)

variable {F G : Reg} {a b : ℂ}
lemma Evaluates.mul (h : Evaluates F a) (g : Evaluates G b) :
    Evaluates (fun e r => F e r * G e r) (a*b) := by
  obtain ⟨L,hi,hj⟩ := h
  obtain ⟨K,gi,gj⟩ := g
  exact ⟨_,fun e he => (hi e he).mul (gi e he),hj.mul gj⟩

lemma Evaluates.add (h : Evaluates F a) (g : Evaluates G b) :
    Evaluates (fun e r => F e r + G e r) (a+b) := by
  obtain ⟨L,hi,hj⟩ := h
  obtain ⟨K,gi,gj⟩ := g
  exact ⟨_,fun e he => (hi e he).add (gi e he),hj.add gj⟩

lemma Evaluates.bar (h : Evaluates F a) :
    Evaluates (fun e r => conj (F e r)) (conj a) := by
  obtain ⟨L,hi,hj⟩ := h
  exact ⟨_,fun e he => (continuous_star.continuousAt.tendsto.comp (hi e he)),
    continuous_star.continuousAt.tendsto.comp hj⟩

lemma Evaluates.scale (h : Evaluates F a) (c : ℂ) :
    Evaluates (fun e r => c*F e r) (c*a) := by
  obtain ⟨L,hi,hj⟩ := h
  exact ⟨_,fun e he => (hi e he).const_mul c,hj.const_mul c⟩

lemma Evaluates.congr (h : Evaluates F a) (heq : ∀ e r, 0 < r → r < 1 → F e r = G e r) :
    Evaluates G a := by
  obtain ⟨L,hi,hj⟩ := h
  refine ⟨L,fun e he => (hi e he).congr' ?_,hj⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with r hr hs using heq e r hr hs

def tilt (j : ℂ) (e : ℝ) := (e:ℂ)+j
def hard (w : ℝ) (p : ℂ → ℂ) (j : ℂ) : Reg :=
  fun e r => fp w p (tilt j e) r r⁻¹

lemma evaluate (w : ℝ) (p : ℂ → ℂ) (A B j : ℂ) (hj : j.re = 0) (hi : j.im ≠ 0)
    (hp : ∀ t, p t = 1+t+A*t^2+B*t^3) :
    Evaluates (hard w p j) (value w A B j) := by
  refine ⟨fun e => value w A B (tilt j e),fun e he => real_time w p A B hp
    (by simp [tilt,hj,he]) tendsto_id tendsto_inv_nhdsGT_zero,?_⟩
  have h : ContinuousAt (fun z => value w A B z) j := by
    unfold value
    exact ((continuousAt_id.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (.inr hi))).mul continuousAt_const).mul continuousAt_const
  apply h.tendsto.comp
  simpa using! ((continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).add_const j

def angle (w : ℝ) := (Real.pi:ℂ)*w/2-I*Real.pi/4
def leg (t : ℂ) := (1+t/2)^2
def three (r t u x : ℂ) := (1+r*x)*(1+t*x)*(1+u*x)
lemma Iphase (w : ℝ) : I^(-s w) = -Complex.exp (angle w) ∧
    (-I)^(-s w) = -Complex.exp (-angle w) := by
  rw [cpow_def_of_ne_zero I_ne_zero,cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero),
    log_I,log_neg_I]
  have e : (Real.pi:ℂ)/2*I* -s w = Real.pi*I+angle w := by
    unfold s ix angle
    ring_nf
    rw [I_sq]
    ring
  rw [neg_mul,neg_mul,e,neg_add,Complex.exp_add,Complex.exp_add,Complex.exp_neg (↑Real.pi*I),
    Complex.exp_pi_mul_I]
  simp

lemma leg_value (w : ℝ) (j : ℂ) : value w (1/4) 0 j = -(j^(-s w))*J w := by
  unfold value J
  rw [show 1/2+ix w=s w+2 by unfold s;ring,
    show ix w-3/2=s w from rfl,show ix w+5/2=s w+4 by unfold s; ring]
  field_simp [s_ne w]
  ring
lemma plus (w : ℝ) : Evaluates (hard w leg I) (Complex.exp (angle w)*J w) := by
  have h := evaluate w leg (1/4) 0 I (by simp) (by simp) (by intro; unfold leg; ring)
  rwa [leg_value,(Iphase w).1,neg_neg] at h
lemma minus (w : ℝ) : Evaluates (hard w leg (-I)) (Complex.exp (-angle w)*J w) := by
  have h := evaluate w leg (1/4) 0 (-I) (by simp) (by simp) (by intro; unfold leg; ring)
  rwa [leg_value,(Iphase w).2,neg_neg] at h

lemma cubic (w : ℝ) (r t u : ℂ) (hs : r+t+u = 1) (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) :
    Evaluates (fun e a => hard w (three r t u) (-I) e a - hard w (three r t u) I e a)
      (r*t*u*Q w r t u) := by
  have h (j : ℂ) (hj : j.re=0) (hi : j.im ≠ 0) :=
    evaluate w (three r t u) (r*t+r*u+t*u) (r*t*u) j hj hi
      (by intro x; unfold three; linear_combination x*hs)
  have v := (h (-I) (by simp) (by simp)).add ((h I (by simp) (by simp)).scale (-1))
  simp only [neg_one_mul, ← sub_eq_add_neg] at v
  convert v using 1
  unfold Q value
  rw [(Iphase w).1,(Iphase w).2,Complex.sinh,
    show s w+2=1/2+ix w by unfold s; ring]
  unfold angle
  field_simp [s_ne w]
  ring
end Clock.InIn
