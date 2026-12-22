module
public import MWZ.Background
public import Clock.Attractor

/-! Homogeneous variation of (2.1) on the prescribed rolling inflaton
in de Sitter space. M2 is the bare mass squared, of either sign.
The two heavy coordinates are varied independently and conjugacy is
imposed on the trajectory. No heavy background is specified in the
variational problem. -/
open Complex Clock Filter Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Action

def mu (M2 c l : ℝ) := Real.sqrt (M2+(1-c)*l^2-9/4)

theorem mu_pos {M2 c l : ℝ} (hm : 9/4 < M2+(1-c)*l^2) : 0 < mu M2 c l :=
  Real.sqrt_pos.mpr (sub_pos.mpr hm)

theorem mu_sq {M2 c l : ℝ} (hm : 9/4 < M2+(1-c)*l^2) :
    mu M2 c l ^ 2 + 9/4 = M2+(1-c)*l^2 := by
  rw [mu,Real.sq_sqrt (sub_nonneg.mpr hm.le),sub_add_cancel]

def timePart (v : ℂ) : Grad := fun i => if i = 0 then v else 0

/-- The action density per unit comoving volume in the original field
variables, evaluated on (2.3) with φ₀(t) = Λ λ t. The potential U is
arbitrary along the prescribed trajectory. -/
def rollingDensity (α Λ M2 c l : ℝ) (g : Grad) (U : Wave) (t : ℝ) (H J D E : ℂ) :=
  let p := timePart ((Λ:ℂ)*l)
  let φ := (Λ:ℂ)*l*t
  let Z := exp (-I/Λ*φ)
  let W := exp (I/Λ*φ)
  exp (3*(t:ℂ)) * original g p
    (fun i => Z*(timePart D i + -I/Λ*p i*H))
    (fun i => W*(timePart E i + I/Λ*p i*J))
    (Z*H) (W*J) (U t) M2 c α Λ

/-- The time components inserted in (2.1) are actual derivatives. -/
lemma rolling_deriv (Λ l : ℝ) {f : Wave} {t : ℝ} {v : ℂ}
    (hf : HasDerivAt f v t) (j : ℂ) :
    HasDerivAt (fun s : ℝ => exp (j/Λ*((Λ:ℂ)*l*s))*f s)
      (exp (j/Λ*((Λ:ℂ)*l*t))*(v+j/Λ*((Λ:ℂ)*l)*f t)) t :=
  rotate_deriv (by simpa using (dreal t).const_mul ((Λ:ℂ)*l)) hf j Λ

theorem rolling_eq (α Λ M2 c l : ℝ) (g : Grad) (U : Wave) (hg : g 0 = -1)
    (hΛ : 0 < Λ) (t : ℝ) (H J D E : ℂ) :
    rollingDensity α Λ M2 c l g U t H J D E =
    exp (3*(t:ℂ)) * (((l:ℂ)*Λ)^2/2 - U t) + homogeneous α l t Λ c M2 H J D E := by
  have hn := ofReal_ne_zero.mpr hΛ.ne'
  have hz : exp (-I/Λ*((Λ:ℂ)*l*t)) = z l t := by
    rw [z,ix];congr 1;field_simp
  have hw : exp (I/Λ*((Λ:ℂ)*l*t)) = conj (z l t) := by
    rw [dagger_phase,ix];congr 1;field_simp
  unfold rollingDensity
  dsimp only
  rw [rotate]
  simp [timePart,normSq,hg,hz,hw,homogeneous,interaction]
  ring

/-- Euler–Lagrange condition for the conjugate direction. Each partial
derivative is taken in the original action after the change of variables.
Only the field velocity and the derivative of the conjugate momentum
are required to exist. -/
def Euler (α Λ M2 c l : ℝ) (g : Grad) (U f v : Wave) : Prop :=
  let L := rollingDensity α Λ M2 c l g U
  ∀ t : ℝ, HasDerivAt f (v t) t ∧
    HasDerivAt (fun s => deriv (fun E => L s (f s) (conj (f s)) (v s) E) (conj (v s)))
      (deriv (fun J => L t (f t) J (v t) (conj (v t))) (conj (f t))) t

variable {α Λ M2 c l : ℝ} {g : Grad} {U f v : Wave}

/-- Both independent variations are differentiable, including for an
arbitrary pure inflaton term. -/
theorem partials (hg : g 0 = -1) (hΛ : 0 < Λ) (t : ℝ) (H J D E : ℂ) :
    let L := rollingDensity α Λ M2 c l g U
    HasDerivAt (fun x => L t H J D x) (exp (3*(t:ℂ))*D) E ∧
    HasDerivAt (fun x => L t H x D E)
      (exp (3*(t:ℂ)) * (-(M2+(1-(c:ℂ))*(l:ℂ)^2)*H + α * exp (ix l*t))) J := by
  simp only [rolling_eq _ _ _ _ _ _ _ hg hΛ,homogeneous,interaction]
  have hn := ofReal_ne_zero.mpr hΛ.ne'
  constructor
  · apply (((((hasDerivAt_id' E).mul_const D).sub_const _).add_const _).const_mul _ |>.const_add _).congr_deriv
    ring
  · have u := hasDerivAt_id' J
    apply ((((u.const_mul ((M2:ℂ)*H)).const_sub (E*D)).add
      ((u.const_mul ((1-c:ℂ)/(Λ:ℂ)^2*(-((l:ℂ)*Λ)^2)*H)).add
        (((u.const_mul (conj (z l t))).const_add (z l t*H)).const_mul (α:ℂ)))).const_mul
          (exp (3*(t:ℂ))) |>.const_add _).congr_deriv
    rw [dagger_phase]
    field_simp
    ring

/-- (2.7) follows from the variational equation. Differentiability
of v follows from differentiability of its canonical momentum. -/
theorem euler_iff (hg : g 0 = -1) (hΛ : 0 < Λ) (hm : 9/4 < M2+(1-c)*l^2) :
    Euler α Λ M2 c l g U f v ↔
    (∀ t, HasDerivAt f (v t) t) ∧
    ∀ t : ℝ, HasDerivAt v ((α:ℂ)*exp (ix l*t) - 3*v t -
      ((mu M2 c l:ℂ)^2+9/4)*f t) t := by
  have h (t : ℝ) := partials (α := α) (l := l) (c := c) (M2 := M2) (U := U)
    hg hΛ t (f t) (conj (f t)) (v t) (conj (v t))
  have e : (mu M2 c l:ℂ)^2+9/4 = M2+(1-(c:ℂ))*(l:ℂ)^2 := by
    simpa using congrArg Complex.ofReal (mu_sq hm)
  have d (t : ℝ) := ((dreal t).const_mul 3).cexp
  simp only [Euler,(h _).1.deriv,(h _).2.deriv,e]
  constructor
  · intro a
    refine ⟨fun t => (a t).1,fun t => ?_⟩
    have k := (a t).2.mul (((dreal t).const_mul (-3)).cexp)
    have jk : (fun s : ℝ => exp (3*(s:ℂ))*v s) *
        (fun s : ℝ => exp (-3*(s:ℂ))) = v := by
      funext s
      rw [Pi.mul_apply,neg_mul,mul_right_comm,← exp_add,add_neg_cancel,exp_zero,one_mul]
    rw [jk] at k
    apply k.congr_deriv
    rw [neg_mul (3:ℂ) (t:ℂ),exp_neg]
    field_simp
    ring
  · rintro ⟨a,b⟩ t
    refine ⟨a t,?_⟩
    apply ((d t).mul (b t)).congr_deriv
    ring

def PastBound (f v : Wave) : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, t ≤ 0 → ‖f t‖ ≤ C ∧ ‖v t‖ ≤ C

theorem initial (α : ℝ) (U : Wave) (hg : g 0 = -1) (hΛ : 0 < Λ)
    (hm : 9/4 < M2+(1-c)*l^2) (x y : ℂ) :
    ∃ f v : Wave, f 0 = x ∧ v 0 = y ∧ Euler α Λ M2 c l g U f v := by
  obtain ⟨F,V,a,b,d⟩ := initial_solution α l _ x y (mu_pos hm)
  exact ⟨F,V,a,b,(euler_iff hg hΛ hm).mpr d⟩

theorem bounded_solution (α : ℝ) (U : Wave) (hg : g 0 = -1) (hΛ : 0 < Λ)
    (hm : 9/4 < M2+(1-c)*l^2) :
    ∃ f v : Wave, Euler α Λ M2 c l g U f v ∧ PastBound f v := by
  let m := mu M2 c l
  exact ⟨driven α l m,fun t => ix l * driven α l m t,(euler_iff hg hΛ hm).mpr
    ⟨fun t => (Background.particular α l m t).1,fun t => (Background.particular α l m t).2⟩,
    driven_bounded α l m⟩

lemma z_driven (α l m t : ℝ) : z l t * driven α l m t = χ α l m := by
  simp only [z,driven,neg_mul,exp_neg,inv_mul_cancel_left₀ (exp_ne_zero _)]

theorem settles (hg : g 0 = -1) (hΛ : 0 < Λ) (hm : 9/4 < M2+(1-c)*l^2)
    (h : Euler α Λ M2 c l g U f v) :
    let m := mu M2 c l
    (∃ A B : ℂ, ∀ t : ℝ, f t - driven α l m t =
      A*exp ((-Δ m)*t) + B*exp ((-Δ (-m))*t)) ∧
    Tendsto (fun t => f t - driven α l m t) atTop (𝓝 0) ∧
    Tendsto (fun t => z l t * f t) atTop (𝓝 (χ α l m)) ∧
    (PastBound f v → f = driven α l m ∧ v = fun t => ix l * driven α l m t) := by
  intro m
  obtain ⟨d,j⟩ := (euler_iff hg hΛ hm).mp h
  obtain ⟨a,b,k⟩ := attractor α l m f v (mu_pos hm) d j
  refine ⟨a,b,?_,?_⟩
  · have e : Tendsto (fun t => z l t * (f t - driven α l m t)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa [z,ix,norm_exp] using tendsto_zero_iff_norm_tendsto_zero.mp b
    simpa only [mul_sub,z_driven,sub_add_cancel,zero_add] using e.add_const (χ α l m)
  · intro hb
    have r := k hb
    refine ⟨r,funext fun t => ?_⟩
    rw [r] at d
    exact (d t).unique (Background.particular α l m t).1

/-- Perturb the original action about an arbitrary heavy field f.
The gradient data d and e can include the background velocity and
depend arbitrarily on the heavy perturbation parameter y. -/
def densityOn (α Λ M2 c l t : ℝ) (f : Wave) (X S T : ℂ) (g r : Grad)
    (V : ℂ → ℂ) (d e : ℂ → Grad) (x y : ℂ) :=
  let φ := (Λ:ℂ)*l*t+x*X
  let p := roll Λ l x r
  let H := f t + y*S
  let J := conj (f t) + y*T
  let Z := exp (-I/Λ*φ)
  let W := exp (I/Λ*φ)
  original g p (fun i => Z*(d y i + -I/Λ*p i*H)) (fun i => W*(e y i + I/Λ*p i*J))
    (Z*H) (W*J) (V x) M2 c α Λ

/-- What (2.15)–(2.17) assert about a background f, allowing f
to be specified only through its variational equation. -/
def VertexExpansion (α Λ M2 c l : ℝ) (g : Grad) (f : Wave) : Prop :=
  ∀ (t : ℝ) (X S T : ℂ) (r : Grad) (V : ℂ → ℂ) (d e : ℂ → Grad),
    let Z := z l t
    let B := χ α l (mu M2 c l)
    let Q := normSq g r
    (fun x => mixedPart (densityOn α Λ M2 c l t f X S T g r V d e) x -
      (x^2 * mixing c α Λ l Z (conj Z) B (conj B) X (r 0) S T +
       x^3 * cubic c α Λ l Z (conj Z) B (conj B) X (r 0) Q S T +
       x^4 * quartic c α Λ Z (conj Z) X Q S T)) =O[𝓝 0] fun x : ℂ => x^5

theorem vertices_of_euler (hg : g 0 = -1) (hΛ : 0 < Λ) (hm : 9/4 < M2+(1-c)*l^2)
    (h : Euler α Λ M2 c l g U f v) (hb : PastBound f v) :
    VertexExpansion α Λ M2 c l g f := by
  rw [((settles hg hΛ hm h).2.2.2 hb).1]
  intro t X S T r V d e
  exact from_original α l (mu M2 c l) t Λ c M2 X S T g r V d e hg (ofReal_ne_zero.mpr hΛ.ne')

set_option maxHeartbeats 2000000 in
/-- Exact dependence of the mixed density on the transient. Even the
unexpanded exponential source drops out of this difference. -/
theorem mixed_difference (hg : g 0 = -1) (F : Wave) (t : ℝ) (X S T : ℂ)
    (r : Grad) (V : ℂ → ℂ) (d e : ℂ → Grad) (x : ℂ) :
    mixedPart (densityOn α Λ M2 c l t f X S T g r V d e) x -
    mixedPart (densityOn α Λ M2 c l t F X S T g r V d e) x =
    (1-c:ℂ)/(Λ:ℂ)^2 * (-2*l*Λ*x*r 0 + x^2*normSq g r) * x *
      ((f t - F t)*T + conj (f t - F t)*S) := by
  simp only [mixedPart, densityOn, rotate, roll_sq _ _ _ _ _ hg, interaction, map_sub]
  ring

def Transient (α Λ M2 c l : ℝ) (g : Grad) (f : Wave) : Prop :=
  ∀ (X S T : ℂ) (r : Grad) (V : ℝ → ℂ → ℂ) (d e : ℝ → ℂ → Grad) (x : ℂ),
    Tendsto (fun t =>
      mixedPart (densityOn α Λ M2 c l t f X S T g r (V t) (d t) (e t)) x -
      mixedPart (density α l (mu M2 c l) t Λ c M2 X S T g r (V t) (d t) (e t)) x)
      atTop (𝓝 0)

theorem transient_of_euler (hg : g 0 = -1) (hΛ : 0 < Λ) (hm : 9/4 < M2+(1-c)*l^2)
    (h : Euler α Λ M2 c l g U f v) : Transient α Λ M2 c l g f := by
  intro X S T r V d e x
  let D := driven α l (mu M2 c l)
  let C := (1-c:ℂ)/(Λ:ℂ)^2 * (-2*l*Λ*x*r 0 + x^2*normSq g r) * x
  have lim := (settles hg hΛ hm h).2.1
  have b := ((lim.mul_const T).add (lim.star.mul_const S)).const_mul C
  simp only [star_zero,zero_mul,add_zero,mul_zero] at b
  exact b.congr' (Eventually.of_forall fun t =>
    (mixed_difference hg D t X S T r (V t) (d t) (e t) x).symm)

theorem same_initial {F V : Wave} (hg : g 0 = -1) (hΛ : 0 < Λ)
    (hm : 9/4 < M2+(1-c)*l^2) (h : Euler α Λ M2 c l g U f v)
    (H : Euler α Λ M2 c l g U F V) (hx : f 0 = F 0) (hy : v 0 = V 0) :
    f = F ∧ v = V := by
  let m := mu M2 c l
  obtain ⟨a,b⟩ := (euler_iff hg hΛ hm).mp h
  obtain ⟨A,B⟩ := (euler_iff hg hΛ hm).mp H
  have d (t : ℝ) : HasDerivAt (f-F) ((v-V) t) t := (a t).sub (A t)
  have j (t : ℝ) : HasDerivAt (v - V) (-3*(v-V) t - ((m:ℂ)^2+9/4)*(f-F) t) t := by
    apply ((b t).sub (B t)).congr_deriv
    simp only [Pi.sub_apply,m]
    ring
  have e (r s : ℂ) (u : r+s = 3) (w : r*s = (m:ℂ)^2+9/4) (t : ℝ) :
      (v-V) t + s*(f-F) t = 0 := by
    apply mul_left_cancel₀ (exp_ne_zero (r*t))
    rw [Background.conserved d j r s u w]
    simp [hx,hy]
  obtain ⟨u,w⟩ := Background.roots m
  have hf : f = F := by
    funext t
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (Background.gap (mu_pos hm))
    change (Δ (-m) - Δ m) * (f-F) t = _
    linear_combination e _ _ u w t - e _ _ ((add_comm _ _).trans u) ((mul_comm _ _).trans w) t
  rw [hf] at a
  exact ⟨hf,funext fun t => (a t).unique (A t)⟩

theorem velocity_settles (hg : g 0 = -1) (hΛ : 0 < Λ) (hm : 9/4 < M2+(1-c)*l^2)
    (h : Euler α Λ M2 c l g U f v) :
    Tendsto (fun t => v t - ix l * driven α l (mu M2 c l) t) atTop (𝓝 0) := by
  let m := mu M2 c l
  obtain ⟨A,B,r⟩ := (settles hg hΛ hm h).1
  have e : f - driven α l m = Background.mode A (Δ m) + Background.mode B (Δ (-m)) :=
    funext r
  have a := (euler_iff hg hΛ hm).mp h
  have j := ((Background.mode_decay A m).const_mul (-Δ m)).add
    ((Background.mode_decay B (-m)).const_mul (-Δ (-m)))
  simp only [mul_zero,add_zero] at j
  apply j.congr' (Eventually.of_forall _)
  intro t
  have q := (a.1 t).sub (Background.particular α l m t).1
  rw [e] at q
  exact ((Background.mode_deriv A (Δ m) t).add (Background.mode_deriv B (Δ (-m)) t)).unique q

/-- The mass and (2.8), well-posedness and late-time behavior of
the homogeneous variational problem, and the resulting interaction
density. The past condition is optional and selects the exact
stationary background in the original coordinates. -/
def BackgroundSolution (α Λ M2 c l : ℝ) : Prop :=
  let m := mu M2 c l
  0 < m ∧ m^2+9/4 = M2+(1-c)*l^2 ∧
  χ α l m = TeX.background α (Real.sqrt (M2+(1-c)*l^2)) l ∧
  ∀ (g : Grad) (U : Wave), g 0 = -1 →
    (∀ x y : ℂ, ∃! p : Wave × Wave, p.1 0 = x ∧ p.2 0 = y ∧
      Euler α Λ M2 c l g U p.1 p.2) ∧
    (∃ f v : Wave, Euler α Λ M2 c l g U f v ∧ PastBound f v) ∧
    ∀ f v : Wave, Euler α Λ M2 c l g U f v →
      (∃ A B : ℂ, ∀ t : ℝ, f t - driven α l m t =
        A*exp ((-Δ m)*t) + B*exp ((-Δ (-m))*t)) ∧
      Tendsto (fun t => f t - driven α l m t) atTop (𝓝 0) ∧
      Tendsto (fun t => v t - ix l * driven α l m t) atTop (𝓝 0) ∧
      Tendsto (fun t => z l t * f t) atTop (𝓝 (χ α l m)) ∧
      Transient α Λ M2 c l g f ∧
      (PastBound f v → f = driven α l m ∧ v = (fun t => ix l * driven α l m t) ∧
        (∀ t, z l t * f t = χ α l m) ∧ VertexExpansion α Λ M2 c l g f)

theorem background_solution (α Λ M2 c l : ℝ) (hΛ : 0 < Λ) (hm : 9/4 < M2+(1-c)*l^2) :
    BackgroundSolution α Λ M2 c l := by
  unfold BackgroundSolution
  intro m
  refine ⟨mu_pos hm,mu_sq hm,?_,fun g U hg => ⟨?_,bounded_solution α U hg hΛ hm,?_⟩⟩
  · rw [← mu_sq hm]
    exact (Paper.background_match α l m).symm
  · intro x y
    obtain ⟨f,v,a,b,h⟩ := initial α U hg hΛ hm x y
    refine ⟨(f,v),⟨a,b,h⟩,?_⟩
    rintro ⟨F,V⟩ ⟨A,B,H⟩
    have e := same_initial hg hΛ hm H h (A.trans a.symm) (B.trans b.symm)
    exact Prod.ext e.1 e.2
  · intro f v h
    obtain ⟨a,b,d,j⟩ := settles hg hΛ hm h
    refine ⟨a,b,velocity_settles hg hΛ hm h,d,transient_of_euler hg hΛ hm h,?_⟩
    intro hb
    exact ⟨(j hb).1,(j hb).2,by rw [(j hb).1]; exact z_driven α l m,
      vertices_of_euler hg hΛ hm h hb⟩

end MWZ.Action
