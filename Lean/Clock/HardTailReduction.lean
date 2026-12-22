module
public import Clock.HardTailLimit
/-! Use the independent quadratic adjoint test to eliminate the lower-moment
estimate. The second and third mixed moments solve a nonsingular 2 × 2 system. -/
open Complex Filter
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

def Sample.edge₂ {z t : ℂ} {p q r : ℝ} (A : Sample z t p q r) :=
  A.w.edge (A.concomitant 2)

theorem second_test {z t : ℂ} {p q r : ℝ} (L : Extract z t p q r) :
    (4*z-2)*L (fun A => A.moment 2) - 2*I*((p:ℂ)+q)*(z+1)*L (fun A => A.moment 3)
      - (((p:ℂ)+q)^2-r^2)*L (fun A => A.moment 4) =
    -I * L (fun A => A.forcing 2) + L Sample.edge₂ := by
  have e := congrArg L (show Sample.C₀ 2 z • (fun A : Sample z t p q r => A.moment 2) +
      Sample.C₁ 2 z (p+q) • (fun A => A.moment 3) + Sample.C₂ (p+q) r •
      (fun A => A.moment 4) = (-I) • (fun A => A.forcing 2) + Sample.edge₂ from
    funext fun A => A.adjoint 1)
  simp only [map_add,map_smul,smul_eq_mul,Sample.C₀,Sample.C₁,Sample.C₂,Nat.cast_ofNat] at e
  linear_combination e

private def a₀ (a b m x : ℂ) := 2*a^2*(3/2*x-I*m)-b*x
private def b₀ (a b x : ℂ) := -I*a*b*x
private def c₀ (m x : ℂ) := 4*(3/2*x-I*m)-2*x
private def d₀ (a b m w x : ℂ) := -2*I*a*(3/2*x-I*m+x)-b*w

private lemma eliminate {z t : ℂ} {p q r : ℝ} (L : Extract z t p q r)
    (e : L Sample.edge = 0) (f : L Sample.edge₂ = 0) :
    let a := (p:ℂ)+q
    let b := a^2-r^2
    (2*a^2*z-b)*L (fun A => A.moment 2)-I*a*b*L (fun A => A.moment 3) =
      -I*(L Sample.Q+p*q*L (fun A => A.forcing 2)) := by
  intro a b
  obtain ⟨g,y,j⟩ := projected_test L e
  rw [j,y] at g
  have h := second_test L
  rw [f] at h
  unfold b a dot at *
  linear_combination -2*g + (p:ℂ)*q*h

private lemma norm_system (a b n m w Q J T X Y U : ℂ) (hn : n ≠ 0) (hQ : Q ≠ 0)
    (h : (2*a^2*(3/2-n*m*I)-b)*X-I*a*b*Y = -I*(Q+J*T))
    (g : (4*(3/2-n*m*I)-2)*X - 2*I*a*(3/2-n*m*I+1)*Y - b*U = -I*T) :
    a₀ a b m n⁻¹ * (n*(X/Q))+b₀ a b n⁻¹ * (n*(Y/Q)) = -I*(1+J*(T/Q)) ∧
    c₀ m n⁻¹ * (n*(X/Q))+d₀ a b m w n⁻¹ * (n*(Y/Q)) =
      -I*(T/Q)+b*((U-w*n*Y)/Q) := by
  unfold a₀ b₀ c₀ d₀
  constructor
  · field_simp; linear_combination h
  · field_simp; linear_combination 2*g

private lemma system {z t : ℂ} {p q r : ℝ} (L : Extract z t p q r)
    (e : L Sample.edge = 0) (f : L Sample.edge₂ = 0) (n m w : ℝ)
    (hn : n ≠ 0) (hz : z = Δ (-(n*m))) :
    let a := (p:ℂ)+q
    let b := a^2-r^2
    let x := (n:ℂ)⁻¹
    let W := L Sample.Q
    let R := L (fun A => A.forcing 2)/W
    let X := n*(L (fun A => A.moment 2)/W)
    let Y := n*(L (fun A => A.moment 3)/W)
    let U := (L (fun A => A.moment 4) - w*n*L (fun A => A.moment 3))/W
    W ≠ 0 →
      a₀ a b m x * X+b₀ a b x * Y = -I*(1+p*q*R) ∧
      c₀ m x * X+d₀ a b m w x * Y = -I*R+b*U := by
  intro a b x W R X Y U hW
  apply norm_system _ _ _ _ _ _ _ _ _ _ _ (ofReal_ne_zero.mpr hn) hW
  · have h := eliminate L e f
    rw [show (3/2:ℂ)-n*m*I=z by rw [hz]; unfold Δ ix; push_cast; ring]
    exact h
  · rw [show (3/2:ℂ)-n*m*I=z by rw [hz]; unfold Δ ix; push_cast; ring]
    simpa only [f,add_zero] using second_test L

private lemma invert {A B C D X Y U V : ℂ} (a : A*X+B*Y=U) (c : C*X+D*Y=V)
    (h : A*D-B*C ≠ 0) :
    (U*D-B*V)/(A*D-B*C) = X ∧ (A*V-C*U)/(A*D-B*C) = Y := by
  constructor
  · apply (div_eq_iff h).mpr
    linear_combination -D*a+B*c
  · apply (div_eq_iff h).mpr
    linear_combination C*a-A*c

/-- A second boundary-free test plus contact normalization. The two
right-hand sides are the Abel integrals evaluated separately. -/
def Matched {l m p q r : ℝ} (L : Family l m p q r) : Prop :=
  ∀ n : ℝ, 0 < n →
    L n Sample.edge = 0 ∧ L n Sample.Q = Q (n*l-n*m) r p q ∧
    L n Sample.edge₂ = 0 ∧ L n (fun A => A.forcing 2) = SK.sourceValue (n*l-n*m) p q r 2

def Centered {l m p q r : ℝ} (L : Family l m p q r) : Prop :=
  Tendsto (fun n : ℝ => (((p:ℂ)+q)^2-r^2)*
    ((moment L 4 n - (l-m:ℝ)*n*moment L 3 n)/Q (n*l-n*m) r p q)) atTop (𝓝 0)

variable {l m p q r : ℝ} (L : Family l m p q r)
variable (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : p+q+r=1)
  (ht : 2*r ≤ 1) (hm : 0 < m) (hl : m < l)

private lemma denominator (hp : 0 < p) (hq : 0 < q) (hs : p+q+r=1)
    (ht : 2*r ≤ 1) (hm : 0 < m) (hl : m < l) :
    let a := (p:ℂ)+q
    let b := a^2-r^2
    d₀ a b m (l-m:ℝ) 0 = -(den l m r:ℂ) ∧
    a₀ a b m 0*d₀ a b m (l-m:ℝ) 0 - b₀ a b 0*c₀ m 0 ≠ 0 := by
  intro a b
  have ha : a = 1-r := by unfold a; exact_mod_cast (show p+q=1-r by linarith)
  have hb : b = 1-2*r := by unfold b; rw [ha];ring
  have e : d₀ a b m (l-m:ℝ) 0 = -(den l m r:ℂ) := by
    rw [d₀,hb,ha,den]
    push_cast
    linear_combination 2*(1-(r:ℂ))*m*I_sq
  have hdn : (den l m r:ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by unfold den; nlinarith)
  have hn : a ≠ 0 := by unfold a; exact_mod_cast (add_pos hp hq).ne'
  exact ⟨e, by rw [e]; simp only [b₀,mul_zero,zero_mul,sub_zero]; exact mul_ne_zero (by simp [a₀,hn,hm.ne']) (neg_ne_zero.mpr hdn)⟩

include hp hq hr hs ht hm hl in
/-- No lower-moment bound is assumed. For a folded routing even the
centered term has zero coefficient. -/
theorem adjoint_limits (h : Matched L) (hu : Centered L) :
    Tendsto (fun n : ℝ => n*(moment L 2 n/Q (n*l-n*m) r p q)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℝ => n*(moment L 3 n/Q (n*l-n*m) r p q)) atTop
      (𝓝 (-I/((p:ℂ)*q*den l m r))) := by
  let a := (p:ℂ)+q
  let b := a^2-r^2
  let w : ℝ := l-m
  let X := fun n : ℝ => (n:ℂ)⁻¹
  have hx : Tendsto X atTop (𝓝 0) := by
    simpa [X] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have hp' := ofReal_ne_zero.mpr hp.ne'
  have hq' := ofReal_ne_zero.mpr hq.ne'
  have hr' := ofReal_ne_zero.mpr hr.ne'
  have R := SK.forcing_limit w (sub_pos.mpr hl) p q r hp' hq' hr' 0
  simp only [Nat.zero_add,pow_zero,one_mul,w,mul_sub] at R
  have U := ((R.const_mul ((p:ℂ)*q)).const_add 1).const_mul (-I)
  have V := (R.const_mul (-I)).add hu
  rw [show -I*(1+(p:ℂ)*q*(-1/(p*q))) = 0 by field_simp;ring] at U
  rw [add_zero,show -I*(-1/((p:ℂ)*q)) = I/(p*q) by ring] at V
  have A := (show Continuous (a₀ a b m) by unfold a₀;fun_prop).continuousAt.tendsto.comp hx
  have B := (show Continuous (b₀ a b) by unfold b₀;fun_prop).continuousAt.tendsto.comp hx
  have C := (show Continuous (c₀ m) by unfold c₀;fun_prop).continuousAt.tendsto.comp hx
  have D := (show Continuous (d₀ a b m w) by unfold d₀;fun_prop).continuousAt.tendsto.comp hx
  obtain ⟨de,dn⟩ := denominator hp hq hs ht hm hl
  have det := (A.mul D).sub (B.mul C)
  have g := ((U.mul D).sub (B.mul V)).div det dn
  have j := ((A.mul V).sub (C.mul U)).div det dn
  have aN : a₀ a b m 0 ≠ 0 := by
    intro e
    change a₀ a b m 0*d₀ a b m w 0 - b₀ a b 0*c₀ m 0 ≠ 0 at dn
    simp [e,b₀] at dn
  have bZ : b₀ a b 0 = 0 := by simp [b₀]
  have dE : d₀ a b m w 0 = -(den l m r:ℂ) := de
  simp only [bZ,zero_mul,mul_zero,sub_zero,zero_div,dE] at g j
  rw [show a₀ a b m 0*(I/((p:ℂ)*q))/(a₀ a b m 0 * -(den l m r:ℂ)) =
    -I/((p:ℂ)*q*den l m r) by rw [mul_div_mul_left _ _ aN];ring] at j
  have hw : ∀ᶠ n : ℝ in atTop, Q (n*l-n*m) r p q ≠ 0 := by
    filter_upwards [(BD.q_limit _ (sub_pos.mpr hl) r p q).eventually
      (lt_mem_nhds (by positivity : 0 < 2*Real.pi*(l-m)^2))] with n hn
    intro e
    simp [mul_sub,e] at hn
  apply And.intro
  · apply g.congr'
    filter_upwards [eventually_gt_atTop 0,det.eventually_ne dn,hw] with n hn hd hW
    obtain ⟨e,f,t,v⟩ := h n hn
    have s := system (L n) e t n m w hn.ne' rfl (f ▸ hW)
    have z := (invert s.1 s.2 hd).1
    rw [f,v] at z
    exact z
  · apply j.congr'
    filter_upwards [eventually_gt_atTop 0,det.eventually_ne dn,hw] with n hn hd hW
    obtain ⟨e,f,t,v⟩ := h n hn
    have s := system (L n) e t n m w hn.ne' rfl (f ▸ hW)
    have z := (invert s.1 s.2 hd).2
    rw [f,v] at z
    exact z

include hp hq hr hs ht hm hl in
theorem adjoint_response (h : Matched L) (hu : Centered L) :
    Tendsto (fun n : ℝ => n*(slopeValue L n/Q (n*l-n*m) r p q)) atTop
      (𝓝 (-↑((1-r)/den l m r))) := by
  obtain ⟨x,y⟩ := adjoint_limits L hp hq hr hs ht hm hl h hu
  have z := (x.const_mul (-((p:ℂ)^2+q^2))).add (y.const_mul (-I*p*q*(p+q)))
  have a : (p:ℂ)+q = 1-r := by exact_mod_cast (show p+q=1-r by linarith)
  have hdn : (den l m r:ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by unfold den; nlinarith)
  have h₁ := ofReal_ne_zero.mpr hp.ne'
  have h₂ := ofReal_ne_zero.mpr hq.ne'
  rw [mul_zero,zero_add,show -I*p*q*((p:ℂ)+q)*(-I/(p*q*den l m r)) =
    -↑((1-r)/den l m r) by
      rw [a,ofReal_div,ofReal_sub,ofReal_one]
      field_simp
      linear_combination (1-(r:ℂ))*I_sq] at z
  apply z.congr'
  filter_upwards with n
  unfold slopeValue moment
  rw [(finite_test (L n)).2.1]
  ring

include hp hq hr hs hm hl in
/-- In the folded channel the highest adjoint coefficient is identically
zero. No asymptotic mixed-line estimate enters this statement. -/
theorem folded_response (hf : 2*r=1) (h : Matched L) :
    Tendsto (fun n : ℝ => n*(slopeValue L n/Q (n*l-n*m) r p q)) atTop
      (𝓝 (-↑((1-r)/den l m r))) := by
  have e : (p:ℂ)+q=r := by exact_mod_cast (show p+q=r by linarith)
  apply adjoint_response L hp hq hr hs hf.le hm hl h
  simp [Centered,e]

include hp hq hr hs ht hm hl in
theorem matched_two (h : Matched L)
    (hu : Tendsto (fun n : ℝ => (moment L 4 n - (l-m:ℝ)*n*moment L 3 n)/
      Q (n*l-n*m) r p q) atTop (𝓝 0)) :
    TwoMoments L (fun n => Q (n*l-n*m) r p q) := by
  have u : Centered L := by
    simpa only [Centered,mul_zero] using hu.const_mul (((p:ℂ)+q)^2-r^2)
  exact ⟨fun n hn => ⟨(h n hn).1,(h n hn).2.1⟩,
    (adjoint_limits L hp hq hr hs ht hm hl h u).1,hu⟩
end Clock.Bulk
