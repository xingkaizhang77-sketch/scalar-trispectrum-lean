module
public import MWZ.BoundaryFlatPast
public import MWZ.BDOrderATurnDefs
/-! At any fixed real observation time the change in terminal data is a cap integral for each allowed charge. The cap estimate precedes all late subtraction. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BoundaryFlat
open MWZ.LogPlane MWZ.Window MWZ.BDOrderA
open MWZ.Switching (trace)
set_option maxHeartbeats 900000
open MWZ.BDOrderBC MWZ.Spectrum
variable {w : Cutoffs} {p : Model} {j : Vec} {k m v θ : ℝ}

namespace Cap
open MWZ.Switching (endIntegral good_diff)
open MWZ.Return (eta_norm gain light_bound)
variable {x y : ℝ}
lemma phasor (q : Bool) (p : Model) (b : Bool) (A : ℂ) (hy : y ∈ Icc (0:ℝ) 1) :
    ‖phaseAt p q A (Ray.onRay b x y)‖ ≤
      ‖Window.charge q A‖ * Real.exp |p.l| := by
  rw [phaseAt,norm_mul,norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have t : |p.l*y| ≤ |p.l| := by
    rw [abs_mul,abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hy.2
  cases q <;> cases b <;> simp [Ray.onRay,Ray.point,mul_re,mul_im] <;> linarith [abs_le.mp t]

lemma coupling_bound (q : Bool) (p : Model) (b u : Bool) :
    ∃ C : ℝ, 0≤C ∧ ∀ x y : ℝ, 0 ≤ x → y∈Icc (0:ℝ) 1 →
      ‖interaction p (Ray.onRay b x y) (.mixing q u)‖ ≤ C * Real.exp x := by
  cases u
  · refine ⟨‖Window.charge q (-I*p.α/(p.Λ:ℂ))‖ * Real.exp |p.l|,by positivity,?_⟩
    intro x y hx hy
    exact (phasor q p b _ hy).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hx))
  · refine ⟨‖Window.charge q (-2*(1-(p.c:ℂ))*p.l*conj p.BG/(p.Λ:ℂ))‖ * Real.exp |p.l|,
      by positivity,?_⟩
    intro x y _ hy
    rw [interaction,norm_mul,norm_neg,eta_norm]
    exact mul_le_mul_of_nonneg_right (phasor q p b _ hy) (Real.exp_pos _).le

def kernel (q : Bool) (p : Model) (j : Vec) (b u : Bool) (z : ℂ) :=
  (LogPlane.mix p b 0 q j u).f z * Ray.good b (mag j) p.m z

lemma smooth (q : Bool) (p : Model) (j : Vec) (b u : Bool) : Differentiable ℂ (kernel q p j b u) :=
  (LogPlane.mix p b 0 q j u).diff.mul (good_diff _ _ _)

lemma eval_end (q : Bool) (p : Model) (j : Vec) (b u : Bool) (g : Path w) (h : w.a≤w.b) :
    endIntegral g b (mag j) p.m (LogPlane.mix p b 0 q j u) =
    prim (kernel q p j b u) (g.z b w.b) - prim (kernel q p j b u) (g.z b w.a) := by
  rw [←g.eval b h (smooth q p j b u)]
  simp only [endIntegral,node,kernel,mul_assoc]

lemma bound (q : Bool) (p : Model) (b u : Bool) (hj : 0<mag j) :
    ∃ M : ℝ, 0≤M ∧ ∀ x y : ℝ, 0≤x → y ∈ Icc (0:ℝ) 1 →
     ‖kernel q p j b u (Ray.onRay b x y)‖ ≤
       M * Real.exp (x/2) * Real.exp (-(mag j/2*Real.exp x)*y) := by
  have hm := (Action.mu_pos p.principal).ne'
  obtain ⟨A,ha,z⟩ := Ray.uniform hm
  obtain ⟨C,hc,c⟩ := coupling_bound q p b u
  refine ⟨C * gain (mag j) * ‖extNorm (mag j)‖ * A, by unfold gain; positivity, ?_⟩
  intro x y hx hy
  have m := (Ray.modes hj hm (z hj) b x hy.1 hy.2 (hy.2.trans_lt (by linarith [Real.two_le_pi]))).1
  have H : ‖MWZ.sign b‖ = 1 := by cases b <;> simp [MWZ.sign]
  have n : ‖(LogPlane.mix p b 0 q j u).f (Ray.onRay b x y)‖ =
      ((Real.exp x)^3)⁻¹ * ‖interaction p (Ray.onRay b x y) (.mixing q u)‖ *
      ‖LogPlane.lamp b j u (Ray.onRay b x y)‖ := by
    simp only [LogPlane.mix,volumeTerm,ofReal_zero,zero_mul,exp_zero,mul_one,norm_mul,
      norm_inv,norm_pow,eta_norm,norm_I,H,one_mul]
  rw [kernel,norm_mul,n]
  apply (mul_le_mul (mul_le_mul
     (mul_le_mul_of_nonneg_left (c x y hx hy) (by positivity))
     (light_bound b u hj hx hy) (norm_nonneg _) (by positivity)) m (norm_nonneg _)
     (by unfold gain; positivity)).trans
  have r : Ray.radiusPower x = Real.exp x * Real.exp (x/2) := by
    rw [Ray.radiusPower,←Real.exp_add]; congr 1;ring
  rw [r]
  apply le_of_eq
  field_simp

def arc (p : Model) (j : Vec) (q y b : Bool) (θ T : ℝ) :=
  prim (kernel q p j b y) (LogPlane.edge T) -
    prim (kernel q p j b y) (pt b (Real.log (-T)) θ)

lemma vanish (p : Model) (q y b : Bool) (hj : 0<mag j) (hθ : θ∈Ioc (0:ℝ) 1) :
    Tendsto (arc p j q y b θ) atBot (𝓝 0) := by
  obtain ⟨M,u,r⟩ := bound q p b y hj
  have z := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (early_log.atTop_div_const (by norm_num : (0:ℝ)<2)))).const_mul
    (M/(mag j/2))
  rw [mul_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [early_log.eventually (eventually_ge_atTop 0)] with T ht
  rw [arc,norm_sub_rev]
  apply arcNorm (smooth q p j b y) u (half_pos hj) hθ.1
  intro z hz
  rw [sub_eq_add_neg,Real.exp_add,←mul_assoc,←neg_mul]
  exact r _ z ht ⟨hz.1,hz.2.trans hθ.2⟩

lemma delta (hw : w.a<w.b) (p : Model) (j : Vec) (q y b : Bool) (θ : ℝ) :
    let E := fun g => endIntegral (w:=w) g b (mag j) p.m (LogPlane.mix p b 0 q j y)
    E (sloped w θ) - E (straight w) = arc p j q y b θ w.a := by
  dsimp only
  rw [eval_end q p j b y _ hw.le,eval_end q p j b y _ hw.le,endPoint,startPoint hw,arc]
  simp only [straight]
  ring
end Cap

lemma realFace (p : Model) (hj : 0<mag j) (q y a : Bool) (v : ℝ) (hw : w.a<w.b)
    (t : ℝ) (ht : t ∈ Icc w.a w.b) :
    surface (straight w) p j q y a v (LogPlane.edge t) =
    Split.localEdge w p hj q y a v t := by
  have n := ht.2.trans_lt w.hb
  rw [←BDOrderA.edge_eq hj q y (straight w) (fun _ => rfl) a v t hw ht]
  simp only [surface,rotatedEdge,polynomial,volumeZ,edge_eta n,S,Switching.power_real _ n,
    (Switching.K_real a hj n).1,Pi.mul_apply]
  unfold S
  cases y <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> ring

end MWZ.BoundaryFlat
