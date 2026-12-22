module
public import Clock.EnergyRead
public import Clock.HardStability
public import Clock.HardSmooth

/-! Energy equation at fixed positive regulators. The averaging measure
is common to the contact, the mixed line and its surface term. -/
open Complex Set Filter MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn Energy

lemma obs_combine {F G : Cutoffs → ℂ} {e a : ℝ} (he : 0 < e) (ha : 0 < a) (hs : a < 1)
    (hf : Regular F) (hg : Regular G) (b d : ℂ) :
    b*observation F e a + d*observation G e a =
      observation (fun c => b*F c+d*G c) e a := by
  have v (t : ℝ) : sampleAt (fun c => b*F c+d*G c) a t =
      b*sampleAt F a t + d*sampleAt G a t := by
    unfold sampleAt; split <;> simp
  simp only [observation,InIn.average,v,mul_add,mul_left_comm (weightAt e _) b,
    mul_left_comm (weightAt e _) d]
  rw [intervalIntegral.integral_add ((hf e a he ha hs).const_mul b)
    ((hg e a he ha hs).const_mul d),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

lemma uniform_combine {F G : ℝ → Wave} {f g : Wave} {s : Set ℝ} {b d : ℂ}
    (hb : ‖b‖ = 1) (hd : ‖d‖ = 1)
    (h : TendstoUniformlyOn F f (𝓝[>] 0) s) (k : TendstoUniformlyOn G g (𝓝[>] 0) s) :
    TendstoUniformlyOn (fun a x => b*F a x+d*G a x)
      (fun x => b*f x+d*g x) (𝓝[>] 0) s := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro ε he
  filter_upwards [h (ε/2) (half_pos he),k (ε/2) (half_pos he)] with a ha ka x hx
  apply lt_of_le_of_lt (dist_add_add_le _ _ _ _)
  rw [dist_eq_norm,dist_eq_norm,← mul_sub,← mul_sub,norm_mul,norm_mul,hb,hd,one_mul,one_mul,
    ← dist_eq_norm,← dist_eq_norm]
  exact (add_lt_add (ha x hx) (ka x hx)).trans_eq (add_halves _)

variable {l m n p q r : ℝ}

def energyContact (l p q : ℝ) {m : ℝ} (K : Kernel r (Δ m)) (x : ℝ) (c : Cutoffs) :=
  extract l p q K c (fun A => (A.atSum x).Q + (↑(x-q:ℝ):ℂ)*q*(A.atSum x).forcing 2)

def field (l p q : ℝ) {m : ℝ} (K : Kernel r (Δ m)) (j : ℕ) (e a : ℝ) : Wave :=
  fun x => observation (energy l p q K j x) e a

def sourceAt (w p q r : ℝ) : Wave := fun x =>
  pref w p q r*((x:ℂ)+r)^(-s w)*(1/s w+Energy.A r x)

variable (K : Kernel r (Δ (-(n*m)))) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)

include hp hq hr in
theorem measured_ode {e a x : ℝ} (he : 0 < e) (ha : 0 < a) (hs : a < 1) (hx : r ≤ x) :
    operator m r n (field (n*l) p q K 2 e a) x =
      -I*observation (energyContact (n*l) p q K x) e a +
        1*observation (surface (n*l) p q K x) e a := by
  have u : Regular (energyContact (n*l) p q K x) :=
    (read_energy_source (n*l) p q K x hp hq hr hx).1
  unfold operator field
  rw [(observation_deriv (n*l) p q K 2 e a x ha hs).deriv,← mul_assoc]
  change _ * observation (measured (n*l) p q K 3 x) e a + _ * observation (measured (n*l) p q K 2 x) e a = _
  rw [
    obs_combine he ha hs (regular_measured (n*l) p q K 3 x)
      (regular_measured (n*l) p q K 2 x),
    obs_combine he ha hs u (regular_surface (n*l) p q K x)]
  refine congrArg (fun F => observation F e a) ?_
  ext c : 1
  simp only [measured,energyContact,surface,extract,LinearMap.coe_mk,AddHom.coe_mk]
  linear_combination 8*((p:ℂ)*q*r)^2*(sample_energy_ode (n*l) p q x (minus (n*l) p q K c)) -
    8*((p:ℂ)*q*r)^2*(sample_energy_ode (n*l) p q x (plus (n*l) p q K c))

def Boundary (l p q : ℝ) {m : ℝ} (L : Kernel r (Δ m)) :=
  Stable r (p+q) (fun e a x => observation (surface l p q L x) e a) (fun _ => 0)

include hp hq hr in
theorem stable_ode
    (contact : Stable r (p+q) (fun e a x => observation (energyContact (n*l) p q K x) e a)
      (sourceAt (n*(l-m)) p q r))
    (boundary : Boundary (n*l) p q K) :
    Stable r (p+q) (fun e a => operator m r n (field (n*l) p q K 2 e a))
      (Energy.source (l-m) r n (pref (n*(l-m)) p q r)) := by
  obtain ⟨C,hC,kC⟩ := contact
  obtain ⟨D,hD,kD⟩ := boundary
  have i : ‖-I‖ = 1 := by simp
  refine ⟨fun e x => -I*C e x + 1*D e x,?_,?_⟩
  · intro e he
    apply (uniform_combine i (norm_one (α := ℂ)) (hC e he) (hD e he)).congr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with a ha hs x hx
    exact (measured_ode K hp hq hr he ha hs hx.1).symm
  · apply (uniform_combine i (norm_one (α := ℂ)) kC kD).congr_right
    intro x _
    simp only [Energy.source,sourceAt,mul_zero,add_zero,mul_assoc]

end Clock.Bulk.SK
