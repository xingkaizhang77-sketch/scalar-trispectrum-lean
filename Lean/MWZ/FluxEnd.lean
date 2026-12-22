module
public import MWZ.FluxValue
/-! The two mixing vertices at the actual closing point. The leading
cutoff power and the finite, homogeneous part are tracked separately. -/
open Complex Filter Set Asymptotics MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Flux
open MWZ.Window MWZ.Window.Split MWZ.Moving
variable (p : Model) {j : Vec} (hj : 0 < mag j) (q y : Bool) {a v : ℝ}
def base := if y then (0:ℂ) else srcCoef p q y
def field (k : ℝ) := SoftRetarded.particular k (Split.freq p q) p.m (base p q y) (extNorm k)

lemma quad_source (k : ℝ) (b : Bool) :
    quad (Split.source p k q y b -
      SoftRetarded.forcing k (Split.freq p q) p.m (base p q y) (extNorm k)) := by
  have jet : Jet (Dyson.leg k b).f (Dyson.leg k b).v (extNorm k) :=
    light_jet k (Dyson.branchSign b) (extNorm k) (Dyson.branch_sq b)
  have e : Split.source p k q y b =
      SoftRetarded.source (Split.freq p q) (base p q y)
        (if y then srcCoef p q y else 0) (Dyson.leg k b) := by
    ext t : 1
    cases y <;> simp [Split.source,SoftRetarded.source,base] <;> ring
  rw [e]
  apply SoftRetarded.residual_quad jet

def amount (k : ℝ) (q y : Bool) (v : ℝ) :=
  -(Δ v-ix (Split.freq p q)) * extNorm k *
      SoftRetarded.weight (Split.freq p q) p.m (base p q y) (extNorm k) +
    if y then srcCoef p q y / 2 * extNorm k ^ 2 else 0

def oscill (l v : ℝ) (t : ℝ) := (↑(-t:ℝ):ℂ)^Clock.s (l+v)
lemma osc_eq (l v : ℝ) {t : ℝ} (h : t < 0) :
    oscill l v t = -(Bulk.power (Δ v) t / (t:ℂ)^3 * Bulk.power (ix l) t) := by
  have u := ofReal_ne_zero.mpr (neg_pos.mpr h).ne'
  unfold oscill
  unfold Bulk.power
  rw [div_mul_eq_mul_div,← cpow_add _ _ u,show Δ v+ix l = Clock.s (l+v) + ((3:ℕ):ℂ) by
    unfold Δ Clock.s ix;push_cast;ring,cpow_add _ _ u,cpow_natCast]
  have n := ofReal_ne_zero.mpr h.ne
  rw [ofReal_neg]
  field_simp

lemma decay {f : Wave} (h : quad f) (l v : ℝ) :
    Tendsto (fun t => oscill l v t * f t) future (𝓝 0) := by
  have b : bounded (Bulk.power (ix l)) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Bulk.power,norm_cpow_eq_rpow_re_of_pos (neg_pos.mpr (mem_Iio.mp hx))]
    simp [ix]
  have z := ((b.times h).decay v).neg
  rw [neg_zero] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [osc_eq _ _ hx]
  ring

def sub (k : ℝ) (q y b : Bool) (v t : ℝ) : ℂ :=
  let U := Dyson.leg k b
  let P := field p q y k
  flux (Δ v) (Bulk.power (Δ v)) U.f U.v P.f P.v t +
   if y then srcCoef p q y / 2 * ((-1/(t:ℂ))^3 * Bulk.power (Δ v) t *
     Bulk.power (ix (Split.freq p q)) t * (U.f*U.f) t) else 0

lemma sub_limit (k : ℝ) (b : Bool) (v : ℝ) :
    Tendsto (fun t => sub p k q y b v t - amount p k q y v * oscill (Split.freq p q) v t)
      future (𝓝 0) := by
  let U := Dyson.leg k b
  let l := Split.freq p q
  let A := SoftRetarded.weight l p.m (base p q y) (extNorm k)
  have r : Jet U.f U.v (extNorm k) := light_jet _ _ _ (Dyson.branch_sq b)
  have z := ((decay ((r.value.const_mul_left (Δ v - ix l)).add r.slope) l v).const_mul (-A)).add
    ((decay (r.prod r).value l v).const_mul (if y then srcCoef p q y / 2 else 0))
  simp only [mul_zero,zero_add] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have n := ofReal_ne_zero.mpr (mem_Iio.mp ht).ne
  cases y <;> simp only [A,l,sub,amount,field,flux,SoftRetarded.particular,SoftRetarded.localTerm,
    Pi.mul_apply,Bulk.logDeriv,U,osc_eq _ _ (mem_Iio.mp ht),Bool.false_eq_true,ite_true,ite_false] <;>
    field_simp <;> ring

def value (a v : ℝ) :=
  let H := vacuumAt p hj
  let F := Split.source p (mag j) q y
  extNorm (mag j) * finite (field p q y (mag j)) H a (F true) (F false) v

def movingEnd (a : ℝ) (ha : a < 0) (b : Bool) (v t : ℝ) :=
  if h : t < 0 then localEdge (restrictTo a t ha h) p hj q y b v t else 0

theorem last_value (ha : a < 0) (hv : v^2=p.m^2) (b : Bool) :
    Tendsto (fun t => movingEnd p hj q y a ha b v t -
      amount p (mag j) q y v * oscill (Split.freq p q) v t) future
      (𝓝 (value p hj q y a v)) := by
  let H := vacuumAt p hj
  let F := Split.source p (mag j) q y
  let U := Dyson.leg (mag j) b
  have r : Jet U.f U.v (extNorm (mag j)) := light_jet _ _ _ (Dyson.branch_sq b)
  have z := (finite_value (field p q y (mag j)) hj (Action.mu_pos p.principal).ne' ha hv
    (regular p _ q y true) (regular p _ q y false)
    (quad_source p q y _ true) (quad_source p q y _ false) r).add (sub_limit p q y (mag j) b v)
  rw [add_zero] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  let w := restrictTo a t ha ht
  have u := glue (w.window 0 p.m) H.kernel _ _
    (regular p (mag j) q y true) (regular p (mag j) q y false)
  have E : (hard w p hj q y b).f t =
      junction H.kernel (F true) (F false) a H.kernel.u H.kernel.v t := by
    cases b
    · exact u.2.1.trans u.1
    · exact u.1
  have D : (hard w p hj q y b).v t =
      junction H.kernel (F true) (F false) a H.kernel.du H.kernel.dv t := by
    cases b
    · exact u.2.2.2.trans u.2.2.1
    · exact u.2.2.1
  rw [movingEnd,dite_eq_left (mem_Iio.mp ht)]
  simp only [localEdge,boundary,sub,observed,flux,U,← show w = restrictTo a t ha ht from rfl,E,D]
  dsimp only [H,F,vacuumAt]
  ring
end MWZ.Flux
