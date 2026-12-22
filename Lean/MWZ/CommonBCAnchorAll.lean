module
public import MWZ.CommonBCAnchorUnique
/-! The angle can be chosen before b.  The only b-dependent factor
in a charged source is a scalar coefficient of a second fixed wave. -/
open Complex hiding eta
open Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonRay
open MWZ.Window MWZ.Spectrum MWZ.External Clock.Bulk.SoftRetarded
open MWZ.ExchangeCharged
variable {p : Model} {P : Bool → Wave} {a : Bool} {k b t x : ℝ} {i : Vec}

open MWZ.BDOrderBC MWZ.LogPlane
open MWZ.CommonTransport (Kernel)
variable {U V : Kernel} {F G : Hol} {W : Wave} {r : ℝ}
open MWZ.CommonBC
variable {m : ℝ} {j : Vec} {K : Mom} {q : ℝ}

variable {Y M : Bool → Wave} {S : Bool → Hol}
set_option maxHeartbeats 700000

open MWZ.CommonA (corner common_line defect)
open MWZ.BDOrderA.Native (lifting lineFn line_grade)
variable {θ : ℝ}

def Settled (a : Bool) (F : Hol) (θ : ℝ) :=
  Tendsto (fun T : ℝ => prim F (pt a (Real.log (-T)) θ)) atBot (𝓝 (bd a F))

lemma settled (h : Grade a F r) (n : r<0) : ∀ᶠ θ in pos0, Settled a F θ := by
  obtain ⟨tau,C,N,ρ,p,j,b,d⟩ := h.decay n
  filter_upwards [Ioo_mem_nhdsGT p] with y hy
  obtain ⟨_,u⟩ := d.bound b hy.1 hy.2.le
  rw [Settled,d.endpoint h.diff b j p,←d.same h.diff b j hy.1 hy.2.le]
  exact (flight h.diff u).2.1.comp early_log

lemma prim_sub_scale (df : Differentiable ℂ F) (dg : Differentiable ℂ G) (c : ℂ) :
    prim (fun z => F z - c * G z) = fun z => prim F z - c * prim G z := by
  have b : Differentiable ℂ (fun z => prim F z - c * prim G z) :=
    fun z => ((primitive df z).sub ((primitive dg z).const_mul c)).differentiableAt
  have u : deriv (fun z => prim F z - c * prim G z) = fun z => F z - c * G z :=
    funext fun z => ((primitive df z).sub ((primitive dg z).const_mul c)).deriv
  funext z
  have h := primitive_affine b z
  rw [u,LogPlane.zero df,LogPlane.zero dg,mul_zero,sub_zero,add_zero] at h
  exact h.symm

lemma settled_sub (f : Grade a F r) (g : Grade a G r) (n : r<0)
    (hf : Settled a F θ) (hg : Settled a G θ) (c : ℂ) :
    Settled a (fun z => F z - c * G z) θ := by
  obtain ⟨u,v,w,z⟩ := ((settled (f.sub (g.scale c)) n).and
    ((settled f n).and (settled g n))).exists
  unfold Settled at *
  rw [prim_sub_scale f.diff g.diff c] at v ⊢
  rw [tendsto_nhds_unique v (w.sub (z.const_mul c))]
  exact hf.sub (hg.const_mul c)

lemma uniform_line (hp : Physical p P) (ha : p.α≠0) (k : ℝ) (ht : 0<t)
    (hi : 0<mag i) (c d : Bool) (l : Grade d F 0) :
    ∀ᶠ θ in pos0, ∀ b<0, Settled d
      (vol (BDOrderBC.weight F (force p c k t i b d))) θ := by
  have j {G : Hol} (hg : Grade d G (-t)) :
      Grade d (vol (BDOrderBC.weight F G)) (-t) := by
    simpa only [zero_add] using! ((l.mul hg).div_time 4).time
  cases c
  · have g := j (forces hp ha false ht hi k d).lift.grade
    filter_upwards [settled g (neg_lt_zero.mpr ht)] with θ hz
    exact fun _ _ => hz
  let Y := extend (vel (Dyson.leg t d).v)
  have y := (light_v d ht).tneg.lift.grade
  let V := BDOrderA.Native.extend (lineFn p i true d)
  have v := (lifting (line_grade hi true d hp ha)).grade
  have U := (small_mode p d hi).grade
  have t₁ := y.mul v
  have t₂ := y.mul U
  rw [add_zero] at t₁ t₂
  have h := j t₁
  have z := j t₂
  filter_upwards [settled h (neg_lt_zero.mpr ht), settled z (neg_lt_zero.mpr ht)] with θ hx hy
  intro b hb
  have e : vol (BDOrderBC.weight F (force p true k t i b d)) =
      fun u => vol (BDOrderBC.weight F (fun z => Y z * V z)) u -
        defect p (mag i) true d b *
        vol (BDOrderBC.weight F (fun z => Y z * BDOrderBC.small p d (mag i) z)) u := by
    funext u
    simp only [force,↓reduceIte,CommonA.corner_identity hp ha hi true d hb,Y,V,vol,BDOrderBC.weight]
    ring
  rw [e]
  exact settled_sub h z (neg_lt_zero.mpr ht) hx hy _

lemma uniform_charge (hp : Physical p P) (ha : p.α≠0) (hk : 0<k) (ht : 0<t)
    (hi : 0<mag i) (c a : Bool) :
    ∀ᶠ θ in pos0, ∀ b<0, ∀ z, Tendsto
      (fun T => ordered p k a (force p c k t i b) θ T b z) atBot
      (𝓝 (charged p c k t i a b z)) := by
  filter_upwards [uniform_line hp ha k ht hi c a (small_mode p a hk).grade,
    uniform_line hp ha k ht hi c (!a) (other_mode p a hk).grade] with θ x y
  intro b hb z
  have h d := (force_lift hp ha k ht hi c hb d).1
  simp_rw [order_shape hk h p a]
  exact (((tendsto_const_nhds.sub (x b hb)).const_mul _).sub_const _).add
    ((tendsto_const_nhds.add (y b hb)).const_mul _)

lemma moving (w : Cutoffs) (a : Bool) (x θ : ℝ) :
    Tendsto (fun T => (sloped (Sector.clip w T) θ).z a x)
      atBot (𝓝 ((Sector.ray w θ).z a x)) := by
  have d : Tendsto (fun T => w.b / (Sector.clip w T).a) atBot (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atBot_zero (𝕜 := ℝ)).comp (Sector.past w)).const_mul w.b
  have c := ((tendsto_const_nhds (x:=θ)).div (d.const_sub 1) (by simp)).ofReal
  simpa only [sub_zero,div_one] using!
    ((c.const_mul (if a then -I else I)).mul_const ((↑(1-w.b/x):ℂ))).const_add (LogPlane.edge x)

lemma moving_order (hk : 0<k) (hs : ∀ d, Lift d r (Y d) (S d))
    (p : Model) (a : Bool) (w : Cutoffs) (hx : x≤w.b) (θ : ℝ)
    (d : Settled a (incoming p k a S) θ)
    (e : Settled (!a) (outgoing p k a (!a) S) θ) :
    Tendsto (fun T => BDOrderBC.insert p k a S θ x (Sector.clip w T)) atBot
      (𝓝 (anchored p k a S w.b ((Sector.ray w θ).z a x))) := by
  have z := moving w a x θ
  have L := (large_mode p a hk).grade.diff.continuous.continuousAt.tendsto.comp z
  have M := (small_mode p a hk).grade.diff.continuous.continuousAt.tendsto.comp z
  have n : Differentiable ℂ (incoming p k a S) :=
    ((small_mode p a hk).density (hs a)).grade.time.diff
  have y : Differentiable ℂ (outgoing p k a a S) :=
    ((large_mode p a hk).density (hs a)).grade.time.diff
  have N := (primitive n _).continuousAt.tendsto.comp z
  have J := (primitive y _).continuousAt.tendsto.comp z
  unfold Settled at d e
  have h := Sector.past w
  apply (((L.mul (N.sub (d.comp h))).sub (M.mul J)).add
    (M.mul ((e.comp h).const_add (gap p k a S w.b)))).congr'
  filter_upwards [h.eventually (eventually_lt_atBot x)] with T ht
  unfold BDOrderBC.insert
  rw [← ordered_exact p hk a (fun o => (hs o).grade.diff)
    (show (Sector.clip w T).a < (Sector.clip w T).b from ht.trans_le hx)
    ⟨ht.le,hx⟩ θ,order_shape hk hs p a]
  rfl

end MWZ.CommonRay
