module
public import MWZ.ExchangeExtrapolate
public import MWZ.ExchangeRealSix
public import MWZ.ExchangeCauchy

/-! In the collapsed channel take the past boundary and the zero-switch
boundary at fixed momentum. Then send the common closing surface to
zero, still at fixed momentum. Only then take the soft limit of the
difference of the full and leading kernels. Both projections are kept. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeDiff
open MWZ.Window MWZ.Sector MWZ.Spectrum MWZ.Pure MWZ.Probe MWZ.Moving

def surface (x : ℝ) : Cutoffs :=
  if hx : 0<x then ⟨-1,-x,by norm_num,neg_lt_zero.mpr hx⟩ else ⟨-1,-1,by norm_num,by norm_num⟩

lemma closing {x : ℝ} (hx : 0<x) : (surface x).b = -x := by
  simp only [surface,dite_eq_left hx]

def lateError (p : Model) (θ k r : ℝ) (b : Bool) (s x : ℝ) :=
  remainder (surface x) θ p k r b s 0

def switchedError (w : Cutoffs) (p : Model) (k r : ℝ) (b : Bool) (s e : ℝ) :=
  six w p k r e 0 0 s b - target w p k r e 0 s b

def afterPast (p : Model) (k r : ℝ) (b : Bool) (s x : ℝ) :=
  limUnder pos0 (switchedError (surface x) p k r b s)

def afterEnds (p : Model) (k r : ℝ) (b : Bool) (s : ℝ) :=
  limUnder pos0 (afterPast p k r b s)

variable {θ k r : ℝ} (h : Allowed θ θ) (p : Model) (hk : 0<k) (hr : 0<r) (b : Bool)
include h hk hr

theorem close_shell :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ s in pos0, ∀ x y : ℝ, 0<y → y≤x → x≤2*y → x≤1 →
      ‖lateError p θ k r b s x - lateError p θ k r b s y‖ ≤ C*x^((1:ℝ)/192) := by
  let M : ℕ := 192*12+1
  obtain ⟨A,a,f⟩ := ExchangeReal.six_late h p hk hr b
  obtain ⟨B,c,g⟩ := uniform_error h p hk hr b M
  refine ⟨costBound M A B,cost_nonneg M a c,?_⟩
  filter_upwards [f,g,Ioo_mem_nhdsGT one_pos] with s F G hs
  intro x y hy hyx hxy hx
  have X := closing (hy.trans_le hyx)
  have Y := closing hy
  have U : -1≤(surface x).b := by rw [X];linarith
  have V : (surface x).b≤(surface y).b := by rw [X,Y];linarith
  refine two_surface (M:=M) rfl a c hs.1 hs.2.le hy hyx hxy hx
    (remainder (surface x) θ p k r b s) (remainder (surface y) θ p k r b s) ?_ ?_ ?_
  · intro e he he'
    simpa only [remainder,leadingRay,ite_eq_right he.ne',X,neg_neg] using F _ _ U V e he he'
  · intro e he hm
    simpa only [X,neg_neg] using G _ U e he hm
  · intro e he hm
    simpa only [Y,neg_neg] using G _ (U.trans V) e he hm

lemma switched_limit :
    ∀ᶠ s in pos0, ∀ w : Cutoffs, -1≤w.b →
      Tendsto (switchedError w p k r b s) pos0 (𝓝 (remainder w θ p k r b s 0)) := by
  obtain ⟨C,_,r₁⟩ := ExchangeDiff.six_stable 1 h p hk hr b
  filter_upwards [r₁,ExchangeReal.all_windows h p hk hr b,self_mem_nhdsWithin] with s f j hs
  intro w hw
  obtain ⟨_,_,_,g⟩ := Exchange.transfer w h p hk hr b
  have a : Tendsto (fun e : ℝ => C*(2*e/(-w.b)^12)) pos0 (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      (((show Tendsto (fun e : ℝ => e) pos0 (𝓝 0) from nhdsWithin_le_nhds).const_mul 2).div_const
        ((-w.b)^12)).const_mul C
  have q : Tendsto (fun e => six w p k r e 0 0 s b) pos0 (𝓝 (six w p k r 0 0 θ s b)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' _ a
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [← j w e he,norm_sub_rev]
    simpa only [diff,zero_add,pow_one] using f w hw e (mem_Ioi.mp he).le
  rw [at_zero]
  exact q.sub (g s hs).1

lemma past_uniform :
    ∀ᶠ s in pos0, ∀ w : Cutoffs, Tendsto (fun x =>
      (Pure.group w θ p k r s 0 x + (if b then -1 else 1) *
        Pure.group w θ p k r (shift p.m s) 0 x)/2) atBot
          (𝓝 (Exchange.physical w θ p k r b s)) := by
  have first : ∀ᶠ t in pos0, ∀ w : Cutoffs, Tendsto (Pure.group w θ p k r t 0) atBot
      (𝓝 (Sector.triple w p k r 0 0 θ t)) := by
    have t : Tendsto (period p.m) pos0 pos0 := (Probe.scale p.m).comp (Probe.scale p.m)
    have u := Pure.physical hk hr
    filter_upwards [self_mem_nhdsWithin,u,t.eventually u,(t.comp t).eventually u] with v hv x y z
    intro w
    have j {a : ℝ} (ha : 0<a) (q : Fits (Geometry.quad k r a) a) :=
      Pure.limit w p (Action.mu_pos p.principal).ne' ha q h (le_refl 0) (le_refl 0)
    have g : 0<v := hv
    exact (((j (Probe.pos p.m (Probe.pos p.m g)) z).sub ((j (Probe.pos p.m g) y).const_mul
      ((gain p.m:ℂ)^2+(gain p.m:ℂ)^4))).add
      ((j g x).const_mul ((gain p.m:ℂ)^6))).div_const (Probe.den p.m)
  filter_upwards [first,(Probe.scale p.m).eventually first] with s l z
  intro w
  exact ((l w).add ((z w).const_mul (if b then (-1:ℂ) else 1))).div_const 2

theorem release :
    (∀ᶠ s in pos0, Tendsto (afterPast p k r b s) pos0 (𝓝 (afterEnds p k r b s))) ∧
    Tendsto (afterEnds p k r b) pos0 (𝓝 0) := by
  obtain ⟨C,hC,f⟩ := close_shell h p hk hr b
  have fix (x : ℝ) (_ : 0<x) (_ : x≤1) : Tendsto (fun s => lateError p θ k r b s x)
      pos0 (𝓝 0) := by
    unfold lateError
    simp only [at_zero]
    exact Exchange.past_first _ h p hk hr b
  obtain ⟨a,z⟩ := uniform_end hC (by norm_num : (0:ℝ)<1/192) f fix
  have u : ∀ᶠ s in pos0, afterPast p k r b s =ᶠ[pos0] lateError p θ k r b s := by
    filter_upwards [switched_limit h p hk hr b] with s r₁
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    exact (r₁ (surface x) (by rw [closing hx.1];linarith [hx.2])).limUnder_eq
  have d : ∀ᶠ s in pos0,
      afterEnds p k r b s = limUnder pos0 (lateError p θ k r b s) :=
    (a.and u).mono fun _ e => (e.1.congr' e.2.symm).limUnder_eq
  refine ⟨?_,z.congr' (d.mono fun _ v => v.symm)⟩
  filter_upwards [a,u,d] with s c e j
  rw [j]
  exact c.congr' e.symm
end MWZ.ExchangeDiff
