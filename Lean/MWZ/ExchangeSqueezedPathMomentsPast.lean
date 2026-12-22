module
public import MWZ.ExchangeSqueezedPathMomentsExpand
/-! Past half-line limits for the nonderivative charged vertices.
The momentum-dependent frequency retains its nonzero hard limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeLate
open MWZ.Spectrum MWZ.ExchangeAbel
open MWZ.Window (Model)
open MWZ.External (Physical)
open Clock.Bulk.SoftRetarded

def tail (H G : Wave) : ℂ := ∫ t in Iic (-1:ℝ), H t * G t

def predicted (p : Model) (N A B D : ℂ) (w : ℝ) :=
  (N*Triad.factor p w)*(fourPoly A B D 0 (fun n => plain n (ix p.l+Δ w) (-(A+B+D))) -
    ExchangeAbel.moment 0 (ix p.l+Δ w) 0 (fun _=>1))

structure Early (p : Model) (P : Bool → Wave) (a : Bool)
    (H : ℝ → ℝ → Wave) (Y : ℝ → ℂ) : Prop where
  error : Reads (fun q e => tail (H q e) (softError p.l p.m p.c (P a) q)) 0
  coeff : ∀ w, Reads (fun q e => tail (H q e) (Attach.wave p w)) (Y w)

variable {p : Model} {P : Bool → Wave} {r y z : ℝ → ℝ} {R Y Z : ℝ} {N : Wave} {n : ℂ}

lemma gradMoves (dr : Tendsto r pos0 (𝓝 R)) (a : Bool) :
    Tendsto (fun q => grad a (r q)) pos0 (𝓝 (grad a R)) :=
  (show Continuous (grad a) from by unfold grad; fun_prop).continuousAt.tendsto.comp dr

lemma vanishingRef {U : ℝ → Wave} {C : ℝ} (d : Error U C) (l : ℝ) :
    Tendsto (fun q => ExchangeAbel.moment 0 (ix l) 0 (U q)) pos0 (𝓝 0) := by
  conv => rhs; rw [← integral_zero (μ := volume.restrict (Iic (-1:ℝ))) (G:=ℂ)]
  refine low_tends (L:=U) (z:=ix l) (K:=fun _ => 0) (M:=fun _ => 0) (C := C) 0 (by decide)
    (by simp [ix]) ?_ (.of_forall fun _ => le_rfl) ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq using d.growth q hq
  intro x hx
  simpa only [entry,mul_zero,zero_div] using
    ((d.zero x hx).const_mul (pw 0 (ix l) 0 x)).div_const ((x:ℂ)^4)

theorem early (hN : Tendsto N pos0 (𝓝 n)) (hp : Physical p P)
    (pr : Prepared p P) (a : Bool) (sum : 0<R+Y+Z) (dr : Tendsto r pos0 (𝓝 R))
    (dy : Tendsto y pos0 (𝓝 Y)) (dz : Tendsto z pos0 (𝓝 Z)) :
    Early p P a (fun q => expanded p.l (N q) (grad a (r q)) (grad a (y q)) (grad a (z q)))
      (predicted p n (grad a R) (grad a Y) (grad a Z)) := by
  let K := fun q => -(grad a (r q)+grad a (y q)+grad a (z q))
  let k₀ := -(grad a R+grad a Y+grad a Z)
  have hK : ∀ q,(K q).re=0 := by intro q;cases a <;> simp [K,grad,Dyson.branchSign]
  have v : k₀ ≠ 0 := by
    intro h
    have w := congrArg Complex.im h
    cases a <;> simp [k₀,grad,Dyson.branchSign] at w <;> linarith
  have dk : Tendsto K pos0 (𝓝 k₀) :=
    (((gradMoves dr a).add (gradMoves dy a)).add (gradMoves dz a)).neg
  constructor
  · obtain ⟨_,d⟩ := soft_growth hp a
    have shift := readFour (L:=fun _=>0)
      (M:=fun i q e => moment i (ix p.l) (freq K q e) (softError p.l p.m p.c (P a) q))
      (fun i => pr i a K k₀ hK dk v) (gradMoves dr a) (gradMoves dy a) (gradMoves dz a)
    have j := (frozen hN).mul (shift.sub (frozen (vanishingRef d p.l)))
    have sim : fourPoly (grad a R) (grad a Y) (grad a Z) 0 (fun _=>0)=0 := by
      simp [fourPoly,stepPoly]
    rw [sim,sub_zero,mul_zero] at j
    apply j.congr
    filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (weighted_error _ _ _ _ _ _ (d.growth q hq) (by norm_num) (far_pos a _ _ _ he)).symm
  intro w
  have shift := readFour (M:=fun i q e => moment i (ix p.l + Δ w) (freq K q e) (fun _ => 1))
    (L := fun i => plain i (ix p.l + Δ w) k₀)
    (fun i => plain_reads i (ix p.l+Δ w) (by norm_num[Δ,ix]) hK dk v)
    (gradMoves dr a) (gradMoves dy a) (gradMoves dz a)
  have j := (frozen (hN.mul_const (Triad.factor p w))).mul
    (shift.sub (ExchangeAbel.const (moment 0 (ix p.l + Δ w) 0 (fun _ => 1))))
  apply j.congr
  filter_upwards with q
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (weighted_wave _ _ _ _ _ _ _ (far_pos a _ _ _ he)).symm

end MWZ.ExchangeLate
