module
public import MWZ.CommonBCAnchorLines
/-! Agreement on any negative half-line fixes the continuation everywhere. -/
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


theorem half_unique (hb : b<0) (df : Differentiable ℂ F) (dg : Differentiable ℂ G)
    (h : ∀ x≤b, F (LogPlane.edge x) = G (LogPlane.edge x)) : F=G := by
  have d := Complex.analyticOnNhd_univ_iff_differentiable.mpr df
  have e := Complex.analyticOnNhd_univ_iff_differentiable.mpr dg
  let u := Real.log (-b)
  have l : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] u) (𝓝[≠] (u:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto u).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (mem_Ioi.mp ht).ne'
  apply d.eq_of_frequently_eq e
  apply l.frequently
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  have m := Real.exp_le_exp.mpr (mem_Ioi.mp ht).le
  dsimp only [u] at m
  rw [Real.exp_log (neg_pos.mpr hb)] at m
  simpa only [LogPlane.edge,neg_neg,Real.log_exp] using
    h (-Real.exp t) (by linarith)

lemma damp_nonzero (hx : x<0) : damping 1 (-x) ≠ 0 := by
  apply mul_ne_zero (exp_ne_zero _)
  rw [ofReal_one,one_mul,←ofReal_one,←ofReal_add]
  exact ofReal_ne_zero.mpr (show 0 < 1 + -x by linarith).ne'

theorem edge_unique (hb : b<0) (df : Differentiable ℂ F) (dg : Differentiable ℂ G)
    (h : ∀ e : ℝ, 0<e → ∀ x≤b, damping e (-x) * F (LogPlane.edge x) =
      damping e (-x) * G (LogPlane.edge x)) : F=G :=
  half_unique hb df dg (fun x hx =>
    mul_left_cancel₀ (damp_nonzero (hx.trans_lt hb)) (h 1 one_pos x hx))

theorem compare (h : Has a U) {Y : ℝ → Hol} (u : ∀ b<0, Differentiable ℂ (Y b))
    (v : ∀ b<0, ∀ e>0, ∀ x≤b, U e b x = damping e (-x)*Y b (LogPlane.edge x)) :
    Rel (CommonOuter.cut U) (fun θ w => contour a (Y w.2) θ w.1 w.2) := by
  obtain ⟨X,x,e⟩ := h
  filter_upwards [e] with θ hθ
  intro b hb
  have m := edge_unique hb (x b hb).1 (u b hb) (fun e he t ht =>
    ((x b hb).2 e he t ht).symm.trans (v b hb e he t ht))
  specialize hθ b hb
  rwa [←m]

theorem physical (hp : Physical p P) (ha : p.α≠0) (l : OpenLegs K q) (hq : 0<q)
    (o : Option Bool) (a : Bool) :
    Rel (CommonOuter.cut (commonCurrent p K q o a))
      (fun θ w => contour a (native p K q o a w.2) θ w.1 w.2) :=
  compare (current hp ha l hq o a)
    (fun _ hb => native_diff hp ha l hq o a hb)
    (fun _ hb e _ _ hx => native_real hp ha l hq o a e hx hb)

end MWZ.CommonRay
