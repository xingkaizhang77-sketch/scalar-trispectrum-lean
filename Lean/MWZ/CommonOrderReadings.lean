module
public import MWZ.CommonReadouts

/-! Directly evaluate each prescribed order on the common final surface.
The real and tilted families retain their original inner integrations.
No diagonal across distinct past endpoints is used here. -/
open Complex Filter Set Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonOrder
open MWZ.Window MWZ.Spectrum MWZ.CommonOuter MWZ.CommonTransport MWZ.BDOrderBC
open MWZ.ExchangeSingle (total)
open MWZ.GeneralB (frame)
open MWZ.ExchangeSqueezed (Moving)

inductive Route where
  | lateFirst | pastFirst | switchBeforeLate | linked | bd

/-- T is the negative lower endpoint. In the BD case the angle is removed
at fixed final time b. The fields include the prescribed subtractions. -/
def read (r : Route) (F G : Orders.Field) : ℂ :=
  match r with
  | .lateFirst => limUnder pos0 fun e => limUnder atBot fun T =>
      limUnder future fun b => F e (T,b)
  | .pastFirst => limUnder pos0 fun e => limUnder future fun b =>
      limUnder atBot fun T => F e (T,b)
  | .switchBeforeLate => limUnder future fun b => limUnder pos0 fun e =>
      limUnder atBot fun T => F e (T,b)
  | .linked => limUnder pos0 fun e => limUnder pos0 fun t => F e (Orders.diagonal t)
  | .bd => limUnder future fun b => limUnder pos0 fun θ =>
      limUnder atBot fun T => G θ (T,b)

variable {a b c : Filter ℝ} [a.NeBot] [b.NeBot] [c.NeBot] {z : ℂ}

/-- The witnesses supply all inner limits, not just a value for the outside filter. -/
lemma two {f : ℝ → ℝ → ℂ} (h : Orders.Twice a b f z) :
    (limUnder a fun x => limUnder b (f x)) = z := by
  obtain ⟨_,u,v⟩ := h
  exact (u.congr' (v.mono fun _ t => t.limUnder_eq.symm)).limUnder_eq

lemma three {f : ℝ → ℝ → ℝ → ℂ} (h : Orders.Three a b c f z) :
    (limUnder a fun x => limUnder b fun y => limUnder c (f x y)) = z := by
  obtain ⟨_,u,v⟩ := h
  exact (u.congr' (v.mono fun _ t => (two t).symm)).limUnder_eq

theorem fixed (r : Route) {F G : Orders.Field} (h : CommonEnd.Margin F G z) :
    read r F G = z := by
  cases r with
  | lateFirst => exact three h.time.real.lateFirst
  | pastFirst => exact three h.time.real.pastFirst
  | switchBeforeLate => exact three h.time.real.switchBeforeLate
  | linked => exact two h.time.diagonal
  | bd => exact three h.physical

theorem same (r : Route) {F G : Orders.Field} (h : CommonEnd.Margin F G z) :
    read r F G = CommonEnd.observe G :=
  (fixed r h).trans h.time.val.limUnder_eq.symm

def collapsed (r : Route) (p : Model) (X : ℝ → Mom) (q : ℝ) :=
  read r (CommonA.fromTree p (X q) q) (CommonA.pure p (X q) q)

def rawB (r : Route) (D : Central.Data) (p : Model) (Z : ℝ → Mom) (q : ℝ) :=
  read r (fourth D p (Z q) q) (rayFourth D p (Z q) q)

def rawC (r : Route) (p : Model) (i j s : ℝ → Vec) (q : ℝ) :=
  read r (atC p i j s q) (rayC p i j s q)

def single (r : Route) (D : Central.Data) (p : Model) (Z : ℝ → Mom) (q : ℝ) :=
  ExchangeSingle.prefactor D p * (tone p.l q * rawB r D p Z q).re

def squeezed (r : Route) (p : Model) (i j s : ℝ → Vec) (q : ℝ) :=
  let V := tone p.l q * (ExchangeGradient.amplitude p * rawC r p i j s q)
  V + conj V

variable {D : Central.Data} {p : Model} {g : Action.Grad} {pot : Wave}

theorem collapsed_eq (r : Route) (h : CommonEnd.Predictions D p g pot)
    {X : ℝ → Mom} (x : General.Path D.k D.t X) :
    collapsed r p X =ᶠ[pos0] fun q => CommonA.value p (X q) q := by
  filter_upwards [(h.a X x).1] with q w using same r w

theorem single_eq (r : Route) (h : CommonEnd.Predictions D p g pot)
    {X : ℝ → Mom} {s : ℝ → Vec} (x : GeneralB.Path D X s) :
    single r D p (frame X s) =ᶠ[pos0] CommonEnd.singleBD D p (frame X s) := by
  filter_upwards [(h.b X s x).1] with q w
  unfold single rawB CommonEnd.singleBD
  rw [same r w]

theorem squeezed_eq (r : Route) (h : CommonEnd.Predictions D p g pot)
    {R : ℝ} {i j s : ℝ → Vec} (hr : 0<R) (x : Moving R i j s) :
    squeezed r p i j s =ᶠ[pos0] CommonEnd.thirdBD p i j s := by
  filter_upwards [(h.c R i j s hr x).1] with q w
  unfold squeezed rawC CommonEnd.thirdBD
  rw [same r w]

/-- To compare with Central.C, move only the hard scales to their limiting
value. The finite-surface offset must still be subtracted before restoring
the two complex-conjugate terms. -/
theorem anchorC (r : Route) (h : CommonEnd.Predictions D p g pot)
    {i j s : ℝ → Vec} (x : Moving D.k i j s) :
    Tendsto (fun q => squeezed r p i j s q -
      ↑(q^(3/2:ℝ)) * Central.C D p q) pos0 (𝓝 0) := by
  have u := h.all.surfaces.layered.squeezed D.k i j s D.hk x
  have t := (offC p D.hk x).const_mul (ExchangeGradient.amplitude p)
  rw [mul_zero] at t
  have d := turn_zero p.l t
  have v := u.chart.full.sub (d.add (continuous_star.continuousAt.tendsto.comp d))
  simp only [star_zero,add_zero,sub_zero] at v
  obtain ⟨K,k⟩ := Central.geometry D
  have e := (h.all.surfaces.layered.orders.general.paths.built.tree.finite K k 0).2.2
  apply v.congr'
  filter_upwards [(h.c D.k i j s D.hk x).1,self_mem_nhdsWithin] with q w hq
  rw [e q hq,Central.EqC,ofReal_mul]
  unfold squeezed rawC
  rw [fixed r w]
  simp only [readThird,tone,Function.comp_apply,mul_sub,map_sub,starRingEnd_apply]
  abel

/-- The physical fourth momentum is r₄ = (x+y+z) q, with no restriction on
its direction. This converts back from the integration variables. -/
theorem dimensional (r : Route) (h : CommonEnd.Predictions D p g pot)
    {X : ℝ → Mom} (x : GeneralB.Dimensional D X) :
    Tendsto (fun w =>
      single r D p (frame (GeneralB.normalized D X) (GeneralB.fourth D X)) (w/total D) -
        (w/total D)^(3/2:ℝ) * TeX.singleFinite p.α p.Λ p.c p.l p.m D.x D.y D.z w)
      pos0 (𝓝 0) := by
  have l : 0<total D := add_pos (add_pos D.hx D.hy) D.hz
  have f := GeneralB.rescale (inv_pos.mpr l)
  apply (((h.b _ _ x.path).2).comp f).congr'
  filter_upwards [f.eventually (single_eq r h x.path)] with w v
  simp only [Function.comp_apply] at v ⊢
  rw [div_eq_mul_inv w,mul_comm w,v,mul_inv_cancel_left₀ l.ne']

/-- Each route supplies the fixed-momentum values including any offsets,
the appendix formulae, and comparison with the exact Central.A/B/C functions
on which the large-parameter theorem acts. -/
structure Signals (r : Route) (D : Central.Data) (p : Model) : Prop where
  a : ∀ X, General.Path D.k D.t X →
    (∀ᶠ q in pos0, collapsed r p X q = General.read p (X q) q) ∧
    Tendsto (fun q => collapsed r p X q -
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m D.k D.k D.t D.t q : ℂ)) pos0 (𝓝 0) ∧
    ∀ j, Tendsto (fun q => collapsed r p X q - Central.A (General.setS D q) p j) pos0 (𝓝 0)
  b : ∀ X s, GeneralB.Path D X s →
    (∀ᶠ q in pos0, let Z := frame X s; rawB r D p Z q = valB D p Z q - offsetB D p Z q) ∧
    Tendsto (offsetB D p (frame X s)) pos0 (𝓝 0) ∧
    Tendsto (fun q => single r D p (frame X s) q - q^(3/2:ℝ) *
      TeX.singleFinite p.α p.Λ p.c p.l p.m D.x D.y D.z (total D*q)) pos0 (𝓝 0) ∧
    ∀ K, Central.route D K → Tendsto (fun q => single r D p (frame X s) q - q^(3/2:ℝ) *
      (Central.B (General.setR D (total D*q)) p K).re) pos0 (𝓝 0)
  dimensionalB : ∀ X, GeneralB.Dimensional D X →
    Tendsto (fun w =>
      single r D p (frame (GeneralB.normalized D X) (GeneralB.fourth D X)) (w/total D) -
        (w/total D)^(3/2:ℝ) * TeX.singleFinite p.α p.Λ p.c p.l p.m D.x D.y D.z w)
      pos0 (𝓝 0)
  c : ∀ R i j s, 0<R → Moving R i j s →
    (∀ᶠ q in pos0, rawC r p i j s q = valC p p.BG i j s q - offsetC p i j q) ∧
    Tendsto (offsetC p i j) pos0 (𝓝 0) ∧
    Tendsto (fun q => squeezed r p i j s q -
      ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag (i q)) (mag (j q)) q))
      pos0 (𝓝 0)
  centralC : ∀ i j s, Moving D.k i j s →
    Tendsto (fun q => squeezed r p i j s q - ↑(q^(3/2:ℝ)) * Central.C D p q) pos0 (𝓝 0)

theorem signals (r : Route) (h : CommonEnd.Predictions D p g pot) : Signals r D p := by
  refine ⟨?_,?_,fun _ x => dimensional r h x,?_,fun _ _ _ c => anchorC r h c⟩
  · intro X x
    obtain ⟨f,t⟩ := h.a X x
    have u := collapsed_eq r h x
    refine ⟨f.mono fun _ w => fixed r w,t.congr' ?_,fun j =>
      ((h.all.collapsed X x).wave j).congr' ?_⟩
    all_goals filter_upwards [u] with q w; rw [w]
  · intro X s x
    obtain ⟨f,t⟩ := h.b X s x
    have u := single_eq r h x
    refine ⟨f.mono fun _ w => fixed r w,offB p x,t.congr' ?_,fun K k =>
      ((h.all.single X s x).1.target K k).congr' ?_⟩
    all_goals filter_upwards [u] with q w; rw [w]
  · intro R i j s hr x
    obtain ⟨f,t⟩ := h.c R i j s hr x
    refine ⟨f.mono fun _ w => fixed r w,offC p hr x,t.congr' ?_⟩
    filter_upwards [squeezed_eq r h hr x] with q w
    rw [w]

structure Verified (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave) : Prop where
  verifiedSurface : CommonEnd.Predictions D p g pot
  routes : ∀ r, Signals r D p

theorem verify (h : CommonEnd.Predictions D p g pot) : Verified D p g pot :=
  ⟨h,fun r => signals r h⟩

/-- All routes are proved for each positive scale. We use the same finite
family at fixed momenta to obtain the large-parameter conclusion. -/
theorem results (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)
    (hg : g 0 = -1) (ha : p.α ≠ 0) (hl : 0<p.l) :
    Verified D p g pot ∧
    (∀ n : ℝ, 0<n → Verified D (Central.scale p n) g pot) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  obtain ⟨u,v,_⟩ := CommonEnd.results D p g pot hg ha hl
  have t (n : ℝ) (hn : 0<n) := verify (v n hn)
  exact ⟨verify u,t,fun h K k j =>
    Central.asymptotic D p ha h K j (fun n hn =>
      (t n hn).verifiedSurface.all.surfaces.layered.orders.general.paths.built.tree.finite K k j)⟩

end MWZ.CommonOrder
