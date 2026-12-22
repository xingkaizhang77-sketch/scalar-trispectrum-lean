module
public import MWZ.BDOrderBCSwitch
/-! Integrate the original holomorphic density with dη on a straight
tilted ray and an arc to the common real observation point. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}


def vol (F : Hol) (z : ℂ) := eta z * F z

def contour (a : Bool) (F : Hol) (θ T t : ℝ) :=
  (∫ x in Real.log (-T)..Real.log (-t), vol F (pt a x θ)) +
  (∫ y in θ..0, tangent a * vol F (pt a (Real.log (-t)) y))

lemma contour_eq (df : Differentiable ℂ (vol F)) (a : Bool) (θ T t : ℝ) :
    contour a F θ T t = prim (vol F) (edge t) - prim (vol F) (pt a (Real.log (-T)) θ) := by
  rw [contour,along df,vertical df,pt_zero,LogPlane.edge]
  ring

lemma real_eq {T t : ℝ} (hT : T<0) (ht : t<0)
    (df : Differentiable ℂ F) (W : Wave) (hw : ∀ x<0, F (edge x) = x * W x) :
    (∫ x in T..t, W x) = prim F (edge t) - prim F (edge T) := by
  have neg : ∀ x ∈ uIcc T t, x < 0 := fun _ hu => hu.2.trans_lt (max_lt hT ht)
  have der (x : ℝ) (hx : x<0) : HasDerivAt (fun x => prim F (edge x)) (W x) x := by
    apply ((primitive df (edge x)).comp x (edge_der hx)).congr_deriv
    rw [hw _ hx]
    field_simp [ofReal_ne_zero.mpr hx.ne]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => der x (neg x hx))
  apply ContinuousOn.intervalIntegrable
  have u : ContinuousOn LogPlane.edge (uIcc T t) := fun x hx =>
    (edge_der (neg x hx)).continuousAt.continuousWithinAt
  apply ((df.continuous.comp_continuousOn u).div continuous_ofReal.continuousOn
    (fun x hx => ofReal_ne_zero.mpr (neg x hx).ne)).congr
  intro x hx
  simp only [Function.comp_apply,Pi.div_apply,hw _ (neg x hx)]
  field_simp [ofReal_ne_zero.mpr (neg x hx).ne]

lemma early_log : Tendsto (fun x : ℝ => Real.log (-x)) atBot atTop :=
  Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop

structure Lift (a : Bool) (r : ℝ) (W : Wave) (F : Hol) : Prop where
  grade : Grade a F r
  real : ∀ t<0, F (LogPlane.edge t) = W t

def Admits (a : Bool) (r : ℝ) (W : Wave) := ∃ F, Lift a r W F
variable {W Y : Wave}

lemma Grade.decay (h : Grade a F r) (k : r<0) :
    ∃ θ C N ρ : ℝ, 0<θ ∧ θ≤1 ∧ ρ<0 ∧ Falls a F θ C N ρ := by
  obtain ⟨θ,C,N,b,p,_,f⟩ := h.bound (-r/2) (by linarith)
  exact ⟨θ,C,N,_,b,p,show r+-r/2<0 by linarith,f⟩

lemma Lift.ray (h : Lift a r W F) (k : r<0) :
    ∀ᶠ θ in pos0, ∀ t : ℝ, Tendsto (fun T => contour a F θ T t)
      atBot (𝓝 (tail a (vol F) (edge t))) := by
  have g : Grade a (vol F) r := h.grade.time
  obtain ⟨θ,C,N,ρ,p,j,b,d⟩ := g.decay k
  filter_upwards [Ioo_mem_nhdsGT p] with y hy
  intro t
  obtain ⟨_,u⟩ := d.bound b hy.1 hy.2.le
  simp_rw [contour_eq g.diff,tail,d.endpoint g.diff b j p,←d.same g.diff b j hy.1 hy.2.le]
  exact tendsto_const_nhds.sub ((flight g.diff u).2.1.comp early_log)

lemma Lift.switched (h : Lift a r W F) (k : r<0) {t : ℝ} (ht : t<0) :
    Orders.Twice pos0 atBot (fun e T => ∫ x in T..t, damping e (-x)*W x)
      (tail a (vol F) (edge t)) := by
  have g : Grade a (vol F) r := h.grade.time
  obtain ⟨θ,C,N,ρ,p,j,b,d⟩ := g.decay k
  have v := ((prim_cont g.diff (edge t)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [shift_zero] at v
  refine ⟨_,v.sub (d.release g.diff b j p),?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
  apply (tendsto_const_nhds.sub ((d.toReal g.diff b j p he).comp early_log)).congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with T hT
  symm
  apply real_eq hT ht (switch_diff g.diff e)
  intro x hx
  rw [shift_real _ _ hx,vol,edge_eta hx,h.real x hx]
  ring

lemma unique {g : ℝ → ℝ → ℂ} {v u : ℂ} (h : Orders.Twice pos0 atBot g v)
    (j : Orders.Twice pos0 atBot g u) : v=u := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨_,r,t⟩ := j
  refine tendsto_nhds_unique (p.congr' ?_) r
  filter_upwards [q,t] with _ h i using tendsto_nhds_unique h i

def Rel (X Y : Orders.Field) :=
  ∀ᶠ θ in pos0, ∀ t : ℝ, t<0 → ∃ v, Orders.Twice pos0 atBot (fun e T => X e (T,t)) v ∧
    Tendsto (fun T => Y θ (T,t)) atBot (𝓝 v)
def BD (Y : Orders.Field) (v : ℂ) :=
  ∀ᶠ θ in pos0, Orders.Twice future atBot (fun t T => Y θ (T,t)) v

lemma Lift.rel (h : Lift a r W F) (k : r<0) :
    Rel (fun e w => ∫ x in w.1..w.2, damping e (-x)*W x)
        (fun θ w => contour a F θ w.1 w.2) := by
  filter_upwards [h.ray k] with θ d
  exact fun t ht => ⟨_,h.switched k ht,d t⟩

variable {X X' Y' Z : Orders.Field} {v : ℂ}

lemma Rel.proven (h : Rel X Z) (p : Orders.Proven X v) : BD Z v := by
  obtain ⟨L,t,b⟩ := p.switchBeforeLate
  filter_upwards [h] with θ hθ
  refine ⟨L,t,?_⟩
  filter_upwards [b,self_mem_nhdsWithin] with x hx sx
  obtain ⟨w,hw,q⟩ := hθ x sx
  exact unique hw hx ▸ q

lemma Rel.bin (h : Rel X Z) (j : Rel X' Y') {f : ℂ → ℂ → ℂ}
    (hf : Continuous (fun p : ℂ × ℂ => f p.1 p.2)) :
    Rel (fun e w => f (X e w) (X' e w)) (fun θ w => f (Z θ w) (Y' θ w)) := by
  filter_upwards [h,j] with θ p q
  intro x hx
  obtain ⟨u,⟨_,d,s⟩,i⟩ := p x hx
  obtain ⟨v,⟨_,j,t⟩,l⟩ := q x hx
  refine ⟨f u v, ⟨_,hf.continuousAt.tendsto.comp (d.prodMk_nhds j),?_⟩,
    hf.continuousAt.tendsto.comp (i.prodMk_nhds l)⟩
  filter_upwards [s,t] with e he k using hf.continuousAt.tendsto.comp (he.prodMk_nhds k)

lemma constant (C : Wave) : Rel (fun _ w => C w.2) (fun _ w => C w.2) :=
  .of_forall fun _ t _ => ⟨C t,⟨fun _ => C t,tendsto_const_nhds,.of_forall fun _ => tendsto_const_nhds⟩,tendsto_const_nhds⟩
end MWZ.BDOrderBC
