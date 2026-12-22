module
public import MWZ.BDOrderBCCharged
/-! All continuations in this file are uniquely fixed by their real-edge
integrands. The real data determine no endpoint value by definition.
The complex BD ray is integrated before its tilt is removed. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.Orders (Proven)
variable {W : Wave} {X Y : Orders.Field} {z : ℂ}

def Continuation (W : Wave) (F : Hol) :=
  Differentiable ℂ F ∧ ∀ t<0, F (LogPlane.edge t) = W t

def extend (W : Wave) : Hol := by
  classical
  exact if h : ∃ F, Continuation W F then h.choose else 0

theorem Continuation.unique (f : Continuation W F) (g : Continuation W G) : F=G := by
  have d := Complex.analyticOnNhd_univ_iff_differentiable.mpr f.1
  have e := Complex.analyticOnNhd_univ_iff_differentiable.mpr g.1
  have l : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (mem_Ioi.mp ht).ne'
  refine d.eq_of_frequently_eq e (l.frequently (Eventually.of_forall ?_).frequently)
  intro t
  have h := (f.2 _ (negative t)).trans (g.2 _ (negative t)).symm
  simpa only [LogPlane.edge,LogPlane.time,neg_neg,Real.log_exp] using h

theorem Lift.extend_eq (f : Lift a r W F) : extend W = F := by
  have h : Continuation W F := ⟨f.grade.diff,f.real⟩
  rw [extend,dite_eq_left (show ∃ G, Continuation W G from ⟨F,h⟩)]
  exact Continuation.unique (Classical.choose_spec _) h

lemma Admits.lift (h : Admits a r W) : Lift a r W (extend W) := by
  obtain ⟨_,v⟩ := h
  rwa [v.extend_eq]

def one (a : Bool) (W : Wave) : Orders.Field := fun θ w => contour a (extend W) θ w.1 w.2
def pair (H : Bool → Wave) (C : Wave) : Orders.Field := fun θ w =>
  one false (H false) θ w + one true (H true) θ w + C w.2
def evalBD (Y : Orders.Field) : ℂ :=
  limUnder pos0 (fun θ => limUnder future (fun t => limUnder atBot (fun T => Y θ (T,t))))

theorem BD.eval (k : BD Y z) : evalBD Y=z := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [k] with θ w
  obtain ⟨L,b,c⟩ := w
  symm
  apply Tendsto.limUnder_eq
  apply b.congr'
  filter_upwards [c] with t ht using ht.limUnder_eq.symm

structure Compared (X Y : Orders.Field) (z : ℂ) : Prop where
  bridge : Rel X Y
  real : Proven X z
  tilted : BD Y z
  equal : evalBD Y=z

lemma Rel.compare (h : Rel X Y) (k : Proven X z) : Compared X Y z :=
  ⟨h,k,h.proven k,(h.proven k).eval⟩

lemma Rel.change (h : Rel X Y) {X' : Orders.Field}
    (v : ∀ e T b, T<0 → b<0 → X e (T,b)=X' e (T,b)) : Rel X' Y := by
  filter_upwards [h] with θ a
  intro x hx
  obtain ⟨z,⟨A,t,d⟩,q⟩ := a x hx
  refine ⟨z,⟨A,t,?_⟩,q⟩
  filter_upwards [d] with e he
  apply he.congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with T hT using v e T x hT hx

lemma Lift.reg (f : Lift a r W F) : Reg W := by
  have v : ContinuousOn LogPlane.edge (Iio (0:ℝ)) :=
    fun _ hx => (edge_der hx).continuousAt.continuousWithinAt
  exact (f.grade.diff.continuous.comp_continuousOn v).congr (fun t ht => (f.real _ ht).symm)

lemma one_result (u : Admits a r W) (k : r<0)
    (h : ∀ e T b, T<0 → b<0 → X e (T,b)=∫ x in T..b, damping e (-x) * W x)
    (v : Proven X z) : Compared X (one a W) z :=
  ((u.lift.rel k).change (fun e T b hT hb => (h e T b hT hb).symm)).compare v

lemma pair_result {H : Bool → Wave} {C : Wave} (u : ∀ a, Admits a r (H a)) (k : r<0)
    (h : ∀ e T b, T<0 → b<0 → X e (T,b)=
      (∫ x in T..b, damping e (-x)*H false x + damping e (-x)*H true x) + C b)
    (v : Proven X z) : Compared X (pair H C) z := by
  have j := (((u false).lift.rel k).bin ((u true).lift.rel k)
    (f:=(· + ·)) (by fun_prop)).bin (constant C) (f:=(· + ·)) (by fun_prop)
  refine (j.change ?_).compare v
  intro e T b hT hb
  have cont (a) : IntervalIntegrable (fun x => damping e (-x) * H a x) volume T b := by
    have i : Continuous (fun x => damping e (-x)) := by unfold damping;fun_prop
    exact (i.continuousOn.mul ((u a).lift.reg.mono (negInterval hT hb))).intervalIntegrable
  rw [h _ _ _ hT hb,intervalIntegral.integral_add (cont false) (cont true)]

lemma scaledP {p : Model} {P : Bool → Wave} {k : ℝ}
    (hp : External.Physical p P) (ha : p.α ≠ 0) (hk : 0<k) (a : Bool) :
    Admits a 0 (fun t => conj (P (!a) (k*t))) := by
  apply Admits.flip
  let M := External.pref p * SoftRetarded.dilation k p.l
  have hm : M≠0 := mul_ne_zero
    (div_ne_zero (ofReal_ne_zero.mpr ha) (ofReal_ne_zero.mpr p.scale_pos.ne'))
    (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hk.ne')))
  apply ((soft_all hp ha hk (!a)).admits.scale M⁻¹).congr
  intro t _
  rw [External.removed,SoftRetarded.rescale,←mul_assoc (External.pref p),inv_mul_cancel_left₀ hm]
end MWZ.BDOrderBC
