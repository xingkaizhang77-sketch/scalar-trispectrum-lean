module
public import MWZ.ExchangeDirectFP
/-! Three iterated limits of the same regulated quantity. Time arguments
are the (negative) initial and final conformal times. No operation on a
limit value is allowed without existence of every preceding limit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Orders
open MWZ.Spectrum
abbrev Field := ℝ → ℝ × ℝ → ℂ

def Twice (a b : Filter ℝ) (f : ℝ → ℝ → ℂ) (z : ℂ) :=
  ∃ g : Wave, Tendsto g a (𝓝 z) ∧ ∀ᶠ x in a, Tendsto (f x) b (𝓝 (g x))

def Three (a b c : Filter ℝ) (f : ℝ → ℝ → ℝ → ℂ) (z : ℂ) :=
  ∃ g : Wave, Tendsto g a (𝓝 z) ∧ ∀ᶠ x in a, Twice b c (f x) (g x)

structure Proven (F : Field) (z : ℂ) : Prop where
  lateFirst : Three pos0 atBot future (fun e T r => F e (T,r)) z
  pastFirst : Three pos0 future atBot (fun e r T => F e (T,r)) z
  switchBeforeLate : Three future pos0 atBot (fun r e T => F e (T,r)) z
  joint : ∃ g : Wave, Tendsto g pos0 (𝓝 z) ∧ ∀ᶠ e in pos0, Tendsto (F e) Tilt.ends (𝓝 (g e))

variable {a b c : Filter ℝ} {f g : ℝ → ℝ → ℝ → ℂ} {F G : Field} {x y : ℂ}

theorem Three.bin (j : Three a b c f x) (k : Three a b c g y)
    {h : ℂ → ℂ → ℂ} (hh : Continuous (fun v : ℂ × ℂ => h v.1 v.2)) :
    Three a b c (fun p q r => h (f p q r) (g p q r)) (h x y) := by
  obtain ⟨u,t,v⟩ := j
  obtain ⟨w,r,s⟩ := k
  refine ⟨_,hh.continuousAt.tendsto.comp (t.prodMk_nhds r),?_⟩
  filter_upwards [v,s] with m i l
  obtain ⟨_,a,d⟩ := i
  obtain ⟨_,b,e⟩ := l
  refine ⟨_,hh.continuousAt.tendsto.comp (a.prodMk_nhds b),?_⟩
  filter_upwards [d,e] with n i l using hh.continuousAt.tendsto.comp (i.prodMk_nhds l)

theorem Proven.bin (j : Proven F x) (k : Proven G y)
    {h : ℂ → ℂ → ℂ} (hh : Continuous (fun v : ℂ × ℂ => h v.1 v.2)) :
    Proven (fun e w => h (F e w) (G e w)) (h x y) :=
  by
    obtain ⟨_,u,s⟩ := j.joint
    obtain ⟨_,r,t⟩ := k.joint
    refine ⟨j.1.bin k.1 hh,j.2.bin k.2 hh,j.3.bin k.3 hh,_,
      hh.continuousAt.tendsto.comp (u.prodMk_nhds r),?_⟩
    filter_upwards [s,t] with _ i l using hh.continuousAt.tendsto.comp (i.prodMk_nhds l)
theorem Proven.add (j : Proven F x) (k : Proven G y) :
    Proven (fun e w => F e w + G e w) (x+y) := j.bin k (h:=(· + ·)) (by fun_prop)
theorem Proven.sub (j : Proven F x) (k : Proven G y) :
    Proven (fun e w => F e w - G e w) (x-y) := j.bin k (h:=(· - ·)) (by fun_prop)
theorem Proven.mul (j : Proven F x) (k : Proven G y) :
    Proven (fun e w => F e w * G e w) (x*y) := j.bin k (h:=(· * ·)) (by fun_prop)
theorem fixed (x : ℂ) : Proven (fun _ _ => x) x := by
  constructor
  all_goals first | exact ⟨fun _ => x,tendsto_const_nhds,.of_forall fun _ => tendsto_const_nhds⟩ | exact ⟨fun _ => x,tendsto_const_nhds,
    .of_forall fun _ => ⟨fun _ => x,tendsto_const_nhds,.of_forall fun _ => tendsto_const_nhds⟩⟩
theorem Proven.scale (j : Proven F x) (c : ℂ) :
    Proven (fun e w => c * F e w) (c*x) := (fixed c).mul j
theorem Proven.congr (j : Proven F x)
    (u : ∀ e, 0<e → ∀ T r, T< -1 → -1<r → r<0 → F e (T,r) = G e (T,r)) :
    Proven G x := by
  constructor
  · obtain ⟨L,h,t⟩ := j.1
    refine ⟨L,h,?_⟩
    filter_upwards [t,self_mem_nhdsWithin] with e g he
    obtain ⟨l,a,b⟩ := g
    refine ⟨l,a,?_⟩
    filter_upwards [b,eventually_lt_atBot (-1:ℝ)] with T c d
    apply c.congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with r hr using u e he T r d hr.1 hr.2
  · obtain ⟨L,h,t⟩ := j.2
    refine ⟨L,h,?_⟩
    filter_upwards [t,self_mem_nhdsWithin] with e g he
    obtain ⟨l,a,b⟩ := g
    refine ⟨l,a,?_⟩
    filter_upwards [b,Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with r c d
    exact c.congr' ((eventually_lt_atBot (-1:ℝ)).mono fun T hT => u e he T r hT d.1 d.2)
  · obtain ⟨L,h,t⟩ := j.3
    refine ⟨L,h,?_⟩
    filter_upwards [t,Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)] with r g d
    obtain ⟨l,a,b⟩ := g
    refine ⟨l,a,?_⟩
    filter_upwards [b,self_mem_nhdsWithin] with e c he
    exact c.congr' ((eventually_lt_atBot (-1:ℝ)).mono fun T hT => u e he T r hT d.1 d.2)

  · obtain ⟨L,h,t⟩ := j.joint
    refine ⟨L,h,?_⟩
    filter_upwards [t,self_mem_nhdsWithin] with e g he
    apply g.congr'
    exact eventually_prod_iff.mpr ⟨_,eventually_lt_atBot (-1:ℝ),_,
      (show ∀ᶠ r in future, r ∈ Ioo (-1:ℝ) 0 from Ioo_mem_nhdsLT neg_one_lt_zero),
        fun {T} a {r} b => u e he T r a b.1 b.2⟩

def diagonal (r : ℝ) := (-(r⁻¹),-r)

lemma diagonal_ends : Tendsto diagonal pos0 Tilt.ends := by
  have n : Tendsto (fun r : ℝ => -r) pos0 future := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using ((tendsto_id (x:=pos0)).mono_right nhdsWithin_le_nhds).neg,
      Eventually.mono self_mem_nhdsWithin fun r h => neg_lt_zero.mpr (mem_Ioi.mp h)⟩
  exact (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero).prodMk n

theorem Proven.linked (h : Proven F x) :
    Twice pos0 pos0 (fun e r => F e (diagonal r)) x := by
  obtain ⟨l,r,t⟩ := h.joint
  exact ⟨l,r,t.mono fun _ g => g.comp diagonal_ends⟩

lemma by_joint {A B : Filter ℝ} [B.NeBot] {U : ℝ × ℝ → ℂ}
    (j : Tendsto U (A ×ˢ B) (𝓝 x))
    (p : ∀ᶠ t in A, ∃ z : ℂ, Tendsto (fun u => U (t,u)) B (𝓝 z)) :
    Twice A B (fun t u => U (t,u)) x := by
  let V := fun t => limUnder B (fun u => U (t,u))
  have q : ∀ᶠ t in A, Tendsto (fun u => U (t,u)) B (𝓝 (V t)) := by
    filter_upwards [p] with t ht
    obtain ⟨z,h⟩ := ht
    rw [show V t=z from h.limUnder_eq]
    exact h
  refine ⟨V,Metric.tendsto_nhds.mpr fun ε he => ?_,q⟩
  obtain ⟨_,a,_,b,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp j _ (half_pos he))
  filter_upwards [a,q] with t ht w
  exact lt_of_le_of_lt (le_of_tendsto (w.dist tendsto_const_nhds)
    (b.mono fun _ k => (h ht k).le)) (half_lt_self he)

lemma exists_of_joint {A B : Filter ℝ} [A.NeBot] [B.NeBot] {U : ℝ × ℝ → ℂ}
    (j : Tendsto U (A ×ˢ B) (𝓝 x)) {f : Wave}
    {S : Set ℝ} (d : ∀ᶠ u in B, u ∈ S) (h : ∀ᶠ t in A, ∀ u ∈ S, ∀ v ∈ S, f u - f v = U (t,u) - U (t,v)) :
    ∃ z, Tendsto f B (𝓝 z) := by
  suffices Cauchy (map f B) from CompleteSpace.complete this
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨_,a,V,b,l⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp j _ (half_pos he))
  obtain ⟨t,ht,r⟩ := (a.and h).exists
  refine ⟨f '' {u | V u ∧ u ∈ S},mem_map.mpr ((b.and d).mono fun u hu => ⟨u,hu,rfl⟩),?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [dist_eq_norm,r u hu.2 v hv.2,←dist_eq_norm]
  exact (dist_triangle_right _ _ x).trans_lt (by
    have k := l ht hu.1
    have m := l ht hv.1
    linarith)

end MWZ.Orders
