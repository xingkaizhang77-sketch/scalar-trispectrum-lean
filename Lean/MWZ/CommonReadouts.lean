module
public import MWZ.CommonMain
/- Direct regression from actual common-surface readings to the printed formulae.
   In particular these statements do not take a value of an integral as input. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.CommonA
open MWZ.Window MWZ.Window.Split MWZ.Spectrum MWZ.External MWZ.BDOrderBC MWZ.FiniteCollapsed
open MWZ.Orders (Proven)
open MWZ.General MWZ.BDOrderA
open MWZ.BoundaryAgreement (Joint joint_compare finite_surface)
variable {p : Model} {P : Bool → Wave} {K : Mom} {s : ℝ}
set_option maxHeartbeats 1200000

theorem match_at (hp : Physical p P) (ha : p.α≠0) (cfg : LogPlane.legal K)
    (v : BoundaryAgreement.Fixed p K s) :
    BoundaryAgreement.JointMatch (fromTree p K s) (pure p K s) := by
  have i := v.controls
  have r := add_rel hp ha cfg i
  refine eventually_prod_iff.mpr ⟨_,r.and (Ioc_mem_nhdsGT one_pos),_,
    Ioo_mem_nhdsLT neg_one_lt_zero,?_⟩
  intro θ h t u
  obtain ⟨_,⟨L,d,k⟩,j⟩ := finite_surface (v.original θ h.2.1 h.2.2) i.recovery u
  obtain ⟨_,⟨M,y,w⟩,m⟩ := h.1 t u.2
  refine ⟨_,⟨_,d.add y,?_⟩,j.add m⟩
  filter_upwards [k,w] with e z a
  apply (z.add a).congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with T hT
  simp only [fromTree,GeneralDiff.difference,added,Tilt.sampled,
    dite_eq_left (And.intro hT u.2)]
  rw [i.recovery.full,i.recovery.split]
  unfold General.rest
  abel

end MWZ.CommonA

namespace MWZ.CommonEnd
open MWZ.Window MWZ.Spectrum MWZ.CommonOuter MWZ.CommonTransport
open MWZ.CommonBC MWZ.BoundaryAgreement MWZ.BDOrderBC
open MWZ.Attach (cycle)
open MWZ.GeneralB (frame)
open MWZ.ExchangeSingle (total)
open MWZ.ExchangeSqueezed (Moving)
set_option maxHeartbeats 1400000


/-- A real neighbourhood of negative upper endpoints shares one interval
of small angles. At fixed b the angle may go to zero before b moves. -/
structure Margin (F G : Orders.Field) (v : ℂ) : Prop where
  time : Joint F G v
  same : JointMatch F G
  physical : Orders.Three future pos0 atBot (fun b θ T => G θ (T,b)) v

theorem margin {F G : Orders.Field} {v : ℂ} (h : Joint F G v) (m : JointMatch F G) :
    Margin F G v := by
  obtain ⟨L,k,s⟩ := h.real.switchBeforeLate
  obtain ⟨A,hA,B,hB,t⟩ := eventually_prod_iff.mp m
  refine ⟨h,m,L,k,?_⟩
  filter_upwards [hB,s] with b hb r
  refine ⟨fun _ => L b,tendsto_const_nhds,?_⟩
  filter_upwards [hA] with θ hθ
  obtain ⟨w,H,j⟩ := t hθ hb
  rw [BDOrderBC.unique r H]
  exact j

lemma fixed_margin {F G : Orders.Field} {v : ℂ} (h : Joint F G v) (m : Rel F G) :
    Margin F G v :=
  margin h (eventually_prod_iff.mpr ⟨_,m,_,self_mem_nhdsWithin,fun {_} i {_} j => i _ j⟩)

variable (D : Central.Data) (p : Model) (g : Action.Grad) (pot : Wave)
    (hg : g 0 = -1) (ha : p.α≠0) (hl : 0<p.l)

include hg ha hl D pot
theorem appendixA (X : ℝ → Mom) (x : General.Path D.k D.t X) :
    Tendsto (fun q => CommonA.value p (X q) q -
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m D.k D.k D.t D.t q : ℂ)) pos0 (𝓝 0) := by
  have v := (main D p g pot hg ha hl).1
  apply ((v.collapsed X x).wave 0).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  let A := General.setS D q
  have t := (Exchange.verify A p g pot hg ha hl).tree
  obtain ⟨K,k⟩ := t.triangle
  rw [(t.finite K k 0).1]
  simp only [A,General.setS,Central.EqA,dite_eq_left (mem_Ioi.mp hq)]

theorem appendixB (X : ℝ → Mom) (s : ℝ → Vec) (m : GeneralB.Path D X s) :
    Tendsto (fun q => singleBD D p (frame X s) q - q^(3/2:ℝ) *
      TeX.singleFinite p.α p.Λ p.c p.l p.m D.x D.y D.z (total D*q)) pos0 (𝓝 0) := by
  have v := (main D p g pot hg ha hl).1
  obtain ⟨K,k⟩ := Central.geometry D
  apply ((v.single X s m).1.target K k).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have pos : 0<total D*q := mul_pos (add_pos (add_pos D.hx D.hy) D.hz) (mem_Ioi.mp hq)
  let B := General.setR D (total D*q)
  have k' : Central.route B K := by simpa only [B,General.setR,dite_eq_left pos,Central.route] using k
  rw [((Exchange.verify B p g pot hg ha hl).tree.finite K k' 0).2.1,ofReal_re]
  simp only [B,General.setR,dite_eq_left pos,Central.EqB]

theorem appendixC (R : ℝ) (i j s : ℝ → Vec) (hr : 0<R) (c : Moving R i j s) :
    Tendsto (fun q => thirdBD p i j s q -
      ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag (i q)) (mag (j q)) q))
    pos0 (𝓝 0) :=
  (((main D p g pot hg ha hl).1.squeezed R i j s hr c).1.target)


structure Predictions : Prop where
  all : Verified D p g pot
  a : ∀ X, General.Path D.k D.t X →
    (∀ᶠ q in pos0, Margin (CommonA.fromTree p (X q) q) (CommonA.pure p (X q) q)
      (General.read p (X q) q)) ∧
    Tendsto (fun q => CommonA.value p (X q) q -
      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m D.k D.k D.t D.t q : ℂ)) pos0 (𝓝 0)
  b : ∀ X s, GeneralB.Path D X s →
    (∀ᶠ q in pos0, let Z := frame X s; Margin (fourth D p (Z q) q) (rayFourth D p (Z q) q)
      (valB D p Z q - offsetB D p Z q)) ∧
    Tendsto (fun q => singleBD D p (frame X s) q - q^(3/2:ℝ) *
      TeX.singleFinite p.α p.Λ p.c p.l p.m D.x D.y D.z (total D*q)) pos0 (𝓝 0)
  c : ∀ R i j s, 0<R → Moving R i j s →
    (∀ᶠ q in pos0, Margin (atC p i j s q) (rayC p i j s q)
      (valC p p.BG i j s q - offsetC p i j q)) ∧
    Tendsto (fun q => thirdBD p i j s q -
      ↑(q^(3/2:ℝ) * TeX.squeezedFinite p.α p.Λ p.c p.l p.m (mag (i q)) (mag (j q)) q))
      pos0 (𝓝 0)

theorem predictions : Predictions D p g pot := by
  have v := (main D p g pot hg ha hl).1
  obtain ⟨_,hp⟩ := External.produce p hl
  obtain ⟨_,_,h,_,_⟩ := v.surfaces.layered.orders.general.paths.built.tree.background
  refine ⟨v,?_,?_,?_⟩
  · intro X x
    refine ⟨?_,appendixA D p g pot hg ha hl X x⟩
    obtain ⟨_,_,hd,_,cfg⟩ := x.band D.hk D.ht
    filter_upwards [(v.collapsed X x).atFixed,(v.surfaces.collapsed X x).original.ends,cfg]
      with q j f u using margin j (CommonA.match_at hp ha (u.legal hd) f)
  · intro X s m
    refine ⟨?_,appendixB D p g pot hg ha hl X s m⟩
    filter_upwards [(v.single X s m).1.fixed,opened m,self_mem_nhdsWithin] with q j l hq
    exact fixed_margin j (curveB h hp ha hq l.1 l.2.1 l.2.2 _ _ _)
  · intro R i j s hr c
    refine ⟨?_,appendixC D p g pot hg ha hl R i j s hr c⟩
    filter_upwards [(v.squeezed R i j s hr c).1.fixed,self_mem_nhdsWithin,
      c.scale.eventually (lt_mem_nhds hr),c.swap.scale.eventually (lt_mem_nhds hr)] with q a hq hi hj
    exact fixed_margin a (curveC h hp ha c hq hi hj)

/-- Both prescriptions and all four real orders, including the reading
with the initial boundary taken at finite observation time. -/
theorem results :
    Predictions D p g pot ∧
    (∀ n : ℝ, 0<n → Predictions D (Central.scale p n) g pot) ∧
    (p.m < p.l → ∀ K, Central.route D K → ∀ j, Central.Leading D p K j) := by
  have t (n : ℝ) (hn : 0<n) : Predictions D (Central.scale p n) g pot := by
    apply predictions D _ g pot hg
    · simpa only [Central.scale,dite_eq_left hn] using ha
    · simpa only [Central.scale,dite_eq_left hn] using mul_pos hn hl
  exact ⟨predictions D p g pot hg ha hl,t,fun h K k j =>
    Central.asymptotic D p ha h K j (fun n hn =>
      (t n hn).all.surfaces.layered.orders.general.paths.built.tree.finite K k j)⟩

end MWZ.CommonEnd
