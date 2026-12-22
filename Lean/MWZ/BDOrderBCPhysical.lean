module
public import MWZ.BDOrderBCDirect
/-! Two- and three-hard-leg observables on opposite tilted contours.
This theorem uses the layered prescription. Internal lines use their
own common SK endpoint, and their limits are taken before integration
over the remaining time. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External SoftRetarded MWZ.ExchangeSurface MWZ.ExchangeBox
open MWZ.ExchangeCharged MWZ.ExchangeSqueezed MWZ.ExchangeGradient
open MWZ.Attach (cycle)
variable {p : Model} {P : Bool → Wave} {q R h t : ℝ} {K : Mom} {d : Vec}
  {g : Action.Grad} {pot f U : Wave}
  {X : ℝ → Mom} {s u i j : ℝ → Vec} {D : Central.Data}

def reversedSource (p : Model) (h t : ℝ) (d : Vec) (a : Bool) :=
  ∀ᶠ θ in pos0, ∀ x<0,
    let z := pt a (Real.log (-x)) θ
    Tendsto (fun w => extend (vel (Dyson.leg t a).v) z *
      conj (pref p * insert p (mag d) (!a) (soft p (mag d)) θ x w))
      endFilter (𝓝 (extend (ExchangeCharged.source p true h t d a) z))

def side (K : Mom) (o : Option Bool) := K (if o.getD true then 2 else 0)

structure ByCurrent (p : Model) (B : ℂ) (K : Mom) (q : ℝ) (o : Option Bool) (a : Bool) : Prop where
  charged : let k := ExchangeCharged.diagonal K q o
            let t := currentT K o
            let V := ExchangeCharged.source p o.isSome k t (K 1)
            Line p k a (fun b => extend (V b)) 1 (hard p k a V) (max 0 (k+-t))
  real : ∀ e x, x<0 → Orders.Proven (Orders.B.sourceCut p B K q o a e x)
    (Orders.B.kernel p K q o a e x)
  tilted : ∀ᶠ θ in pos0, ∀ t<0, Tendsto (insertCurrent p K q o a θ t) endFilter
    (𝓝 (extend (Orders.B.kernel p K q o a 0) (pt a (Real.log (-t)) θ)))
  ibp : let k := ExchangeCharged.diagonal K q o
        Reduction p a (side K o) q k (fun t => Triad.centered p a t q)
          (hard p k a (ExchangeCharged.source p o.isSome k (currentT K o) (K 1)))

structure Placed (p : Model) (B : ℂ) (K : Mom) (q : ℝ) : Prop where
  currents : ∀ o a, ByCurrent p B K q o a
  neutral : ∀ a, Attached p (mag (K 2)) q a (lightE p a K) (wickE p B K a q 0)
  direct : ∀ a, Direct p q a (lightD p a K) (plainD p B K q a)

structure Bis (p : Model) (B : ℂ) (i j u : ℝ → Vec) (q : ℝ) : Prop where
  direct : ∀ a, Direct p q a (lightC p a (i q) (j q)) (plainC p B i j u q a)
  gradient : ∀ a, Direct p q a (lightG p a (i q) (j q)) (original p B i j u a q 0)
  mixed : ∀ a, Attached p (mag (j q)) q a (lightU p a (i q) (j q)) (surfaceU p B i j u a q 0)
  ibp : ∀ a, Reduction p a (i q) q (mag (j q)) (fun t => Triad.centered p a t q)
    (rawLimit p (j q) a)

structure FullLines (p : Model) (P : Bool → Wave) : Prop where
  physical : Physical p P
  first : ∀ {k}, 0<k → ∀ a, Line p k a (soft p k) (pref p) (removed p P a k) 0
  other : ∀ {d : Vec}, 0<mag d → ∀ a,
    Jet a 0 (rawLimit p d a) ∧
    (∀ᶠ θ in pos0, ∀ t<0,
      Tendsto (fun w => conj (pref p * insert p (mag d) (!a) (soft p (mag d)) θ t w))
        endFilter (𝓝 (extend (rawLimit p d a) (pt a (Real.log (-t)) θ)))) ∧
    ∀ t<0, Tendsto (fun w => lineAt w p d true a t) endFilter (𝓝 (rawLimit p d a t))
  nested : ∀ {d : Vec}, 0<mag d → ∀ {t}, 0<t → ∀ h a, reversedSource p h t d a
  centered : ∀ {q}, 0<q → ∀ a, ∀ᶠ θ in pos0, ∀ t<0, Tendsto (softInside p q a θ t)
    endFilter (𝓝 (extend (fun x => Triad.centered p a x q) (pt a (Real.log (-t)) θ)))

theorem full_lines (hp : Physical p P) (ha : p.α≠0) : FullLines p P := by
  refine ⟨hp,fun {_} hk a => soft_line hp ha hk a,fun {_} hd a => hard_layer hp ha hd a,
    ?_,fun {_} hq a => center_limit hp ha hq a⟩
  intro d hd t ht h a
  have v := (light_v a ht).tneg.lift.mul (hard_admits hp ha hd a).lift
  have e : extend (ExchangeCharged.source p true h t d a) =
      fun z => extend (vel (Dyson.leg t a).v) z * extend (rawLimit p d a) z := v.extend_eq
  unfold reversedSource
  rw [e]
  filter_upwards [hard_curve hp ha hd a] with θ b
  exact fun x hx => (b x hx).const_mul _

lemma placed (m : EOM p g pot f U) (hp : Physical p P) (ha : p.α≠0)
    (hq : 0<q) (l : OpenLegs K q) (c : Orders.B.All p (f 0) K q) :
    Placed p (f 0) K q := by
  refine ⟨fun o a => ⟨charged_line hp ha o.isSome a (l.d o) (l.tpos o) l.m (l.ineq o),
    (c.currents o a).1,current_limit hp ha hq l o a,?_⟩,
    attachedE hp ha m l hq,direct_d hp ha hq m l⟩
  exact charged_reduction hp ha hq o.isSome a (l.d o) (l.tpos o) l.m
    (j:=side K o) (l.rpos o) (l.ineq o) (l.out o)

lemma bis (m : EOM p g pot f U) (hp : Physical p P) (ha : p.α≠0)
    (c : Moving R i j u) (hq : 0<q) (hi : 0<mag (i q)) (hj : 0<mag (j q)) :
    Bis p (f 0) i j u q :=
  ⟨direct_t hp ha hq m c hi hj,direct_g hp ha hq m c hi hj,attachedU hp ha m c hq hi hj,
    mixed_reduction hp ha hi hj hq⟩

theorem opened (m : GeneralB.Path D X s) : ∀ᶠ q in pos0,
    OpenLegs (GeneralB.frame X s q) q ∧ OpenLegs (cycle (GeneralB.frame X s q)) q ∧
    OpenLegs (cycle (cycle (GeneralB.frame X s q))) q := by
  apply m.transfer (F:=fun Y q => OpenLegs (Y q) q ∧ OpenLegs (cycle (Y q)) q ∧
    OpenLegs (cycle (cycle (Y q))) q)
  · intro A B q e;rw [e];exact id
  intro K Y k y
  obtain ⟨_,_,_,t⟩ := Clock.Paper.hard_ratios D.hx D.hy D.hz
  have a := D.ax
  have b := D.ay
  have c := D.az
  exact (regular_path k.1.R y (by linarith) (by linarith)).and
    ((regular_path k.1.T y.rotate (by linarith) (by linarith)).and
      (regular_path k.1.U y.rotate.rotate (by linarith) (by linarith)))

structure PhysicalResult (D : Central.Data) (p : Model) (Z : ℝ → Mom)
    (R : ℝ) (i j u : ℝ → Vec) : Prop where
  lines : ∃ P, FullLines p P
  currents : ∀ᶠ q in pos0, Placed p p.BG (Z q) q ∧ Placed p p.BG (cycle (Z q)) q ∧
    Placed p p.BG (cycle (cycle (Z q))) q
  mixed : ∀ᶠ q in pos0, Bis p p.BG i j u q ∧ Bis p p.BG j i u q
  fourth : FourthResult D p Z
  third : ThirdResult p p.BG i j u R

theorem physical (v : General.Inputs D p g pot) (ha : p.α≠0) (hl : 0<p.l)
    (m : GeneralB.Path D X s) (hR : 0<R) (c : ExchangeSqueezed.Moving R i j u) :
    PhysicalResult D p (GeneralB.frame X s) R i j u := by
  obtain ⟨f,U,h,bg,_⟩ := v.built.tree.background
  obtain ⟨P,hp⟩ := External.produce p hl
  refine ⟨⟨P,full_lines hp ha⟩,?_,?_,fourth_result v ha hl m,?_⟩
  · filter_upwards [Orders.B.all v ha hl m,opened m,self_mem_nhdsWithin] with q j b hq
    rw [←bg] at j ⊢
    exact ⟨placed h hp ha hq b.1 j.first,placed h hp ha hq b.2.1 j.second,
      placed h hp ha hq b.2.2 j.third⟩
  · rw [←bg]
    filter_upwards [self_mem_nhdsWithin,c.scale.eventually (lt_mem_nhds hR),
      c.swap.scale.eventually (lt_mem_nhds hR)] with q hq b d
    exact ⟨bis h hp ha c hq b d,bis h hp ha c.swap hq d b⟩
  rw [←bg]
  exact third_result h hp ha hR c

end MWZ.BDOrderBC
