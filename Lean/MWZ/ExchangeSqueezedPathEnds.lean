module
public import MWZ.ExchangeSqueezedPathEnvelope

/-! The Wick inputs here use the actual three momenta at each k>0,
before extracting either sign of the harmonic. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeSqueezed
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.ExchangeBox MWZ.ExchangeArm

def physicalT (p : Model) (B : ℂ) (i j s : ℝ → Vec) (z : Option Bool) (a : Bool) (t : Times 1) :=
  Attach.extract p (fun k => rawT p B (i k) (j k) (s k) true z ![a] t)
    (fun k => Split.direct p (i k) (j k) true z ![a] t * Attach.initial p a (t 0))

def physicalU (p : Model) (B : ℂ) (i j s : ℝ → Vec) (z a : Bool) (t : Times 2) (k : ℝ) :=
  ∑ b : Bool, Attach.extract p (fun q => rawU p B (i q) (j q) (s q) true z ![a,b] t)
    (fun q => Split.mixed p (i q) (j q) true z ![a,b] t * Attach.initial p a (t 0)) k

variable {p : Model} {P : Bool → Wave} {g : Action.Grad} {pot f w : Wave}
    {R e μ : ℝ} {i j s : ℝ → Vec} {u v : Vec}
    (h : EOM p g pot f w) (hp : Physical p P) (ha : p.α ≠ 0) (hR : 0<R)
    (c : Moving R i j s) (hu : mag u=R) (hv : mag v=R) (hz : u+v=0)
    (hμ : μ^2=p.m^2) (he : 0<e)

lemma radial_line (p : Model) (a : Bool) (t : ℝ) {k : ℝ} (hk : 0<k)
    {z : Vec} (r : mag z = k) (w : Cutoffs) :
    lineAt w p z false a t = Attach.endline p a t k w := by
  simp only [Attach.endline,lineAt,rawIntegral,rawVertex,Window.external,prop,r,radial hk]

include h c in
theorem physicalT_eq (z : Option Bool) (a : Bool) (t : Times 1) {k : ℝ} (hk : 0<k) :
    physicalT p (f 0) i j s z a t k = wickT p (f 0) (i k) (j k) z a t k := by
  have r := c.radial k hk
  have d : rawT p (f 0) (i k) (j k) (s k) true z ![a] t =
      rawT p (f 0) (i k) (j k) (ray k) true z ![a] t := by
    funext w
    rw [reduceT h (hk.trans_eq r.symm),reduceT h (hk.trans_eq (radial hk).symm)]
    exact congrArg (_ * ·) (radial_line p a (t 0) hk r w)
  simp only [physicalT,wickT,Attach.extract,d]

include h c in
theorem physicalU_eq (z a : Bool) (t : Times 2) {k : ℝ} (hk : 0<k) (hj : 0<mag (j k)) :
    physicalU p (f 0) i j s z a t k = wickU p (f 0) (i k) (j k) z a t k := by
  have r := c.radial k hk
  have d (b : Bool) : rawU p (f 0) (i k) (j k) (s k) true z ![a,b] t =
      rawU p (f 0) (i k) (j k) (ray k) true z ![a,b] t := by
    funext w
    rw [reduceU h (hk.trans_eq r.symm) hj,reduceU h (hk.trans_eq (radial hk).symm) hj]
    exact congrArg (_ * ·) (radial_line p a (t 0) hk r w)
  simp only [physicalU,wickU,Attach.extract,d]

include h hp ha hR c hu hv hμ he
include hz in
theorem endsT (z a : Bool) :
    AtEnds e μ (physicalT p (f 0) i j s (some z) a)
      (fun t => derivative p u v z a t * Attach.wave p μ (t 0)) := by
  have f := direct_stable p hR c hu hv hz (some z)
  have D : AtEnds e μ (fun t k => derivative p (i k) (j k) z a t * centered p a (t 0) k)
      (fun t => derivative p u v z a t * Attach.wave p μ (t 0)) := by
    apply integrate_first he (derivative_moving hp ha hR c z a)
    · obtain ⟨_,_,_,r⟩ := soft hp ha a (0 : Fin 1)
      filter_upwards [r] with k m
      exact fun x => (Split.direct_reg x p (i k) (j k) true (some z) ![a]).mul (m.1 x)
    · intro t ht
      apply identify (B := derivative p u v z a t * Attach.wave p (-μ) (t 0))
        (show μ ≠ 0 by
          have m : 0<p.m := Action.mu_pos p.principal
          intro h;rw [h] at hμ;nlinarith)
      exact Attach.residual hp ha hμ (ht 0) (f.point ![a] t ht) a
  apply atEnds_congr D
  filter_upwards [self_mem_nhdsWithin] with k hk
  intro t ht
  rw [physicalT_eq h c _ _ _ hk]
  exact t_eq h hp (i k) (j k) (some z) a t (ht 0) hk

theorem endsU (z a : Bool) :
    AtEnds e μ (physicalU p (f 0) i j s z a)
      (fun t => mixing p u v z a t * Attach.wave p μ (t 0)) := by
  have f := mixed_stable p hR c hu hv z
  have jpos := c.swap.scale.eventually (lt_mem_nhds hR)
  have d : AtEnds e μ (fun t k => mixing p (i k) (j k) z a t * centered p a (t 0) k)
      (fun t => mixing p u v z a t * Attach.wave p μ (t 0)) := by
    refine finish_path hp ha hμ he a 0
      (fun b t k => Split.mixed p (i k) (j k) true z ![a,b] t)
      (fun b t => Split.mixed p u v true z ![a,b] t) ?_
      (fun b t ht => f.point ![a,b] t ht) (mixing_moving hp ha hR c z a)
    filter_upwards [jpos] with k hj
    exact fun b x => Split.mix_reg x p (i k) (j k) hj true z ![a,b]
  apply atEnds_congr d
  filter_upwards [self_mem_nhdsWithin,jpos] with k hk hj
  intro t ht
  rw [physicalU_eq h c _ _ _ hk hj]
  exact u_eq h hp (i k) hj z a t (ht 0) hk

omit h hp ha hR c hu hv hμ he

def AllMovingEnds (p : Model) (B : ℂ) : Prop :=
  ∀ R, 0<R → ∀ i j s, Moving R i j s → ∀ u v, mag u = R → mag v = R → u+v=0 →
  ∀ μ e, μ^2=p.m^2 → 0<e →
    (∀ z a, AtEnds e μ (physicalT p B i j s (some z) a)
      (fun t => derivative p u v z a t * Attach.wave p μ (t 0))) ∧
    (∀ z a, AtEnds e μ (physicalU p B i j s z a)
      (fun t => mixing p u v z a t * Attach.wave p μ (t 0))) ∧
    (∀ z a, AtEnds e μ (physicalU p B j i s z a)
      (fun t => mixing p v u z a t * Attach.wave p μ (t 0)))

theorem all_moving_ends (h : EOM p g pot f w) (hl : 0<p.l) (ha : p.α ≠ 0) :
    AllMovingEnds p (f 0) := by
  obtain ⟨P,hp⟩ := External.produce p hl
  intro R hR i j s c u v hu hv hz μ e hμ he
  exact ⟨endsT h hp ha hR c hu hv hz hμ he, endsU h hp ha hR c hu hv hμ he,
    endsU h hp ha hR c.swap hv hu hμ he⟩

end MWZ.ExchangeSqueezed
