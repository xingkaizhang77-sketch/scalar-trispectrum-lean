module
public import MWZ.SyncedPastBC
/-! Exact correspondence with finite ordered path integrals. The
innermost source, its parent and the outer integration use one window w.
No infinite-endpoint identification is used here. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.SyncedPast
open MWZ.Window MWZ.Spectrum MWZ.External MWZ.ExchangeCharged MWZ.BDOrderBC MWZ.LogPlane
variable {a : Bool} {F G : Hol} {r s b : ℝ}
set_option maxHeartbeats 900000

section
variable {p : Model} {P : Bool → Wave} {K : Mom} {q k t : ℝ} {w : Cutoffs}
  (hw : w.a<w.b) (ht : t∈Icc w.a w.b) (θ : ℝ)

include hw
theorem drawn_eq {H : ℝ → Family} (h : Tracks a r (H w.b) F) :
    drawn a H θ (w.a,w.b) =
      ∫ x, (sloped w θ).jac a x * vol (H w.b θ w.a) ((sloped w θ).z a x) ∂window w :=
  contour_curve hw θ a (h.diff θ _)

include ht
theorem leaf_eq (p : Model) (hk : 0<k) (u a : Bool) :
    line p k u a w.b θ w.a ((sloped w θ).z a t) =
      if u then conj (pref p * BDOrderBC.insert p k (!a) (BDOrderBC.soft p k) θ t w)
      else pref p * BDOrderBC.insert p k a (BDOrderBC.soft p k) θ t w := by
  have j (d : Bool) : ordered p k d (BDOrderBC.soft p k) θ w.a w.b ((sloped w θ).z d t) =
      BDOrderBC.insert p k d (BDOrderBC.soft p k) θ t w :=
    ordered_exact p hk d (fun e => (soft_lift p e hk).grade.diff) hw ht θ
  have c : conj ((sloped w θ).z a t) = (sloped w θ).z (!a) t := by
    cases a <;> simp [sloped,Sector.ray,dir,LogPlane.edge]
  simp only [line, CommonA.directLine,c,j]

theorem current_eq (hp : Physical p P) (ha : p.α ≠ 0) (l : OpenLegs K q) (hq : 0<q)
    (o : Option Bool) (a : Bool) :
    current p K q o a w.b θ w.a ((sloped w θ).z a t) =
      connected p K o a ((sloped w θ).z a t)
        (BDOrderBC.insert p (ExchangeCharged.diagonal K q o) a
          (fun d => drive p K q o w.b d θ w.a) θ t w)
        (subtractLine p q ((sloped w θ).z a t)
          (pref p * BDOrderBC.insert p q a (BDOrderBC.soft p q) θ t w)) := by
  rw [current,ordered_exact p (l.d o) a (fun d => (driving hp ha l o w.b d).diff θ w.a) hw ht θ,
    center, leaf_eq hw ht θ p hq false]
  rfl

theorem drive_eq (p : Model) (l : OpenLegs K q) (o d : Bool) :
    drive p K q (some o) w.b d θ w.a ((sloped w θ).z d t) =
      extend (vel (Dyson.leg (currentT K (some o)) d).v) ((sloped w θ).z d t) *
        conj (pref p * BDOrderBC.insert p (mag (K 1)) (!d) (BDOrderBC.soft p (mag (K 1))) θ t w) := by
  simp only [drive,Option.isSome_some,ite_true,leaf_eq hw ht θ p l.m true]
end

structure Windows : Prop where
  outer : ∀ {w : Cutoffs}, w.a<w.b → ∀ θ {a : Bool} {r : ℝ} {F : Hol} {H : ℝ → Family},
    Tracks a r (H w.b) F → drawn a H θ (w.a,w.b) =
      ∫ x, (sloped w θ).jac a x * vol (H w.b θ w.a) ((sloped w θ).z a x) ∂window w
  arm : ∀ {w : Cutoffs} {t : ℝ}, w.a<w.b → t∈Icc w.a w.b →
    ∀ θ (p : Model) {k : ℝ}, 0<k → ∀ u a,
    line p k u a w.b θ w.a ((sloped w θ).z a t) =
      if u then conj (pref p * BDOrderBC.insert p k (!a) (BDOrderBC.soft p k) θ t w)
      else pref p * BDOrderBC.insert p k a (BDOrderBC.soft p k) θ t w
  charged : ∀ {w : Cutoffs} {t : ℝ}, w.a<w.b → t∈Icc w.a w.b →
    ∀ θ {p : Model} {P : Bool → Wave} {K : Mom} {q : ℝ},
    Physical p P → p.α ≠ 0 → OpenLegs K q → 0<q → ∀ o a,
    current p K q o a w.b θ w.a ((sloped w θ).z a t) =
      connected p K o a ((sloped w θ).z a t)
        (BDOrderBC.insert p (ExchangeCharged.diagonal K q o) a
          (fun d => drive p K q o w.b d θ w.a) θ t w)
        (subtractLine p q ((sloped w θ).z a t)
          (pref p * BDOrderBC.insert p q a (BDOrderBC.soft p q) θ t w))
  source : ∀ {w : Cutoffs} {t : ℝ}, w.a<w.b → t∈Icc w.a w.b →
    ∀ θ (p : Model) {K : Mom} {q : ℝ}, OpenLegs K q → ∀ o d,
    drive p K q (some o) w.b d θ w.a ((sloped w θ).z d t) =
      extend (vel (Dyson.leg (currentT K (some o)) d).v) ((sloped w θ).z d t) *
        conj (pref p * BDOrderBC.insert p (mag (K 1)) (!d) (BDOrderBC.soft p (mag (K 1))) θ t w)

theorem windows : Windows := by
  constructor
  · intros; apply drawn_eq <;> assumption
  · intros; apply leaf_eq <;> assumption
  · intro w t h y θ p P K q m n l k o a
    exact current_eq h y θ m n l k o a
  · intros; apply drive_eq <;> assumption

end MWZ.SyncedPast
