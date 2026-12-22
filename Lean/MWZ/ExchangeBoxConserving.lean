module
public import MWZ.ExchangeBoxPath
public import MWZ.CentralSignals
public import MWZ.ExchangeBoxAverage

/-! At positive damping the momentum-conserving paths and the closed
triangle give identical signed coefficients for b, c and e.
The outer-leaf SK sum is inside the hard time integral in every case. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach Clock.Bulk.SoftRetarded
open MWZ.Boxes (bTerm cPath cTerm eTerm second peeled)
variable {p : Model} {P : Bool → Wave} {K : Mom} {i j k e v : ℝ}
variable {g : Action.Grad} {pot f u : Wave} {n : ℕ}

section
variable (h : EOM p g pot f u) (hp : Physical p P)
include h hp
variable (hi₀ : 0<mag (K 0+K 1)) (hi₁ : 0<mag (K 1))
include hi₀ hi₁

lemma left_at (d : Bool) (a : Signs 3) (t : Times 3) (ht : Tilt.neg t) {q : ℝ} (hq : 0<q) :
    cPath p (f 0) K d a t q = leftC p K true d a t * centered p (a 1) (t 1) q := by
  apply peel_eq hp (ht 1) hq (a 1) (leftC p K true d a t)
  exact Attach.single h (K := Attach.route K q) hi₀ hi₁
    (by change 0<mag (ray q); rwa [radial hq]) d a t

set_option maxHeartbeats 650000 in
lemma right_at (d : Bool) (a : Signs 3) (t : Times 3) (ht : Tilt.neg t) {q : ℝ}
    (hq : 0<q) (hi : 0<mag (K 0+ray q)) :
    second p (f 0) K d a t q =
      rightC p (Attach.route K q) true d a t * centered p (a 0) (t 0) q := by
  have := path_limit.neBot
  have s := ((ends hp (ht 1) hq (a 1)).const_mul (leftC p K true d a t)).add
    ((ends hp (ht 0) hq (a 0)).const_mul (rightC p (Attach.route K q) true d a t))
  have w : Tendsto (rawC p (f 0) (Attach.route K q) true d a t) endFilter _ :=
    s.congr fun y => (reduceC h (k := Attach.route K q)
      (by change 0<mag (ray q);rwa [radial hq]) true d hi₀ hi₁ hi a t y).symm
  rw [Boxes.second,left_at h hp hi₀ hi₁ d a t ht hq,cTerm,peeled,Attach.extract,w.limUnder_eq]
  simp only [centered,Triad.physical,Attach.initial,Attach.background,
    show endline p (a 1) (t 1) q = (fun y => lineAt y p (ray q) false (a 1) (t 1)) from rfl,
    show endline p (a 0) (t 0) q = (fun y => lineAt y p (ray q) false (a 0) (t 0)) from rfl]
  ring

end

section
variable (h : EOM p g pot f u) (hp : Physical p P) (sh : Shape K i j k)
variable {X : ℝ → Mom} (y : Tendsto X pos0 (𝓝 K))
include h hp sh y
variable (ha : p.α ≠ 0) (hv : v^2=p.m^2) (he : 0<e)
include ha hv he

theorem moving_wickB (z : Option Bool) (a : Bool) :
    AtEnds e v (fun t q => groupB p (f 0) (X q) z a t q)
      (fun t => (∑ b : Bool, HB p K true z ![b,a] t) * Attach.wave p v (t 1)) := by
  apply atEnds_congr (charged_move_ends hp ha hv he sh y z a)
  obtain ⟨_,_,r⟩ := controls sh y
  filter_upwards [self_mem_nhdsWithin,r] with q hq W
  intro t ht
  rw [groupB,chargedF,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  apply peel_eq hp (ht 1) hq a (HB p (X q) true z ![b,a] t)
  exact reduceB h (k := Attach.route (X q) q)
    (by change 0<mag (ray q);rwa [radial (mem_Ioi.mp hq)]) true W.link z ![b,a] t

theorem moving_wickE (s d a : Bool) :
    AtEnds e v (fun t q => groupE p (f 0) (X q) s d a t q)
      (fun t => (∑ b : Bool, HE p K true s d ![a,b] t) * Attach.wave p v (t 0)) := by
  apply atEnds_congr (neutral_move_ends hp ha hv he sh y s d a)
  obtain ⟨_,_,r⟩ := controls sh y
  filter_upwards [self_mem_nhdsWithin,r] with q hq W
  intro t ht
  rw [groupE,neutralF,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  apply peel_eq hp (ht 0) hq a (HE p (X q) true s d ![a,b] t)
  exact reduceE h (k := Attach.route (X q) q)
    (by change 0<mag (ray q);rwa [radial (mem_Ioi.mp hq)]) true (W.lo.trans_le W.z.1) s d ![a,b] t

theorem moving_wickL (d a b : Bool) :
    AtEnds e v (fun t q => groupL p (f 0) (X q) d a b t q)
      (fun t => (∑ c : Bool, leftC p K true d ![a,b,c] t) * Attach.wave p v (t 1)) := by
  apply atEnds_congr (path_move_ends hp ha hv he sh y d a b)
  obtain ⟨_,_,r⟩ := controls sh y
  filter_upwards [self_mem_nhdsWithin,r] with q hq W
  intro t ht
  rw [groupL,pathF,Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => left_at h hp W.link (W.lo.trans_le W.y.1) d ![a,b,c] t ht hq

theorem moving_wickR (d a b : Bool) :
    AtEnds e v (fun t q => groupR p (f 0) (X q) d a b t q)
      (fun t => (∑ c : Bool, rightC p (Attach.route K 0) true d ![a,b,c] t) *
        Attach.wave p v (t 0)) := by
  apply atEnds_congr (other_move_ends hp ha hv he sh y d a b)
  obtain ⟨_,_,r⟩ := controls sh y
  filter_upwards [self_mem_nhdsWithin,r] with q hq W
  intro t ht
  rw [groupR,otherF,Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => right_at h hp W.link (W.lo.trans_le W.y.1) d ![a,b,c] t ht hq W.moved
end

def MovingEnds (p : Model) (B : ℂ) (X : ℝ → Mom) (K : Mom) : Prop :=
  ∀ (v e : ℝ), v^2=p.m^2 → 0<e →
    (∀ z a, Stable e v (fun t q => groupB p B (X q) z a t q) (groupB p B K z a)
      (fun t => (∑ b : Bool, HB p K true z ![b,a] t) * Attach.wave p v (t 1))) ∧
    (∀ s d a, Stable e v (fun t q => groupE p B (X q) s d a t q) (groupE p B K s d a)
      (fun t => (∑ b : Bool, HE p K true s d ![a,b] t) * Attach.wave p v (t 0))) ∧
    (∀ d a b, Stable e v (fun t q => groupL p B (X q) d a b t q) (groupL p B K d a b)
      (fun t => (∑ c : Bool, leftC p K true d ![a,b,c] t) * Attach.wave p v (t 1)) ∧
      Stable e v (fun t q => groupR p B (X q) d a b t q) (groupR p B K d a b)
      (fun t => (∑ c : Bool, rightC p (Attach.route K 0) true d ![a,b,c] t) *
        Attach.wave p v (t 0)))

theorem moving_ends (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0)
    (sh : Shape K i j k) {X : ℝ → Mom} (y : Tendsto X pos0 (𝓝 K)) :
    MovingEnds p (f 0) X K := by
  intro v e hv he
  exact ⟨fun z a => stable he 0 (moving_wickB h hp sh y ha hv he z a) (wickB h hp sh ha hv he z a),
    fun s d a => stable he 0 (moving_wickE h hp sh y ha hv he s d a) (wickE h hp sh ha hv he s d a),
    fun d a b => ⟨stable he 0 (moving_wickL h hp sh y ha hv he d a b) (wickL h hp sh ha hv he d a b),
      stable he 0 (moving_wickR h hp sh y ha hv he d a b) (wickR h hp sh ha hv he d a b)⟩⟩

def Conserving (D : Central.Data) (p : Model) (B : ℂ) : Prop :=
  ∀ K, Central.route D K → (∃ X, PhysicalPath X K) ∧
    ∀ X, PhysicalPath X K →
      MovingEnds p B X K ∧
      MovingEnds p B (fun q => cycle (X q)) (cycle K) ∧
      MovingEnds p B (fun q => cycle (cycle (X q))) (cycle (cycle K))

theorem conserving (D : Central.Data) (h : EOM p g pot f u) (hl : 0<p.l) (ha : p.α ≠ 0) :
    Conserving D p (f 0) := by
  obtain ⟨P,hp⟩ := External.produce p hl
  intro K H
  refine ⟨⟨_,exists_path H.2⟩,?_⟩
  intro X y
  exact ⟨moving_ends h hp ha H.1.R y.1, moving_ends h hp ha H.1.T y.rotate.1,
    moving_ends h hp ha H.1.U y.rotate.rotate.1⟩

end MWZ.ExchangeBox
