module
public import MWZ.ExchangeArm
public import MWZ.ExchangeBoxWick
public import MWZ.ExchangeReference
/-! Connect both hard endpoints to the unexpanded squeezed Wick integrals.
All entries are normalized only after removing the time window of the
soft mixing vertex. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeArm
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.ExchangeBox
variable {p : Model} {P : Bool → Wave} {v e : ℝ} {i j : Vec}
variable {g : Action.Grad} {pot f u : Wave}

def wickT (p : Model) (B : ℂ) (i j : Vec) (z : Option Bool) (a : Bool) (t : Times 1) :=
  Attach.extract p (fun k => rawT p B i j (ray k) true z ![a] t)
    (fun _ => Split.direct p i j true z ![a] t * Attach.initial p a (t 0))

def wickU (p : Model) (B : ℂ) (i j : Vec) (z a : Bool) (t : Times 2) (k : ℝ) :=
  ∑ b : Bool, Attach.extract p (fun q => rawU p B i j (ray q) true z ![a,b] t)
    (fun _ => Split.mixed p i j true z ![a,b] t * Attach.initial p a (t 0)) k

section
variable (h : EOM p g pot f u) (hp : Physical p P)
include h hp
theorem t_eq (i j : Vec) (z : Option Bool) (a : Bool) (t : Times 1)
    (ht : t 0<0) {k : ℝ} (hk : 0<k) :
    wickT p (f 0) i j z a t k = Split.direct p i j true z ![a] t * centered p a (t 0) k := by
  apply peel_eq hp ht hk a
  exact reduceT h (by rwa [radial hk]) true i z ![a] t

theorem u_eq (i : Vec) (hj : 0 < mag j) (z a : Bool) (t : Times 2)
    (ht : t 0<0) {k : ℝ} (hk : 0<k) :
    wickU p (f 0) i j z a t k = mixing p i j z a t * centered p a (t 0) k := by
  rw [wickU,mixing,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  apply peel_eq hp ht hk a
  exact reduceU h (by rwa [radial hk]) hj true i z ![a,b] t
end

def AllEnds (p : Model) (B : ℂ) : Prop :=
  ∀ i j, 0<mag i → 0<mag j → ∀ v e : ℝ, v^2=p.m^2 → 0<e →
    (∀ b, ExchangeDirect.Measured p b v (ExchangeDirect.two p b (mag i) (mag j) e)) ∧
    (∀ a t, t 0<0 → ∀ k : ℝ, 0<k →
      wickT p B i j none a t k = Split.direct p i j true none ![a] t * centered p a (t 0) k) ∧
    (∀ z a, AtEnds e v (wickT p B i j (some z) a)
      (fun t => derivative p i j z a t * Attach.wave p v (t 0))) ∧
    (∀ z a, AtEnds e v (wickU p B i j z a)
      (fun t => mixing p i j z a t * Attach.wave p v (t 0)))

theorem all_ends (h : EOM p g pot f u) (hl : 0<p.l) (ha : p.α ≠ 0) : AllEnds p (f 0) := by
  obtain ⟨P,hp⟩ := External.produce p hl
  intro i j hi hj v e hv he
  have r := both hp ha hi hj hv he
  refine ⟨fun a => ExchangeDirect.directC hp ha hv a he,
    fun a t ht k hk => t_eq h hp i j none a t ht hk,fun z a => ?_,fun z a => ?_⟩
  · apply atEnds_congr (r z a).1
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact fun t ht => t_eq h hp i j (some z) a t (ht 0) hk
  · apply atEnds_congr (r z a).2
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact fun t ht => u_eq h hp i hj z a t (ht 0) hk
end MWZ.ExchangeArm
