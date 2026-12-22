module
public import MWZ.ExchangeBoxBranches
public import MWZ.ExchangeDirect

/-! The full-time estimates for b, c and e use the Wick entries themselves.
The outer-leaf SK sum is inside the hard time integral in every case. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach Clock.Bulk.SoftRetarded
open MWZ.Boxes (bTerm cPath cTerm eTerm second peeled)
variable {p : Model} {P : Bool → Wave} {K : Mom} {i j k e v : ℝ}
variable {g : Action.Grad} {pot f u : Wave} {n : ℕ}

lemma atEnds_congr {F G : Times n → Wave} {J : Times n → ℂ} (h : AtEnds e v F J)
    (eq : ∀ᶠ q in pos0, ∀ t, Tilt.neg t → G t q = F t q) : AtEnds e v G J := by
  have w : ∀ᶠ q in pos0, TimeLimit e (fun t => G t q) ∧ frontier e G q = frontier e F q := by
    filter_upwards [eq,h.1] with q a z
    have l : Spectrum.weighted e (fun t => G t q) =ᵐ[Window.base Tilt.allTime n]
        Spectrum.weighted e (fun t => F t q) := by
      filter_upwards [Tilt.support n] with t ht
      exact congrArg (fun x => Clock.InIn.damping e ‖t‖*x) (a t ht)
    exact ⟨complete (z.1.congr l.symm),integral_congr_ae l⟩
  refine ⟨w.mono (fun _ a => a.1),h.2.1,h.2.2.congr' ?_⟩
  have d : Tendsto (fun s => Triad.dilation v*s) pos0 pos0 := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto :
        Tendsto (fun k : ℝ => Triad.dilation v*k) pos0 (𝓝 (Triad.dilation v*0)))
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact mul_pos (Real.exp_pos _) (mem_Ioi.mp hk)
  filter_upwards [w,d.eventually w] with q a b
  simp only [Triad.sample,a.2,b.2]

lemma peel_eq (hp : Physical p P) {t q : ℝ} (ht : t<0) (hq : 0<q) (b : Bool)
    (A : ℂ) (W : Attach.Family) (eq : ∀ w, W q w = A * endline p b t q w) :
    Attach.extract p W (fun _ => A * Attach.initial p b t) q = A * centered p b t q := by
  have := path_limit.neBot
  have z := ((Attach.ends hp ht hq b).const_mul A).congr (fun u => (eq u).symm)
  rw [Attach.extract,z.limUnder_eq]
  simp only [Attach.initial,centered,Triad.physical,
    show endline p b t q = (fun w => lineAt w p (ray q) false b t) from rfl]
  ring

def groupB (p : Model) (B : ℂ) (K : Mom) (z : Option Bool) (a : Bool) (t : Times 2) (q : ℝ) :=
  ∑ b : Bool, bTerm p B K z ![b,a] t q
def groupE (p : Model) (B : ℂ) (K : Mom) (s d a : Bool) (t : Times 2) (q : ℝ) :=
  ∑ b : Bool, eTerm p B K s d ![a,b] t q
def groupL (p : Model) (B : ℂ) (K : Mom) (d a b : Bool) (t : Times 3) (q : ℝ) :=
  ∑ c : Bool, cPath p B K d ![a,b,c] t q
def groupR (p : Model) (B : ℂ) (K : Mom) (d a b : Bool) (t : Times 3) (q : ℝ) :=
  ∑ c : Bool, second p B K d ![a,b,c] t q

section
variable (h : EOM p g pot f u) (hp : Physical p P) (sh : Shape K i j k)
include h hp sh

lemma left_exact (d : Bool) (a : Signs 3) (t : Times 3) (ht : Tilt.neg t) {q : ℝ} (hq : 0<q) :
    cPath p (f 0) K d a t q = leftC p K true d a t * centered p (a 1) (t 1) q := by
  apply peel_eq hp (ht 1) hq (a 1) (leftC p K true d a t)
  exact Attach.single h (K := Attach.route K q) (pair (K := K) sh) (hard1 (K := K) sh)
    (by change 0<mag (ray q); rwa [radial hq]) d a t

set_option maxHeartbeats 650000 in
lemma right_exact (d : Bool) (a : Signs 3) (t : Times 3) (ht : Tilt.neg t) {q : ℝ}
    (hq : 0<q) (hi : 0<mag (K 0+ray q)) :
    second p (f 0) K d a t q =
      rightC p (Attach.route K q) true d a t * centered p (a 0) (t 0) q := by
  have := path_limit.neBot
  have s := ((ends hp (ht 1) hq (a 1)).const_mul (leftC p K true d a t)).add
    ((ends hp (ht 0) hq (a 0)).const_mul (rightC p (Attach.route K q) true d a t))
  have w : Tendsto (rawC p (f 0) (Attach.route K q) true d a t) endFilter _ :=
    s.congr fun y => (reduceC h (k := Attach.route K q)
      (by change 0<mag (ray q);rwa [radial hq]) true d (pair (K := K) sh) (hard1 (K := K) sh) hi a t y).symm
  rw [Boxes.second,left_exact h hp sh d a t ht hq,cTerm,peeled,Attach.extract,w.limUnder_eq]
  simp only [centered,Triad.physical,Attach.initial,Attach.background,
    show endline p (a 1) (t 1) q = (fun y => lineAt y p (ray q) false (a 1) (t 1)) from rfl,
    show endline p (a 0) (t 0) q = (fun y => lineAt y p (ray q) false (a 0) (t 0)) from rfl]
  ring

variable (ha : p.α ≠ 0) (hv : v^2=p.m^2) (he : 0<e)
include ha hv he

theorem wickB (z : Option Bool) (a : Bool) :
    AtEnds e v (groupB p (f 0) K z a)
      (fun t => (∑ b : Bool, HB p K true z ![b,a] t) * Attach.wave p v (t 1)) := by
  apply atEnds_congr (charged_ends hp ha hv he sh z a)
  filter_upwards [self_mem_nhdsWithin] with q hq
  intro t ht
  rw [groupB,chargedF,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  apply peel_eq hp (ht 1) hq a (HB p K true z ![b,a] t)
  exact reduceB h (k := Attach.route K q)
    (by change 0<mag (ray q);rwa [radial (mem_Ioi.mp hq)]) true (pair (K := K) sh) z ![b,a] t

theorem wickE (s d a : Bool) :
    AtEnds e v (groupE p (f 0) K s d a)
      (fun t => (∑ b : Bool, HE p K true s d ![a,b] t) * Attach.wave p v (t 0)) := by
  apply atEnds_congr (neutral_ends hp ha hv he sh s d a)
  filter_upwards [self_mem_nhdsWithin] with q hq
  intro t ht
  rw [groupE,neutralF,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  apply peel_eq hp (ht 0) hq a (HE p K true s d ![a,b] t)
  exact reduceE h (k := Attach.route K q)
    (by change 0<mag (ray q);rwa [radial (mem_Ioi.mp hq)]) true (hard2 (K := K) sh) s d ![a,b] t

theorem wickL (d a b : Bool) :
    AtEnds e v (groupL p (f 0) K d a b)
      (fun t => (∑ c : Bool, leftC p K true d ![a,b,c] t) * Attach.wave p v (t 1)) := by
  apply atEnds_congr (path_ends hp ha hv he sh d a b)
  filter_upwards [self_mem_nhdsWithin] with q hq
  intro t ht
  rw [groupL,pathF,Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => left_exact h hp sh d ![a,b,c] t ht hq

theorem wickR (d a b : Bool) :
    AtEnds e v (groupR p (f 0) K d a b)
      (fun t => (∑ c : Bool, rightC p (Attach.route K 0) true d ![a,b,c] t) *
        Attach.wave p v (t 0)) := by
  apply atEnds_congr (other_ends hp ha hv he sh d a b)
  filter_upwards [self_mem_nhdsWithin,(shifted (K 0)).eventually
    (lt_mem_nhds (hard0 sh))] with q hq hi
  intro t ht
  rw [groupR,otherF,Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => right_exact h hp sh d ![a,b,c] t ht hq hi
end

def AllEnds (p : Model) (B : ℂ) : Prop :=
  ∀ (K : Mom) (i j k : ℝ), Shape K i j k → ∀ (v e : ℝ), v^2=p.m^2 → 0<e →
    (∀ a, ExchangeDirect.Measured p a v (ExchangeDirect.three p a i j k e)) ∧
    (∀ z a, AtEnds e v (groupB p B K z a)
      (fun t => (∑ b : Bool, HB p K true z ![b,a] t) * Attach.wave p v (t 1))) ∧
    (∀ s d a, AtEnds e v (groupE p B K s d a)
      (fun t => (∑ b : Bool, HE p K true s d ![a,b] t) * Attach.wave p v (t 0))) ∧
    (∀ d a b, AtEnds e v (groupL p B K d a b)
      (fun t => (∑ c : Bool, leftC p K true d ![a,b,c] t) * Attach.wave p v (t 1)) ∧
      AtEnds e v (groupR p B K d a b)
      (fun t => (∑ c : Bool, rightC p (Attach.route K 0) true d ![a,b,c] t) *
        Attach.wave p v (t 0)))

theorem all_ends (h : EOM p g pot f u) (hl : 0<p.l) (ha : p.α ≠ 0) : AllEnds p (f 0) := by
  obtain ⟨P,hp⟩ := External.produce p hl
  intro K i j k sh v e hv he
  exact ⟨fun a => ExchangeDirect.directB hp ha hv a he,wickB h hp sh ha hv he,
    wickE h hp sh ha hv he,fun d a b => ⟨wickL h hp sh ha hv he d a b,wickR h hp sh ha hv he d a b⟩⟩

end MWZ.ExchangeBox
