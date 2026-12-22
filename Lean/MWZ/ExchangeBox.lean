module
public import MWZ.ExchangeBoxHard
/-! Appendix B. Integrate at each positive momentum before applying the
two-frequency readout. The soft mixing integral uses its physical time
domain. Hard integration goes to the infinite past at fixed positive
switching and finite closing surface. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.External MWZ.Spectrum MWZ.Triad MWZ.Attach Clock.Bulk.SoftRetarded
open MWZ.Boxes (bTerm cPath cTerm eTerm dTerm second peeled)
variable {p : Model} {K : Mom} {g : Action.Grad} {pot f u : Wave} {P : Bool → Wave}
    {v r y z e x : ℝ}
section
variable (h : EOM p g pot f u) (hp : Physical p P) (ha : p.α ≠ 0) (hv : v^2=p.m^2)
    (sh : Shape K r y z) (he : 0 < e) (hx : 0 < x)
include h hp ha hv sh he hx

theorem direct (a : Signs 1) : Integrated e x v (dTerm p (f 0) K a) := by
  refine transfer he hx (peel hp ha (a 0) 0 (fun _ => Boxes.dHard a) (dHard sh a) ?_)
    (fun t ht => ⟨_,readD h hp ha hv K a t (ht 0)⟩)
  intro t k hk w
  exact reduceD h (k := Attach.route K k) (by change 0<mag (ray k);rwa [radial hk]) true a t w

theorem charged (j : Option Bool) (a : Signs 2) :
    Integrated e x v (bTerm p (f 0) K j a) := by
  have hk := pair sh
  refine transfer he hx (peel hp ha (a 1) 1 (fun _ => Boxes.bHard hk j a) (bHard sh j a) ?_)
    (fun t ht => ⟨_,readB h hp ha hv hk j a t (ht 1)⟩)
  intro t k hl w
  exact reduceB h (k := Attach.route K k) (by change 0<mag (ray k);rwa [radial hl]) true hk j a t w

theorem neutral (s d : Bool) (a : Signs 2) :
    Integrated e x v (eTerm p (f 0) K s d a) := by
  have hk := hard2 sh
  refine transfer he hx (peel hp ha (a 0) 0 (fun _ => Boxes.eHard hk s d a) (eHard sh s d a) ?_)
    (fun t ht => ⟨_,readE h hp ha hv hk s d a t (ht 0)⟩)
  intro t k hl w
  exact reduceE h (k := Attach.route K k) (by change 0<mag (ray k);rwa [radial hl]) true hk s d a t w

theorem first (d : Bool) (a : Signs 3) :
    Integrated e x v (cPath p (f 0) K d a) := by
  have hk := pair sh
  have hj := hard1 sh
  have eq (t : Times 3) (k : ℝ) (hl : 0<k) (w : Cutoffs) :=
    Attach.single h (K := Attach.route K k) hk hj (by change 0<mag (ray k);rwa [radial hl]) d a t w
  refine transfer he hx (peel hp ha (a 1) 1 (fun _ => Boxes.left hk hj d a) (left sh d a) eq) ?_
  intro t ht
  exact ⟨_,simple hp ha hv (ht 1) (a 1) (leftC p K true d a t) (eq t)⟩

set_option maxHeartbeats 600000 in
theorem two (d : Bool) (a : Signs 3) : Integrated e x v (cTerm p (f 0) K d a) := by
  have hk := pair sh
  have hj := hard1 sh
  have hi := hard0 sh
  refine transfer he hx ?_ (fun t ht => ⟨_,readC h hp ha hv hk hj hi d a t ht⟩)
  have := path_limit.neBot
  have A := (fixed (fun _ => Boxes.left hk hj d a) (left (p := p) sh d a)).mul (soft hp ha (a 1) 1)
  have B := (right (p := p) sh d a).mul (soft hp ha (a 0) 0)
  apply (A.add B).congr
  filter_upwards [self_mem_nhdsWithin,(shifted (K 0)).eventually (lt_mem_nhds hi)] with k h₁ h₂
  intro t ht
  have s := ((ends hp (ht 1) (mem_Ioi.mp h₁) (a 1)).const_mul (leftC p K true d a t)).add
    ((ends hp (ht 0) (mem_Ioi.mp h₁) (a 0)).const_mul (rightC p (Attach.route K k) true d a t))
  have w : Tendsto (rawC p (f 0) (Attach.route K k) true d a t) endFilter _ :=
    s.congr fun a' => (reduceC h (k := Attach.route K k)
      (by change 0<mag (ray k);rwa [radial (mem_Ioi.mp h₁)]) true d hk hj h₂ a t a').symm
  rw [cTerm,peeled,Attach.extract,w.limUnder_eq]
  simp only [centered,Triad.physical,Attach.initial,Attach.background,
    show endline p (a 1) (t 1) k = (fun u => lineAt u p (ray k) false (a 1) (t 1)) from rfl,
    show endline p (a 0) (t 0) k = (fun u => lineAt u p (ray k) false (a 0) (t 0)) from rfl]
  ring

theorem second_read (d : Bool) (a : Signs 3) :
    Tendsto (Triad.sample v (before e x (second p (f 0) K d a))) pos0
      (𝓝 (Spectrum.full (otherPath p (f 0) K v d a) e x)) := by
  obtain ⟨fa,ga,ta⟩ := two h hp ha hv sh he hx d a
  obtain ⟨fb,gb,tb⟩ := first h hp ha hv sh he hx d a
  have j : ∀ᶠ k in pos0, before e x (second p (f 0) K d a) k =
      before e x (cTerm p (f 0) K d a) k - before e x (cPath p (f 0) K d a) k := by
    filter_upwards [fa,fb] with k h₁ h₂
    unfold before Spectrum.full
    rw [← integral_sub h₁ h₂]
    exact integral_congr_ae (.of_forall fun _ => mul_sub _ _ _)
  have b : Tendsto (fun k => Triad.dilation v*k) pos0 pos0 := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul continuous_id).continuousAt.tendsto :
        Tendsto (fun k : ℝ => Triad.dilation v*k) pos0 (𝓝 (Triad.dilation v*0)))
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact mul_pos (Real.exp_pos _) (mem_Ioi.mp hk)
  have t := ta.sub tb
  unfold Spectrum.full at t ⊢
  rw [← integral_sub ga gb] at t
  have eq : Spectrum.weighted e (otherPath p (f 0) K v d a) =
      Spectrum.weighted e (fun t => read v (cTerm p (f 0) K d a t)) -
      Spectrum.weighted e (fun t => read v (cPath p (f 0) K d a t)) := by
    funext t
    exact mul_sub _ _ _
  rw [eq]
  apply t.congr'
  filter_upwards [j,b.eventually j] with k ed en
  simp only [Triad.sample,ed,en]
  ring

end

def AllPast (p : Model) (B : ℂ) : Prop :=
  ∀ (K : Mom) (r t u : ℝ), Shape K r t u → ∀ (v e x : ℝ), v^2=p.m^2 → 0<e → 0<x →
  (∀ a, Integrated e x v (dTerm p B K a)) ∧
  (∀ z a, Integrated e x v (bTerm p B K z a)) ∧
  (∀ s d a, Integrated e x v (eTerm p B K s d a)) ∧
  (∀ d a, Integrated e x v (cTerm p B K d a) ∧ Integrated e x v (cPath p B K d a) ∧
    Tendsto (Triad.sample v (before e x (second p B K d a))) pos0
      (𝓝 (Spectrum.full (otherPath p B K v d a) e x)))

theorem all_past (h : EOM p g pot f u) (hl : 0<p.l) (ha : p.α ≠ 0) : AllPast p (f 0) := by
  obtain ⟨P,hp⟩ := External.produce p hl
  intro K r t u sh v e x hv he hx
  exact ⟨direct h hp ha hv sh he hx,charged h hp ha hv sh he hx,neutral h hp ha hv sh he hx,
    fun d a => ⟨two h hp ha hv sh he hx d a,first h hp ha hv sh he hx d a,
      second_read h hp ha hv sh he hx d a⟩⟩

end MWZ.ExchangeBox
