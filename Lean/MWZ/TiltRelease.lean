module
public import MWZ.TiltOrigin
/-! On every fixed box turn off all vertex factors together. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Tilt
open MWZ.Window MWZ.Window.Late
variable (p : Model) {s d D : ℝ} {k : Mom} (hd : 0<d) (hD : 0<D)
    (g : Action.Grad) (pot : Wave) (hg : g 0 = -1) (w : Cutoffs)

lemma one_off {n : ℕ} {G : Split.Weight n} (hs : 0<s) (u : Late.Regular G) (i j : Fin n) :
    Tendsto (fun e => compare p s e G i j w) Spectrum.pos0 (𝓝 (compare p s 0 G i j w)) := by
  simp_rw [(delta_eq (p := p) hs u i j w).2]
  have k := (Late.finite (m := p.m) (i := i) (j := j) hs (Action.mu_pos p.principal).ne' u w).1
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ k.norm ?_
  · exact .of_forall fun e => (delta_eq (p := p) (e := e) hs u i j w).1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul,switch,norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp he).le ((norm_nonneg _).trans (above y)))))
  · refine .of_forall fun y => ?_
    exact (show Continuous (fun e => switch e y * delta p.m s G i j y) by
      unfold switch;fun_prop).continuousWithinAt.tendsto

include hd hD hg pot in
theorem return_tree (X : MWZ.Late.Legs) (hs : 0<s)
    (band : HardBand d D (Link.mom X.p X.q X.r X.s)) (m : mag (X.p+X.q) = s) :
    Tendsto (fun e => error p (Link.mom X.p X.q X.r X.s) s e w) Spectrum.pos0
      (𝓝 (Link.dyson4 w p p.BG X - Link.replaced p X s w)) := by
  rw [← action p hd hD g pot hg w X hs band m]
  let k := Link.mom X.p X.q X.r X.s
  have cons : k 0+k 1+(k 2+k 3)=0 := by
    change X.p+X.q+(X.r+X.s) = 0
    rw [← add_assoc]; exact X.conservation
  let R := fun i : Item => fun e => graph p (i.reroute k) (mode s p.m) e i.q w i.d -
    graph p (i.reroute k) (approxMode s p.m) e i.q w i.d
  have u (i : Item) (hi : i ∈ collapsed) :
      Tendsto (R i) Spectrum.pos0 (𝓝 (R i 0)) := by
    have l := (permute (routes i hi).1 band cons m).1
    have r := (routes i hi).2
    unfold R
    cases z : i.d with
    | a x y => exact one_off p w hs (regA p _ i.q x y) 0 1
    | b x y => exact one_off p w hs (regB p _ i.q x y (hd.trans_le (l 3 (by decide)).1)) 0 1
    | c x y both =>
      cases both
      · exact one_off p w hs (regC p _ i.q x y (hd.trans_le (l 1 (by decide)).1)
          (hd.trans_le (l 3 (by decide)).1)) 0 1
      · simp [z,allowed] at r
    | _ => simp [z,allowed] at r
  let S := fun a e => channel p k (mode s p.m) e a w - channel p k (approxMode s p.m) e a w
  suffices ∀ a : List Item, a ⊆ collapsed → Tendsto (S a) Spectrum.pos0 (𝓝 (S a 0)) from
    this collapsed (by rfl)
  intro a sub
  induction a with
  | nil => exact tendsto_const_nhds
  | cons i a ih =>
    have v : S (i::a) = fun e => R i e + S a e := by
      funext e
      simp only [S,R,channel,List.map_cons,List.sum_cons,add_sub_add_comm]
    rw [v]
    exact (u i (sub (List.mem_cons_self ..))).add (ih fun _ t => sub (List.mem_cons_of_mem _ t))
end MWZ.Tilt
