module
public import MWZ.SampleLimit
import all Clock.BDModeWindow
/-! Remove the common damping on each fixed window with the second switch still active. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Probe
open MWZ.Tilt (tilt)
variable (w : Cutoffs) (p : Model) {s d D : ℝ} {k : Mom} (e δ : ℝ)

open MWZ.Angle MWZ.Moving MWZ.Spectrum MWZ.FiniteCollapsed
lemma remove {n : ℕ} {G : Weight n} (hs : 0<s) (u : Late.Regular G) (i j : Fin n) :
    Tendsto (fun e => segment w (tilt e G) i j (approxMode s p.m)) pos0
      (𝓝 (segment w (tilt 0 G) i j (approxMode s p.m))) := by
  rw [Tilt.off]
  apply tendsto_finsetSum
  intro z _
  let F := fun y : Times n => G z y * Dline (approxMode s p.m) z y i j
  have r := line_reg (w := w) (approx_cont p.m hs) z i j
  have g : Integrable F (Window.base (window w) n) := on_box ((u w z).mul r)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ g.norm ?_
  · refine .of_forall fun e => ?_
    have c : Continuous (Tilt.switch (n := n) e) := by unfold Tilt.switch Tilt.length; fun_prop
    exact (on_box ((c.continuousOn.mul (u w z)).mul r)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    refine Eventually.of_forall fun y => ?_
    change ‖tilt e G z y * Dline (approxMode s p.m) z y i j‖ ≤ ‖F y‖
    rw [tilt,mul_assoc,norm_mul,Tilt.switch,norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp he).le ((norm_nonneg _).trans (Tilt.above y)))))
  · refine Eventually.of_forall fun y => ?_
    have c : Continuous (fun e => tilt e G z y * Dline (approxMode s p.m) z y i j) :=
      by unfold tilt Tilt.switch;fun_prop
    simpa [Tilt.off] using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

variable (hd : 0<d) (B : HardBand d D k) (C : k 0+k 1+(k 2+k 3)=0)
include hd B C in
lemma stop (hs : 0<s) :
    Tendsto (fun e => together w p e δ k s) pos0 (𝓝 (together w p 0 δ k s)) := by
  simp_rw [← channel_eq w p _ δ hs hd B C]
  let R := fun i : Item => fun e => graph p (i.reroute k) (approxMode s p.m) e δ i.q w i.d
  have u (i : Item) (hi : i ∈ collapsed) : Tendsto (R i) pos0 (𝓝 (R i 0)) := by
    have l := (Late.permute (i:=i) (Late.routes i hi).1 B C rfl).1
    have r := (Late.routes i hi).2
    unfold R
    cases z : i.d with
    | a x y => exact remove w p hs (reg δ _ _ (regA p _ i.q x y)) 0 1
    | b x y => exact remove w p hs (reg δ _ _ (regB p _ i.q x y (hd.trans_le (l 3 (by decide)).1))) 0 1
    | c x y both =>
      cases both
      · exact remove w p hs (reg δ _ _ (regC p _ i.q x y (hd.trans_le (l 1 (by decide)).1)
          (hd.trans_le (l 3 (by decide)).1))) 0 1
      · simp [z,allowed] at r
    | _ => simp [z,allowed] at r
  let S := fun a e => channel p k (approxMode s p.m) e δ a w
  suffices ∀ a : List Item, a ⊆ collapsed → Tendsto (S a) pos0 (𝓝 (S a 0)) from
    this collapsed (by rfl)
  intro a sub
  induction a with
  | nil => exact tendsto_const_nhds
  | cons i a ih =>
    exact (u i (sub (List.mem_cons_self ..))).add (ih fun _ t => sub (List.mem_cons_of_mem _ t))

include hd B C in
lemma independent_off :
    Tendsto (fun e => independent w p e δ k) pos0 (𝓝 (independent w p 0 δ k)) := by
  have r (x : ℝ) : (together w p x δ k 1 + together w p x δ k (shift p.m 1))/2 =
      independent w p x δ k := by rw [roll _ _ _ _ one_pos, initial]; ring
  simpa only [r] using ((stop w p δ hd B C one_pos).add
    (stop w p δ hd B C (shift_pos p.m one_pos))).div_const (2:ℂ)

end MWZ.Sample
