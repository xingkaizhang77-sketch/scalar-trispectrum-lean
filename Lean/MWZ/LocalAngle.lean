module
public import MWZ.LocalBound
open Complex Filter Clock Clock.Bulk Asymptotics Set
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Local
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed MWZ.Angle
variable (w : Cutoffs) (p : Model) {K : Mom} {d D : ℝ}

lemma angle_small (K : Mom) (i : Pick) :
    small (fun s => change K i s - 1) := by
  have f : small (fun s => (s:ℂ)^2) := by
    apply IsBigO.of_bound 1
    filter_upwards with s
    simp
  have r : bdd (fun s => (s:ℂ)^2) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with s hs h
    change 0 < s at hs
    simp only [norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hs,abs_one,one_mul]
    nlinarith
  have t := f.mul ((fixed (first K i)).add (combine (fixed (second K i)) r))
  simp only [mul_one] at t
  apply t.congr_left
  intro s
  simp only [change]
  ring

theorem angle (X : ℝ → Mom) (hd : 0<d) (B : HardBand d D K)
    (C : K 0+K 1+(K 2+K 3)=0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), Aligned (X s) K s) :
    small (fun s => leadingOrders collapsed w p s (X s) - leadingOrders collapsed w p s K) := by
  have t (L : List Item) (sub : L ⊆ collapsed) :
      small (fun s => leadingOrders L w p s (X s) - leadingOrders L w p s K) := by
    induction L with
    | nil =>
      apply IsBigO.of_bound 0
      filter_upwards with s
      simp [leadingOrders]
    | cons i L ih =>
      have hi := sub (List.mem_cons_self ..)
      have b := (Late.permute (i := i) (Late.routes i hi).1 B C rfl).1
      have v := (angle_small (i.reroute K) i.d).mul (bounded w p hd b i.q i.d (Late.routes i hi).2)
      simp only [mul_one] at v
      apply (v.add (ih (fun _ ht => sub (List.mem_cons_of_mem _ ht)))).congr'
      · filter_upwards [h] with s hs
        simp only [leadingOrders,List.map_cons,List.sum_cons]
        rw [Probe.rescale w p (Angle.routes hs i hi) _ _ (Late.routes i hi).2]
        ring
      · exact EventuallyEq.rfl
  exact t _ fun _ h => h
end MWZ.Local
