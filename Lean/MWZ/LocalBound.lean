module
public import MWZ.LocalSplit
open Complex Filter Clock Clock.Bulk Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Local
open MWZ.Window MWZ.Window.Split MWZ.Window.Late MWZ.Moving MWZ.Probe MWZ.FiniteCollapsed
variable (w : Cutoffs) {m d D : ℝ}
lemma fixed (c : ℂ) : bdd (fun _ => c) := IsBigO.of_bound ‖c‖ (.of_forall (fun _ => by simp))

lemma combine {f g : Wave} (a : bdd f) (b : bdd g) : bdd (fun s => f s * g s) := by
  simpa only [one_mul] using a.mul b

lemma packed {n : ℕ} (F : Weight n) (i : Fin n)
    (h : ∀ a, ContinuousOn (F a) (box w n)) (b a : Bool) :
    bdd (fun s => pack w s m F i b a) := by
  let H := fun (u : Bool) (x : ℝ) =>
    ∑ t : Signs n, if t i = u then moment w F i x t else 0
  apply (branch_bdd m b H a).congr'
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [pack,weighted,H,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    split
    · simp [*,half_split w i t (h t) (show 0<s from hs)]
    · simp [*]
  · exact EventuallyEq.rfl

lemma pair_bound {u v : ℕ} (F : Weight u) (G : Weight v) (i : Fin u) (j : Fin v)
    (hf : ∀ a, ContinuousOn (F a) (box w u)) (hg : ∀ a, ContinuousOn (G a) (box w v))
    (f : Bool) : bdd (fun s => product w F G i j s m f) := by
  have a := packed w (m := m) F i hf
  have b := packed w (m := m) G j hg
  simp_rw [product_eq]
  cases f <;> simp only [tensor,ite_true,ite_false,Bool.false_eq_true,Fintype.sum_bool]
  · exact (combine (a _ _) ((b _ _).add (b _ _))).add (combine (a _ _) ((b _ _).add (b _ _)))
  · exact (combine ((a _ _).add (a _ _)) (b _ _)).add (combine ((a _ _).add (a _ _)) (b _ _))

variable (p : Model) {K : Mom}
lemma bounded (hd : 0<d) (B : HardBand d D K) (q : Bool) (i : Pick) (hi : allowed i = true) :
    bdd (fun s => substitute w p s K q i) := by
  have h : bdd (fun s => Split.joined w p s K q i) := by
    have l := hd.trans_le (B 1 (by decide)).1
    have r := hd.trans_le (B 3 (by decide)).1
    cases i with
    | a x y => exact pair_bound w _ _ _ _ (direct_reg w p _ _ _ _) (direct_reg w p _ _ _ _) _
    | b x y => exact pair_bound w _ _ _ _ (direct_reg w p _ _ _ _) (mix_reg w p _ _ r _ _) _
    | c x y both =>
      cases both
      · exact pair_bound w _ _ _ _ (mix_reg w p _ _ l _ _) (mix_reg w p _ _ r _ _) _
      · contradiction
    | _ => contradiction
  apply (h.add (fixed (value w p 1 K q true i))).congr'
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [item w p q hs hd B i hi,join_eq w p q hs hd B i hi]
  · exact EventuallyEq.rfl
end MWZ.Local
