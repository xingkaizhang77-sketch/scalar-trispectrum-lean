module
public import MWZ.ExchangeRealGlobal
public import MWZ.TiltTrees
/-! Global bound uniform over the 98 momentum/charge/derivative assignments.
The regulator now acts at *every* vertex, including both mixing vertices. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeReal
open MWZ.Window MWZ.Window.Late MWZ.Tilt
variable (p : Model) {s e d D : ℝ} {k : Mom} (hd : 0<d) (hD : 0<D)

include hd hD in
theorem uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0<e → e ≤ 1 → ∀ s : ℝ, 0<s → ∀ k : Mom,
      HardBand d D k → k 0+k 1+(k 2+k 3)=0 → mag (k 0+k 1)=s →
      Controlled (C*rate s e) (error p k s e) := by
  obtain ⟨R⟩ := available p
  obtain ⟨ma,mb,mc⟩ := costs R d D
  obtain ⟨A,a,f⟩ := degree_bound (ma.lift (show 17 ≤ 23 by decide))
  obtain ⟨B,b,g⟩ := degree_bound (mb.lift (show 20 ≤ 23 by decide))
  obtain ⟨C,c,h⟩ := degree_bound mc
  let Z := max (A*size 2) (max (B*size 3) (C*size 4))
  have z : 0 ≤ Z := (mul_nonneg a (size_pos _)).trans (le_max_left _ _)
  refine ⟨98*Z,by positivity,?_⟩
  intro e he he' s hs k band mom eq
  have m := rate_pos s he
  have u (i : Item) (hi : i ∈ collapsed) :
      Controlled (Z*rate s e) (fun w => graph p (i.reroute k) (mode s p.m) e i.q w i.d -
        graph p (i.reroute k) (approxMode s p.m) e i.q w i.d) := by
    have v := (permute (routes i hi).1 band mom eq).1
    have r := (routes i hi).2
    have l (L : ℝ) (hL : 0<L) := (R.inputs hL hd hD hs).2.2.2
    cases hj : i.d with
    | a x y =>
      exact (estimate (regA p _ i.q x y) 0 1 hs he a (f e he he' _)
        (fun L t => (l L t).a _ v _ _ _)).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) m)
    | b x y =>
      exact (estimate (regB p _ i.q x y (hd.trans_le (v 3 (by decide)).1)) 0 1 hs he b
        (g e he he' _) (fun L t => (l L t).b _ v _ _ _)).mono
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) m)
    | c x y both =>
      cases both
      · exact (estimate (regC p _ i.q x y (hd.trans_le (v 1 (by decide)).1)
          (hd.trans_le (v 3 (by decide)).1)) 0 1 hs he c (h e he he' _)
            (fun L t => (l L t).c _ v _ _ _)).mono
              (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) m)
      · simp [hj,allowed] at r
    | _ => simp [hj,allowed] at r
  suffices ∀ S : List Item, S ⊆ collapsed →
      Controlled (S.length*(Z*rate s e)) (fun w => channel p k (mode s p.m) e S w -
        channel p k (approxMode s p.m) e S w) by
    have r := this collapsed (by rfl)
    rw [sizes.1,Nat.cast_ofNat,← mul_assoc] at r
    exact r
  intro S sub
  induction S with
  | nil =>
    simp only [Tilt.channel,List.map_nil,List.sum_nil,sub_self,List.length_nil,Nat.cast_zero,zero_mul]
    refine ⟨by simp [sampled],fun x _ => ⟨0,?_⟩⟩
    exact tendsto_const_nhds.congr' (.of_forall fun _ => by simp [sampled])
  | cons i S ih =>
    have a' := (u i (sub (List.mem_cons_self ..))).add (ih (fun _ v => sub (List.mem_cons_of_mem _ v)))
    simp only [Tilt.channel,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_sub_add_comm]
    rw [add_comm]
    exact a'
end MWZ.ExchangeReal
