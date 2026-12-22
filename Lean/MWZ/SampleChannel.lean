module
public import MWZ.SampleMask
/-! Keep the same error constant independently of the extra damping on
either side of a rerouted graph. At zero extra damping the entire channel
is the previously tested full Hankel channel. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Sample
open MWZ.Window MWZ.Window.Late MWZ.Window.Split
open MWZ.Tilt (degree_bound costs Bounded sampled rate tilt rate_pos size_pos)
variable (p : Model) {s e d D : ℝ} {k : Mom} (hd : 0<d) (hD : 0<D)

def graph (k : Mom) (u : Wave) (e δ : ℝ) (q : Bool) (w : Cutoffs) : Pick → ℂ
  | .a x y => segment w (tilt e (side δ (finSumFinEquiv (m := 1) (n := 1)) (flipAt k) (weightA p k q x y))) 0 1 u
  | .b x y => segment w (tilt e (side δ (finSumFinEquiv (m := 1) (n := 2)) (flipAt k) (weightB p k q x y))) 0 1 u
  | .c x y false => segment w (tilt e (side δ crossPerm (flipAt k) (weightC p k q x y))) 0 1 u
  | _ => 0

def channel (k : Mom) (u : Wave) (e δ : ℝ) (S : List Item) (w : Cutoffs) :=
  (S.map fun i => graph p (i.reroute k) u e δ i.q w i.d).sum
def error (k : Mom) (s e δ : ℝ) (w : Cutoffs) :=
  channel p k (mode s p.m) e δ collapsed w - channel p k (approxMode s p.m) e δ collapsed w

lemma same (w : Cutoffs) (k : Mom) (u : Wave) (e : ℝ) (S : List Item) :
    channel p k u e 0 S w = Tilt.channel p k u e S w := by
  unfold channel Tilt.channel
  congr 1
  apply List.map_congr_left
  intro i _
  cases i.d with
  | c x y b => cases b <;> simp only [graph,Tilt.graph,off]
  | _ => simp only [graph,Tilt.graph,off]

include hd hD in
theorem uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0<e → e ≤ 1 → ∀ δ : ℝ, 0≤δ → ∀ s : ℝ, 0<s → ∀ k : Mom,
      HardBand d D k → k 0+k 1+(k 2+k 3)=0 → mag (k 0+k 1)=s →
      Bounded (C*rate s e) (error p k s e δ) := by
  obtain ⟨R⟩ := available p
  obtain ⟨ma,mb,mc⟩ := costs R d D
  obtain ⟨A,a,f⟩ := degree_bound (ma.lift (show 17 ≤ 23 by decide))
  obtain ⟨B,b,g⟩ := degree_bound (mb.lift (show 20 ≤ 23 by decide))
  obtain ⟨C,c,h⟩ := degree_bound mc
  let Z := max (A*Tilt.size 2) (max (B*Tilt.size 3) (C*Tilt.size 4))
  have z : 0 ≤ Z := (mul_nonneg a (size_pos _)).trans (le_max_left _ _)
  refine ⟨98*Z,by positivity,?_⟩
  intro e he he' δ hδ s hs k band mom eq
  have m := rate_pos s he
  have u (i : Item) (hi : i ∈ collapsed) :
      Bounded (Z*rate s e) (fun w => graph p (i.reroute k) (mode s p.m) e δ i.q w i.d -
        graph p (i.reroute k) (approxMode s p.m) e δ i.q w i.d) := by
    have v := (permute (routes i hi).1 band mom eq).1
    have r := (routes i hi).2
    have l (L : ℝ) (hL : 0<L) := (R.inputs hL hd hD hs).2.2.2
    cases hj : i.d with
    | a x y =>
      exact (Tilt.estimate (reg δ (finSumFinEquiv (m := 1) (n := 1)) (flipAt (i.reroute k)) (regA p _ i.q x y)) 0 1 hs he a (f e he he' _)
        (fun L t => smaller δ hδ _ _ ((l L t).a _ v _ _ _))).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) m)
    | b x y =>
      exact (Tilt.estimate (reg δ (finSumFinEquiv (m := 1) (n := 2)) (flipAt (i.reroute k)) (regB p _ i.q x y (hd.trans_le (v 3 (by decide)).1))) 0 1 hs he b
        (g e he he' _) (fun L t => smaller δ hδ _ _ ((l L t).b _ v _ _ _))).mono
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) m)
    | c x y both =>
      cases both
      · exact (Tilt.estimate (reg δ crossPerm (flipAt (i.reroute k)) (regC p _ i.q x y (hd.trans_le (v 1 (by decide)).1)
          (hd.trans_le (v 3 (by decide)).1))) 0 1 hs he c (h e he he' _)
            (fun L t => smaller δ hδ _ _ ((l L t).c _ v _ _ _))).mono
              (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) m)
      · simp [hj,allowed] at r
    | _ => simp [hj,allowed] at r
  suffices ∀ S : List Item, S ⊆ collapsed →
      Bounded (S.length*(Z*rate s e)) (fun w => channel p k (mode s p.m) e δ S w -
        channel p k (approxMode s p.m) e δ S w) by
    have r := this collapsed (by rfl)
    rw [sizes.1,Nat.cast_ofNat,← mul_assoc] at r
    exact r
  intro S sub
  induction S with
  | nil =>
    refine ⟨by simp [channel],0,?_,by simp⟩
    exact tendsto_const_nhds.congr' (.of_forall fun v => by simp [sampled,channel])
  | cons i S ih =>
    have a' := (u i (sub (List.mem_cons_self ..))).add (ih (fun _ v => sub (List.mem_cons_of_mem _ v)))
    simp only [channel,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_sub_add_comm]
    rw [add_comm]
    exact a'
end MWZ.Sample
