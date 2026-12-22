module
public import MWZ.ExchangeRealTrees
public import MWZ.SampleChannel
public import MWZ.SectorPoints

/-! Uniform real-axis comparison at the same external momenta.
The central momentum u may change independently of the external
momenta. Only the external hard band is needed for this bound. -/
open Complex Set Filter MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.GeneralReal
open MWZ.Window MWZ.Window.Late MWZ.Tilt

structure Bounds (A : ℝ) (F : Cutoffs → ℂ) : Prop where
  full : Tilt.Bounded A F
  strip : ExchangeReal.Controlled A F

variable {G H : Cutoffs → ℂ} {A B : ℝ}
theorem Bounds.mono (g : Bounds A G) (h : A ≤ B) : Bounds B G :=
  ⟨g.full.mono h,g.strip.mono h⟩

theorem Bounds.add (g : Bounds A G) (h : Bounds B H) : Bounds (A+B) (fun w => G w + H w) :=
  ⟨g.full.add h.full,g.strip.add h.strip⟩

def cost (n : ℕ) := max (Tilt.size n) (ExchangeReal.size n)
lemma cost_pos (n : ℕ) : 0 ≤ cost n := (Tilt.size_pos n).trans (le_max_left _ _)

lemma term {p : Model} {n : ℕ} {s e : ℝ} {W : Split.Weight n} (u : Regular W) (i j : Fin n)
    {C : ℝ → ℝ} (hs : 0<s) (he : 0<e) (c : 0 ≤ A)
    (v : ∀ t : Times n, ‖switch e t‖ * C (Span.rad t) ≤ A / e^23)
    (y : ∀ L, 0<L → Major L p.m s (C L) W i j) :
    Bounds (A * cost n * rate s e) (Tilt.compare p s e W i j) := by
  exact ⟨(Tilt.estimate u i j hs he c v y).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left _ _) c) (rate_pos s he)),
    (ExchangeReal.estimate u i j hs he c v y).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right _ _) c) (rate_pos s he))⟩

lemma routed {d D : ℝ} {k : Mom} {i : Item} (h : i.place ∈ Window.plain ++ pairB ++ pairC)
    (j : HardBand d D k) : HardBand d D (i.reroute k) := by
  rcases i with ⟨r,q,b⟩
  simp only [Window.plain,pairB,pairC,List.nil_append,List.cons_append,List.mem_cons,
    List.not_mem_nil,or_false] at h
  intro n hn
  apply j
  change r.getD n n < 4
  interval_cases n <;> rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

variable (p : Model) {d D : ℝ} (hd : 0<d) (hD : 0<D)

include hd hD in
theorem uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0<e → e ≤ 1 → ∀ s : ℝ, 0<s → ∀ k : Mom,
      HardBand d D k →
      Bounds (C*rate s e) (error p k s e) := by
  obtain ⟨R⟩ := available p
  obtain ⟨ma,mb,mc⟩ := costs R d D
  obtain ⟨A,a,f⟩ := degree_bound (ma.lift (show 17 ≤ 23 by decide))
  obtain ⟨B,b,g⟩ := degree_bound (mb.lift (show 20 ≤ 23 by decide))
  obtain ⟨C,c,h⟩ := degree_bound mc
  let Z := max (A*cost 2) (max (B*cost 3) (C*cost 4))
  have z : 0 ≤ Z := (mul_nonneg a (cost_pos _)).trans (le_max_left _ _)
  refine ⟨98*Z,by positivity,?_⟩
  intro e he he' s hs k band
  have m := rate_pos s he
  have u (i : Item) (hi : i ∈ collapsed) :
      Bounds (Z*rate s e) (fun w => graph p (i.reroute k) (mode s p.m) e i.q w i.d -
        graph p (i.reroute k) (approxMode s p.m) e i.q w i.d) := by
    have v := routed (routes i hi).1 band
    have r := (routes i hi).2
    have l (L : ℝ) (hL : 0<L) := (R.inputs hL hd hD hs).2.2.2
    cases hj : i.d with
    | a x y =>
      exact (term (regA p _ i.q x y) 0 1 hs he a (f e he he' _)
        (fun L t => (l L t).a _ v _ _ _)).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) m)
    | b x y =>
      exact (term (regB p _ i.q x y (hd.trans_le (v 3 (by decide)).1)) 0 1 hs he b
        (g e he he' _) (fun L t => (l L t).b _ v _ _ _)).mono
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) m)
    | c x y both =>
      cases both
      · exact (term (regC p _ i.q x y (hd.trans_le (v 1 (by decide)).1)
          (hd.trans_le (v 3 (by decide)).1)) 0 1 hs he c (h e he he' _)
            (fun L t => (l L t).c _ v _ _ _)).mono
              (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) m)
      · simp [hj,allowed] at r
    | _ => simp [hj,allowed] at r
  suffices ∀ S : List Item, S ⊆ collapsed →
      Bounds (S.length*(Z*rate s e)) (fun w => channel p k (mode s p.m) e S w -
        channel p k (approxMode s p.m) e S w) by
    have r := this collapsed (by rfl)
    rw [sizes.1,Nat.cast_ofNat,← mul_assoc] at r
    exact r
  intro S sub
  induction S with
  | nil =>
    simp only [Tilt.channel,List.map_nil,List.sum_nil,sub_self,List.length_nil,Nat.cast_zero,zero_mul]
    refine ⟨⟨by simp,0,?_,by simp⟩,⟨by simp [sampled],fun x _ => ⟨0,?_⟩⟩⟩
    all_goals exact tendsto_const_nhds.congr' (.of_forall fun _ => by simp [sampled])
  | cons i S ih =>
    have a' := (u i (sub (List.mem_cons_self ..))).add (ih (fun _ v => sub (List.mem_cons_of_mem _ v)))
    simp only [Tilt.channel,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_sub_add_comm]
    rw [add_comm]
    exact a'
end MWZ.GeneralReal

