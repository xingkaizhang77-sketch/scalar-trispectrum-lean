module
public import MWZ.OrdersSmall
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Sector
open MWZ.Spectrum MWZ.Window Ordered

set_option maxHeartbeats 1200000
variable {i k n : ℕ} {h b : ℝ} {z θ : ℂ} {F G : ℝ → Wave}
abbrev Vanishing (F : ℝ → Wave) := Twice pos0 pos0 F 0

lemma vanish_add (a : Vanishing F) (b : Vanishing G) :
    Vanishing (fun r e => F r e + G r e) := by
  obtain ⟨u,j,k⟩ := a
  obtain ⟨v,l,m⟩ := b
  exact ⟨_,by simpa using j.add l, (k.and m).mono fun _ t => t.1.add t.2⟩

lemma vanish_mul (a : Vanishing F) {f : Wave} {x : ℂ} (b : Tendsto f pos0 (𝓝 x)) :
    Vanishing (fun r e => f e * F r e) := by
  obtain ⟨u,j,k⟩ := a
  exact ⟨_,by simpa using j.const_mul x, k.mono fun _ t => b.mul t⟩

lemma vanish_congr (a : Vanishing F) (b : ∀ᶠ r in pos0, ∀ᶠ e in pos0, F r e=G r e) :
    Vanishing G := by
  obtain ⟨u,j,k⟩ := a
  exact ⟨u,j,(k.and b).mono fun _ t => t.1.congr' t.2⟩

lemma vanish_sum (s : Finset ℕ) (Q : ℕ → ℝ → Wave) (a : ∀ i ∈ s, Vanishing (Q i)) :
    Vanishing (fun r e => ∑ i ∈ s, Q i r e) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,tendsto_const_nhds,.of_forall fun _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact vanish_add (a i (Finset.mem_insert_self _ _)) (ih (fun _ t => a _ (Finset.mem_insert_of_mem t)))

lemma gap_zero (w : ℝ) (j : ℕ) (hθ : θ.re=0) (hn : θ≠0)
    (hh : 0<h) (hi : i+k=n+4) :
    Vanishing (fun b e => part strip w i j k h b (tilt θ e)) := by
  have l : Vanishing (fun b e => part short w i j k h b (tilt θ e)) :=
    ⟨_,small w j hθ hh hi, (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hh)).mono fun b hb => compact w j b hθ hh hi⟩
  have h₀ : (order w j).re ≠ 0 := by
    norm_num [order,s,ix]
    rcases j with _|_|j
    · norm_num
    · norm_num
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨L,g⟩ := outer_limit h₀ hθ hn
  have d : Tendsto (fun e => coeff n k (tilt θ e) h) pos0 (𝓝 (coeff n k θ h)) :=
    (show Continuous (fun z => coeff n k z h) by unfold coeff;fun_prop).continuousAt.tendsto.comp
      (tilt_limit θ)
  have u : Vanishing (fun b e => part tall w i j k h b (tilt θ e)) := by
    refine ⟨fun b => coeff n k θ h * L * narrow w n k θ h b,
      by simpa using (narrow_zero w n k hθ hh).const_mul (coeff n k θ h * L),?_⟩
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hh)] with b hb bh
    apply ((d.mul g).mul (narrow_limit w n k hθ hh bh)).congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (tall_factor w j (by simpa [tilt,hθ] using mem_Ioi.mp he) hh hb bh hi).symm
  apply vanish_congr (vanish_add l u)
  filter_upwards with b
  filter_upwards [self_mem_nhdsWithin] with e he
  have it := int_delta w i j k n (show 0<(tilt θ e).re by simpa [tilt,hθ] using mem_Ioi.mp he) hh.le hi
  simp only [part]
  rw [← integral_add (it.indicator (mc h b)) (it.indicator (mt h b))]
  apply integral_congr_ae
  filter_upwards with p
  by_cases a : p ∈ strip h b
  · rcases le_or_gt p.2 1 with lt|lt
    · simp [short,tall,a,lt,not_lt.mpr lt]
    simp [short,tall,a,lt,not_le.mpr lt]
  simp [short,tall,a]

lemma remove_strip (p : End) (n : ℕ) {z : ℂ} {h : ℝ} (hz : 0 < z.re)
    (hh : 0 ≤ h) (b : ℝ) :
    (∫ t in strip h b, rest p n z h t ∂planeMeasure) =
      ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
        mulCoeff p z i j * part strip p.w i j (n+4-i) h b z := by
  have h₁ : rest p n z h = fun t => ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
      mulCoeff p z i j * delta p.w i j (n+4-i) z h t := by
    ext t : 1
    simp only [rest,sector,jetSum,mulCoeff,delta,mul_sub,Finset.sum_sub_distrib]
  have g (i : ℕ) (hi : i ∈ Finset.range 5) (j : ℕ) (_ : j ∈ Finset.range 5) :
      Integrable (fun t => mulCoeff p z i j * delta p.w i j (n+4-i) z h t) planeMeasure :=
    (int_delta _ _ _ _ n hz hh (by rw [Finset.mem_range] at hi;omega)).const_mul _
  have f (i : ℕ) (hi : i ∈ Finset.range 5) := integrable_finsetSum _ (fun j hj => (g i hi j hj).integrableOn (s:=strip h b))
  rw [h₁]
  rw [integral_finsetSum _ f]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j hj => (g i hi j hj).integrableOn)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,part,integral_indicator (ms _ _)]

lemma rest_zero (p : End) (n : ℕ) (hθ : θ.re=0) (hn : θ≠0) (hh : 0<h) :
    Vanishing (fun b e => ∫ t in strip h b, rest p n (tilt θ e) h t ∂planeMeasure) := by
  let F := fun i j b e => mulCoeff p (tilt θ e) i j * part strip p.w i j (n+4-i) h b (tilt θ e)
  have f : Vanishing (fun b e => ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, F i j b e) := by
    apply vanish_sum (Finset.range 5) (fun i b e => ∑ j ∈ Finset.range 5, F i j b e)
    intro i hi
    apply vanish_sum _ (F i)
    intro j _
    have c : Continuous (fun z => mulCoeff p z i j) := by
      have hc (r : ℕ) : Continuous (fun b => Ordered.coeff p b r) := by
        match r with
        | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [Ordered.coeff];fun_prop
      unfold mulCoeff
      fun_prop
    exact vanish_mul (gap_zero p.w j hθ hn hh (n:=n) (by rw [Finset.mem_range] at hi;omega))
      (c.continuousAt.tendsto.comp (tilt_limit θ))
  apply vanish_congr f
  filter_upwards with b
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (remove_strip p n (by simpa [tilt,hθ] using mem_Ioi.mp he) hh.le b).symm

end MWZ.Orders.Sector
