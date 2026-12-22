module
public import MWZ.BDOrderBCDerivative
/-! Actual SK kernels on the two tilted paths. A fixed time t on
the contour moves as the past and future endpoints are withdrawn.
Convergence below is for the contour value, not only the real edge. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.BDOrderBC
open MWZ.LogPlane MWZ.Window MWZ.Spectrum
variable {a : Bool} {F G : Hol} {r s θ x y : ℝ}

open MWZ.External SoftRetarded
variable {p : Model} {P : Bool → Wave} {S : Bool → Hol} {W : Wave}
  {V : Bool → Wave} {A : ℂ} {k t : ℝ} {i : Vec}

lemma sloped_limit (a : Bool) (t θ : ℝ) :
    Tendsto (fun w : Cutoffs => (sloped w θ).z a t)
      endFilter (𝓝 (pt a (Real.log (-t)) θ)) := by
  have h : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
  have l : Tendsto Cutoffs.b endFilter (𝓝 0) :=
    (show Tendsto Cutoffs.b endFilter future from tendsto_iff_comap.mpr inf_le_right).mono_right
      nhdsWithin_le_nhds
  have d := l.mul h.inv_tendsto_atBot
  have c := (tendsto_const_nhds (x:=θ)).div (d.const_sub 1) (by simp)
  have b := ((Complex.continuous_ofReal.tendsto _).comp c).const_mul (tangent a)
  have j := (b.mul ((Complex.continuous_ofReal.tendsto _).comp
    ((l.div_const t).const_sub 1))).const_add (LogPlane.edge t)
  simpa only [coord,sloped,Sector.ray,LogPlane.dir,Function.comp_def,
    Pi.div_apply,Pi.inv_apply,LogPlane.edge,zero_mul,zero_div,sub_zero,div_one,ofReal_one,mul_one,← div_eq_mul_inv,
    tangent,mul_comm] using j

lemma incoming_limit (f : Lift a r W F) (j : r<0) :
    ∀ᶠ θ in pos0, Tendsto (fun w : Cutoffs => prim (vol F) (pt a (Real.log (-w.a)) θ))
      endFilter (𝓝 (bd a (vol F))) := by
  filter_upwards [f.ray j] with θ l
  have d := l (-1)
  have u : Differentiable ℂ (vol F) := f.grade.time.diff
  simp_rw [contour_eq u,tail] at d
  have h := (tendsto_const_nhds (x:=prim (vol F) (LogPlane.edge (-1)))).sub d
  simp only [sub_sub_cancel] at h
  exact h.comp (show Tendsto Cutoffs.a endFilter atBot from tendsto_iff_comap.mpr inf_le_left)

def insert (p : Model) (k : ℝ) (a : Bool) (S : Bool → Hol) (θ t : ℝ) (w : Cutoffs) :=
  ∑ b : Bool, I * MWZ.sign b * leaf (sloped w θ) a b k p.m (vol4 (S b)) t

theorem Response.ray (h : Response p k a S A W s)
    (hk : 0<k) (hs : ∀ b, Lift b r (V b) (S b)) (hr : r<0) :
    ∀ᶠ θ in pos0, ∀ t<0,
      Tendsto (fun w => A * insert p k a S θ t w)
        endFilter (𝓝 (extend W (pt a (Real.log (-t)) θ))) := by
  obtain ⟨B,f,hb,_⟩ := h.solution
  have v := ((small_mode p a hk).density (hs a))
  have u := ((other_mode p a hk).density (hs (!a)))
  have v' := ((large_mode p a hk).density (hs a))
  have j : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
  have q : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right
  filter_upwards [incoming_limit v (by linarith),incoming_limit u (by linarith)] with θ d e
  intro t ht
  have x := sloped_limit a t θ
  have L := (large_mode p a hk).grade.diff.continuous.continuousAt.tendsto.comp x
  have M := (small_mode p a hk).grade.diff.continuous.continuousAt.tendsto.comp x
  have n : Differentiable ℂ (incoming p k a S) := v.grade.time.diff
  have y : Differentiable ℂ (outgoing p k a a S) := v'.grade.time.diff
  have N := (primitive n _).continuousAt.tendsto.comp x
  have P' := (primitive y _).continuousAt.tendsto.comp x
  rw [f.extend_eq]
  apply ((((L.mul (N.sub d)).sub (M.mul P')).add (M.mul (hb.add e))).const_mul A).congr'
  filter_upwards [j.eventually (eventually_lt_atBot t),q.eventually (Ioo_mem_nhdsLT ht)]
    with w l b
  change _ = A * (∑ o : Bool, I * MWZ.sign o * leaf (sloped w θ) a o k p.m (vol4 (S o)) t)
  rw [← ordered_exact p hk a (fun o => (hs o).grade.diff) (l.trans b.1) ⟨l.le,b.1.le⟩ θ,
    order_shape hk hs p a]
  rfl

theorem hard_curve (hp : Physical p P) (ha : p.α≠0) (hi : 0<mag i) (a : Bool) :
    ∀ᶠ θ in pos0, ∀ t<0,
      Tendsto (fun w => conj (pref p * insert p (mag i) (!a) (soft p (mag i)) θ t w))
        endFilter (𝓝 (extend (ExchangeBox.rawLimit p i a) (pt a (Real.log (-t)) θ))) := by
  let h := soft_jet hp ha hi (!a)
  have l : Lift a 0 (ExchangeBox.rawLimit p i a) (conj ∘ extend (removed p P (!a) (mag i)) ∘ conj) := by
    refine ⟨reflect h.lift.grade,fun t ht => ?_⟩
    simp only [Function.comp_apply,LogPlane.edge,conj_ofReal]
    exact (congrArg conj (h.lift.real t ht)).trans (ExchangeBox.line_limit hp hi a ht).2.symm
  have j := (soft_solved hp ha hi (!a)).ray hi (fun b => soft_lift p b hi) (neg_lt_zero.mpr hi)
  filter_upwards [j] with θ u
  intro t ht
  rw [l.extend_eq,Function.comp_apply,Function.comp_apply,
    show conj (pt a (Real.log (-t)) θ)=pt (!a) (Real.log (-t)) θ by cases a <;> simp [coord,tangent]]
  exact continuous_star.continuousAt.tendsto.comp (u t ht)

end MWZ.BDOrderBC
