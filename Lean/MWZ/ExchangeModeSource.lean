module
public import MWZ.ExchangeAbelDE

/-! Bare part of the unit mixed line.  At the past endpoint a single
vacuum frequency survives on either contour branch.  The coefficient
of the other free mode vanishes by absolute convergence at past infinity. -/
open Complex Filter Set MeasureTheory Asymptotics Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeMode
open Clock.Bulk.SoftRetarded MWZ.Window MWZ.ExchangeReference
open MWZ.ExchangeAbel (unit_equation Equation finiteLine)

def bare (p : Model) (a : Bool) :=
  bareSource p.l 1 (Dyson.branchSign a) (Dyson.branch_sq a)

def R (p : Model) (a : Bool) : Wave := fun x =>
  W (unitVac p) p.l x +
    (localTerm (-p.l) p.m I (extNorm 1) x +
      pastTail 1 p.l p.m (unitVac p) (Dyson.branchSign a) (Dyson.branch_sq a) x)

variable {p : Model} {P : Bool → Wave} {x : ℝ}

lemma past_ends : Tendsto Cutoffs.a endFilter atBot := tendsto_iff_comap.mpr inf_le_left
lemma future_ends : Tendsto Cutoffs.b endFilter future := tendsto_iff_comap.mpr inf_le_right

lemma bare_limit (p : Model) (a : Bool) (hx : x<0) :
    Tendsto (fun w => finiteLine (unitVac p).kernel (bare p) w a x)
      endFilter (𝓝 (R p a x)) := by
  obtain ⟨_,_,_,_,rfl,rfl,t⟩ := vacuum_mixing id past_ends future_ends (unitVac p) p.l
    (Action.mu_pos p.principal).ne'
  have u (c : Cutoffs) := from_ordered (unitVac p).kernel (c.window (-p.l) p.m)
    (rgP (k:=1) p.l) (rgM (k:=1) p.l)
  obtain ⟨b,d⟩ := t x hx
  simp only [plusLine,minusLine,(u _).1,(u _).2] at b d
  cases a
  · exact d
  · exact b

lemma split_unit (hp : External.Physical p P) (ha : p.α ≠ 0) (a : Bool) (hx : x<0) :
    P a x = (p.c:ℂ)*R p a x +
      I*(1-(p.c:ℂ))*χ 1 p.l p.m*(Bulk.power (ix (-p.l)) x * (Dyson.leg 1 a).f x) := by
  obtain ⟨_,_,_,_,rfl,rfl,t⟩ := full_mixing p.l p.c id past_ends future_ends (unitVac p)
    (Action.mu_pos p.principal).ne'
  have := path_limit.neBot
  obtain ⟨b,d⟩ := t x hx
  cases a
  · rw [tendsto_nhds_unique (ordered_unit hp ha false hx) d]
    simp only [R,Dyson.leg,Dyson.branchSign,Bool.false_eq_true,ite_false,
      remnant,localTerm,SoftRetarded.weight,χ,ofReal_one,ofReal_neg,neg_neg,neg_sq]
    ring
  · rw [tendsto_nhds_unique (ordered_unit hp ha true hx) b]
    simp only [R,Dyson.leg,Dyson.branchSign,ite_true,
      remnant,localTerm,SoftRetarded.weight,χ,ofReal_one,ofReal_neg,neg_neg,neg_sq]
    ring

def out {m : ℝ} (H : Vacuum 1 m) (a : Bool) : Wave := if a then H.v else H.u
def inc {m : ℝ} (H : Vacuum 1 m) (a : Bool) : Wave := if a then H.u else H.v

def base (p : Model) (a : Bool) (y : ℂ) : Wave := fun t =>
  MWZ.sign a * (inc (unitVac p) a t *
    (y - ∫ x in t..(-1:ℝ), density (out (unitVac p) a) (bare p a) x) +
    out (unitVac p) a t * (∫ x in t..(-1:ℝ),
      density (inc (unitVac p) a) (bare p a) x))


def before (p : Model) (a : Bool) (t : ℝ) :=
  ∫ s in t..(-1:ℝ), density (out (unitVac p) a) (bare p a) s

def coupled (p : Model) (a : Bool) (t : ℝ) :=
  ∫ s in t..(-1:ℝ), density (inc (unitVac p) a) (bare p a) s

lemma incoming (p : Model) (a : Bool) :
    ∃ c d : ℂ, Tendsto (before p a) atBot (𝓝 c) ∧ Tendsto (coupled p a) atBot (𝓝 d) := by
  have u : pastBound (fun t : ℝ => bare p a t / t) := by
    cases a
    · simpa only [ofReal_one] using! early p.l 1 1 (by norm_num)
    · simpa only [ofReal_neg,ofReal_one] using! early p.l 1 (-1) (by norm_num)
  have v : Reg (bare p a) := source_reg _ _ _ _
  have i := incoming_integral neg_one_lt_zero (unitVac p).free
    (unitVac p).posData.incoming.1 v u
  have j := incoming_integral neg_one_lt_zero (unitVac p).negative
    (unitVac p).negData.incoming.1 v u
  cases a
  · exact ⟨_,_,i,j⟩
  · exact ⟨_,_,j,i⟩

lemma present (p : Model) (a : Bool) (w : Cutoffs) :
    ∃ d : ℂ, ∀ x : ℝ, x<0 →
      finiteLine (unitVac p).kernel (bare p) w a x - base p a (before p a w.a) x =
        d * out (unitVac p) a x := by
  let H := unitVac p
  have split {u du : Wave} (h : Free 1 (Δ p.m) u du) (b : Bool) (x y : ℝ)
      (hx : x<0) (hy : y<0) :
      (∫ t in x..y, density u (bare p b) t) =
        (∫ t in x..(-1:ℝ), density u (bare p b) t) +
        (∫ t in (-1:ℝ)..y, density u (bare p b) t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((density_cont h (show Reg (bare p b) from source_reg _ _ _ _)).mono
        (negInterval hx neg_one_lt_zero)).intervalIntegrable)
      (((density_cont h (show Reg (bare p b) from source_reg _ _ _ _)).mono
        (negInterval neg_one_lt_zero hy)).intervalIntegrable)).symm
  cases a
  · refine ⟨(∫ t in w.a..w.b, density H.v (bare p true) t) -
      (∫ t in (-1:ℝ)..w.b, density H.v (bare p false) t),fun x hx => ?_⟩
    simp only [finiteLine,base,before,out,inc,Bool.false_eq_true,ite_false,
      SoftRetarded.minus,Vacuum.kernel,MWZ.sign,H]
    rw [split (unitVac p).negative false x w.b hx w.hb,
      split (unitVac p).free false w.a x w.ha hx,
      intervalIntegral.integral_symm (a:=x) (b:=(-1:ℝ))]
    ring
  · refine ⟨(∫ t in (-1:ℝ)..w.b, density H.u (bare p true) t) -
      (∫ t in w.a..w.b, density H.u (bare p false) t),fun x hx => ?_⟩
    simp only [finiteLine,base,before,out,inc,ite_true,
      SoftRetarded.plus,Vacuum.kernel,MWZ.sign,H]
    rw [split (unitVac p).negative true w.a x w.ha hx,
      split (unitVac p).free true x w.b hx w.hb,
      intervalIntegral.integral_symm (a:=x) (b:=(-1:ℝ))]
    ring

lemma future_coefficient (p : Model) (a : Bool) {c : ℂ}
    (t : Tendsto (before p a) atBot (𝓝 c)) :
    ∃ B : ℂ, ∀ x : ℝ, x<0 → R p a x - base p a c x = B * out (unitVac p) a x := by
  let f : Wave → Iio (0:ℝ) → ℂ := fun g x => g x
  let V := Submodule.span ℂ ({f (out (unitVac p) a)} : Set (Iio (0:ℝ) → ℂ))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (by simp)
  have := path_limit.neBot
  have lim : Tendsto (fun w => f (finiteLine (unitVac p).kernel (bare p) w a -
        base p a (before p a w.a))) endFilter (𝓝 (f (R p a - base p a c))) := by
    apply tendsto_pi_nhds.mpr
    intro x
    refine (bare_limit p a x.2).sub ?_
    exact (show Continuous (fun y => base p a y x) by
      unfold base; fun_prop).continuousAt.tendsto.comp (t.comp past_ends)
  have h : f (R p a - base p a c) ∈ V := by
    apply V.isClosed_of_finiteDimensional.mem_of_tendsto lim
    refine .of_forall fun w => ?_
    obtain ⟨d,b⟩ := present p a w
    exact Submodule.mem_span_singleton.mpr ⟨d,funext fun x => (b x x.2).symm⟩
  obtain ⟨B,y⟩ := Submodule.mem_span_singleton.mp h
  exact ⟨B,fun x hx => (congrFun y ⟨x,hx⟩).symm⟩

lemma sourceBasis {s : ℝ} {u v : Wave} (h : BDData 1 s u v) :
    ∃ A : ℂ, Tendsto (fun t : ℝ => u t/t - A*exp (-I*s*t)) atBot (𝓝 0) := by
  obtain ⟨A,a,_⟩ := h
  have b : pastBound (fun t : ℝ => exp (freq 1 s*t)) := by
    apply IsBigO.of_bound 1
    exact .of_forall fun x => by simp [freq,Complex.norm_exp]
  have e (x : ℝ) : exp (-freq 1 s*x) * exp (freq 1 s*x) = 1 := by
    rw [← exp_add,neg_mul,neg_add_cancel,exp_zero]
  have l := a.sub_const A
  rw [sub_self] at l
  refine ⟨A,?_⟩
  apply (l.zero_mul_isBoundedUnder_le ((isBigO_one_iff ℝ).mp b)).congr
  intro x
  rw [sub_mul,mul_assoc,e,mul_one]
  simp [freq]

lemma out_mode (p : Model) (a : Bool) :
    ∃ A : ℂ, Tendsto (fun t : ℝ => out (unitVac p) a t/t -
      A * exp (-I*Dyson.branchSign a*t)) atBot (𝓝 0) := by
  cases a
  · simpa only [ofReal_one] using! sourceBasis (unitVac p).posData
  · simpa only [ofReal_neg,ofReal_one] using! sourceBasis (unitVac p).negData

theorem leading (p : Model) (a : Bool) :
    ∃ A : ℂ, Tendsto (fun t : ℝ => R p a t/t -
      A * exp (-I*Dyson.branchSign a*t)) atBot (𝓝 0) := by
  obtain ⟨c,d,g,h⟩ := incoming p a
  obtain ⟨B,b⟩ := future_coefficient p a g
  obtain ⟨A,t⟩ := out_mode p a
  have u : pastBound (fun t : ℝ => inc (unitVac p) a t/t) := by
    cases a
    · exact (unitVac p).negData.incoming.1
    · exact (unitVac p).posData.incoming.1
  have v : pastBound (fun t : ℝ => out (unitVac p) a t/t) := by
    cases a
    · exact (unitVac p).posData.incoming.1
    · exact (unitVac p).negData.incoming.1
  have i := g.const_sub c
  have j := h.sub_const d
  rw [sub_self] at i j
  have l := i.zero_mul_isBoundedUnder_le ((isBigO_one_iff ℝ).mp u)
  have m := j.zero_mul_isBoundedUnder_le ((isBigO_one_iff ℝ).mp v)
  let D := MWZ.sign a*d + B
  refine ⟨D*A,?_⟩
  have n := ((l.add m).const_mul (MWZ.sign a)).add (t.const_mul D)
  rw [zero_add,mul_zero,mul_zero,zero_add] at n
  apply n.congr'
  filter_upwards [eventually_lt_atBot 0] with x hx
  rw [sub_eq_iff_eq_add.mp (b x hx)]
  unfold D base before coupled
  ring

theorem principal (hp : External.Physical p P) (ha : p.α ≠ 0) (a : Bool) :
    ∃ U V : Wave, ∃ A : ℂ,
      Equation 1 (Δ p.m) U V (bareSource p.l 1 (Dyson.branchSign a) (Dyson.branch_sq a)) ∧
      (∀ x : ℝ, x<0 → P a x = (p.c:ℂ)*U x +
        I*(1-(p.c:ℂ))*χ 1 p.l p.m*(Bulk.power (ix (-p.l)) x * (Dyson.leg 1 a).f x)) ∧
      Tendsto (fun t : ℝ => U t/t - A*exp (-I*Dyson.branchSign a*t)) atBot (𝓝 0) := by
  obtain ⟨V,hV⟩ := unit_equation (unitVac p).kernel (bare p) (fun _ => source_reg _ _ _ _) a
    (U:=R p a) (fun _ hx => bare_limit p a hx)
  obtain ⟨A,t⟩ := leading p a
  exact ⟨R p a,V,A,hV,fun x hx => split_unit hp ha a hx,t⟩

end MWZ.ExchangeMode
