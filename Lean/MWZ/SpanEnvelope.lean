module
public import MWZ.SpanInner
/-! Domination up to a common initial surface. -/
open Complex Set Filter Asymptotics MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.Span
open MWZ.FiniteCollapsed MWZ.Window MWZ.Window.Split MWZ.Late MWZ.Moving MWZ.Trace
variable (p : Model) {j : Vec} (hj : 0 < mag j) (q b : Bool) {a v : ℝ}

lemma basis_bound (u : Bool) :
    (fun z : ℝ × ℝ => Order.basis p u z.1 / Trace.envelope z.1) =O[strip a] fun _ => (1:ℝ) := by
  apply IsBigO.of_bound ‖deltaWeight p.m 1 u u‖
  filter_upwards [fst] with z hz
  have n : 0 < -z.1 := neg_pos.mpr hz.2
  simp only [Order.basis,Trace.envelope,Bulk.power,norm_div,norm_mul,norm_neg,norm_one,
    norm_cpow_eq_rpow_re_of_pos n]
  simp only [Δ,ix,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,sub_zero,
    add_zero,mul_one]
  have g := Real.rpow_pos_of_pos n ((3/2:ℂ).re)
  field_simp
  exact le_rfl

variable {i : Vec} (hi : 0 < mag i)
theorem normalized_bound (ha : a < 0) :
    Bd a (fun z => smallPart p hi hj q b ha z / Trace.envelope z.1) := by
  have h (u : Bool) := (basis_bound (a := a) p u).mul
    ((bounded_finite p hj q b hi ha (Flux.index_sq u p)).sub
      (isBigO_const_const (l := strip a) (Flux.atStart p hj q a true (index p.m u)) (one_ne_zero : (1:ℝ) ≠ 0)))
  simp only [one_mul,div_mul_eq_mul_div] at h
  simp only [smallPart,Fintype.sum_bool,add_div]
  exact (h true).add (h false)

def stretchBack (w : Cutoffs) {h : ℝ} (hh : 0<h) :=
  restrictTo (w.a/h) w.b (div_neg_of_neg_of_pos w.ha hh) w.hb

theorem bound (w : Cutoffs) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (w.a/h) w.b,
      ‖Mean.normalized w p hi hj q w.ha h b t‖ ≤ C*‖Trace.envelope t‖ := by
  obtain ⟨C,c,g⟩ := (normalized_bound p hj q b hi w.ha).exists_pos
  obtain ⟨s,hs,u,hu,r⟩ := mem_prod_iff.mp g.bound
  refine ⟨C,c,?_⟩
  filter_upwards [self_mem_nhdsWithin,(Mean.towards w.hb).eventually hu] with h hh d
  intro t ht
  have n := ht.2.trans_lt w.hb
  have x : h*t ∈ Ico w.a 0 :=
    ⟨(div_le_iff₀' hh).mp ht.1,mul_neg_of_pos_of_neg hh n⟩
  have y := r (show (h*t,h*w.b) ∈ s ×ˢ u from ⟨(mem_principal.mp hs) x,d⟩)
  simp only [norm_one,mul_one] at y
  rw [Mean.factor w p hi hj q b w.ha hh n,norm_mul]
  exact mul_le_mul_of_nonneg_right y (norm_nonneg _)
end MWZ.Span
