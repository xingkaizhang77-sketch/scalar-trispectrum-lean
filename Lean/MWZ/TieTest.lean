module
public import MWZ.TieWing
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! Control a remote moment with the time in the other arm left as a variable. -/
open Complex hiding eta
open Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Tie
open MWZ.OpenEnd
open MWZ.Window MWZ.Window.Split MWZ.Past MWZ.Spectrum MWZ.FiniteCollapsed MWZ.Moving MWZ.Probe

structure Small (V : ℝ → Wave) : Prop where
  meas : ∀ᶠ x in future, StronglyMeasurable (V x)
  limit : ∀ c : ℝ, c<0 → ∀ b : ℝ, b<0 → c≤b →
    Tendsto (fun h => V (h*b) (h*c)) pos0 (𝓝 0)
  bound : ∀ d : ℝ, 0<d → ∃ M : ℝ, ∀ᶠ b in future, ∀ t, t≤b →
    Rate.weight d t true * ‖V b t‖ ≤ M

variable (p : Model) {k l : Vec} (hl : 0<mag l) (eq : mag k = mag l) (q y a₀ : Bool) (v : ℝ)
variable {b c : ℝ}

lemma edge_small : Small (fun b => OpenEnd.edge (b:=b) p hl eq q y a₀ v true) :=
  ⟨(show ∀ᶠ b in future, b ∈ Ioo (-1:ℝ) 0 from Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)<0)).mono
    fun _ h => edge_meas p hl eq q y a₀ v h.1.le,
    fun _ hc b _ _ => edge_vanish p hl eq q y a₀ v hc b, fun _ hd => by
      obtain ⟨M,t⟩ := edge_bound p hl eq q y a₀ v hd
      exact ⟨M,t.mono fun _ h c _ => h c⟩⟩

section
variable {n : ℕ} {G : Weight n} {δ h : ℝ} (hb : b<0) (hd : 0<δ)
  (hg : ∀ X, Order.acceptable X G) (u : ∀ a, Uniform (G a)) (j : Fin n) (w : ℝ) (a : Signs n)

variable {V : ℝ → Wave} (H : Small V)

lemma weight_scaled (hd : 0<δ) (hh : 0<h) (hh' : h≤1) (t : ℝ) :
    Rate.weight δ t true ≤ Rate.weight δ (h*t) true := by
  simp only [Rate.weight,ite_true,abs_mul,abs_of_pos hh,Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hh') hd.le

include hb hd hg u H in
theorem vanishes : Tendsto (fun h => final b δ G j w a (fun t => V (h*b) (h*t))) pos0 (𝓝 0) := by
  obtain ⟨M,m⟩ := H.bound _ (half_pos hd)
  have t := Mean.towards hb
  have i := Rate.outer_int hg u j w a hb hd
  have f := Rate.outer_int hg u j w a hb (half_pos hd)
  rw [show (0:ℂ) = ∫ _t, (0:ℂ) ∂Window.base (Span.past b) n by simp]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (f.norm.mul_const M) ?_
  · filter_upwards [t.eventually H.meas] with h ht
    exact i.aestronglyMeasurable.mul ((ht.comp_measurable
      (measurable_const.mul (measurable_pi_apply j))).aestronglyMeasurable)
  · filter_upwards [t.eventually m,Ioo_mem_nhdsGT one_pos] with h mh hh
    filter_upwards [Span.supp b hb] with x hx
    have g := Rate.pay j (half_pos hd) (show 2*(δ/2) ≤ δ by linarith) x true
    have r := g.trans (mul_le_mul_of_nonneg_left
      (weight_scaled (half_pos hd) hh.1 hh.2.le (x j)) (norm_nonneg _))
    have k := mh _ (mul_le_mul_of_nonneg_left (hx j (mem_univ _)) hh.1.le)
    simp only [Tilt.tilt,norm_mul]
    calc
      _ ≤ ‖Tilt.switch (δ/2) x‖ * Rate.weight (δ/2) (h*x j) true * ‖G a x‖ *
          ‖Bulk.power (Δ w) (x j)‖ * ‖V (h*b) (h*x j)‖ := by gcongr
      _ = ‖Tilt.switch (δ/2) x‖ * ‖G a x‖ * ‖Bulk.power (Δ w) (x j)‖ *
          (Rate.weight (δ/2) (h*x j) true * ‖V (h*b) (h*x j)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)
  filter_upwards [Span.supp b hb] with x hx
  have k := hx j (mem_univ _)
  simpa using (H.limit (x j) (k.trans_lt hb) b hb k).const_mul
    (Tilt.tilt δ G a x * Bulk.power (Δ w) (x j))
end


end MWZ.Tie

