module
public import MWZ.BDTotal
public import MWZ.FiniteContourLine
public import MWZ.LinkVertex
import all MWZ.FiniteCollapsed
/-! Both late powers of either Wightman function on a single SK half.
No SK sum, endpoint subtraction or early-time limit here. -/
open Complex MeasureTheory Set Clock Clock.Bulk Clock.BD.Schlafli
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Split
open FiniteCollapsed
variable {n : ℕ} {s m x : ℝ} (w : Cutoffs)

def amp (s m : ℝ) (b u : Bool) : ℂ :=
  if b then term m (Modes.osc m s) u () else conj (term m (Modes.osc m s) (!u) ())

lemma power_decompose (hs : 0 < s) (hx : x < 0) (b : Bool) :
    psi s m b x = ∑ u : Bool, amp s m b u * Bulk.power (Δ (index m u)) x := by
  have p (y : ℝ) : Bulk.power (Δ y) x =
      Bulk.power (3/2) x * Modes.osc y (-x) := by
    rw [Link.phase_eq _ _ hx,Bulk.power,Δ,cpow_add _ _ (ofReal_ne_zero.mpr
      (neg_pos.mpr hx).ne')]
    rfl
  have r : conj (Bulk.power (3/2) x) = Bulk.power (3/2) x := by
    have e : Bulk.power (3/2) x = (↑((-x)^((3:ℝ)/2)):ℂ) := by
      rw [Bulk.power,ofReal_cpow (neg_pos.mpr hx).le];push_cast;rfl
    rw [e,conj_ofReal]
  have a (y : ℝ) : (↑(-s*x:ℝ):ℂ)^ix y = Modes.osc y s * Modes.osc y (-x) := by
    rw [neg_mul,← mul_neg,← phase_power y (mul_pos hs (neg_pos.mpr hx)),
      osc_mul _ hs (neg_pos.mpr hx)]
  have f (t : ℝ) : Modes.osc (-m) t = conj (Modes.osc m t) := by simp [Modes.osc,ix,← exp_conj]
  cases b <;> simp only [psi,approxMode,leading,a,Fintype.sum_bool,amp,term,index,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,p,f,map_mul,map_add,
    starRingEnd_self_apply,r] <;> ring

def moment (F : Weight n) (i : Fin n) (y : ℝ) (a : Signs n) :=
  ∫ t, F a t * Bulk.power (Δ y) (t i) ∂base (window w) n

lemma power_reg (y : ℝ) (i : Fin n) :
    ContinuousOn (fun t : Times n => Bulk.power (Δ y) (t i)) (box w n) :=
  (w.window 0 y).cs.comp (continuous_apply i).continuousOn
    (fun _ ht => (Dyson.conformal w).negative _ (ht i (mem_univ i)))

lemma half_split {F : Weight n} (i : Fin n) (a : Signs n)
    (h : ContinuousOn (F a) (box w n)) (hs : 0 < s) (b : Bool) :
    half w F i s m b a =
      ∑ u : Bool, amp s m b u * moment w F i (index m u) a := by
  unfold moment half
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  case hf => exact fun u _ => (on_box (h.mul (power_reg w (index m u) i))).const_mul _
  apply integral_congr_ae
  filter_upwards [box_mem w] with t ht
  rw [power_decompose (x := t i) hs ((Dyson.conformal w).negative _ (ht i (mem_univ i))),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma mix_reg (p : Model) (i j : Vec) (hj : 0 < mag j) (q y : Bool) (a : Signs 2) :
    ContinuousOn (mixed p i j q y a) (box w 2) :=
  ((((insertion_reg p a 0 .current).mul (insertion_reg p a 1 (.mixing q y))).mul
    (light_reg a 0 true i)).mul (light_reg a 1 y j)).mul (hard_reg p a 0 1 hj)

lemma direct_reg (p : Model) (i j : Vec) (q : Bool) (x : Option Bool) (a : Signs 1) :
    ContinuousOn (direct p i j q x a) (box w 1) :=
  (((continuousOn_const.mul (insertion_reg p a 0 (.charged q x i j))).mul
    (light_reg a 0 (timeFlag x) i))).mul (light_reg a 0 (timeFlag x) j)

lemma one (f : ℝ → ℂ) : (∫ t, f (t 0) ∂base (window w) 1) = ∫ t, f t ∂window w :=
  (measurePreserving_piUnique (X := fun _ : Fin 1 => ℝ) (fun _ => window w)).integral_comp' f

lemma two (f : ℝ → ℝ → ℂ)
    (hf : ContinuousOn (fun t : Times 2 => f (t 0) (t 1)) (box w 2)) :
    (∫ t, f (t 0) (t 1) ∂base (window w) 2) = ∫ x, ∫ y, f x y ∂window w ∂window w := by
  have h := measurePreserving_piFinTwo (α := fun _ => ℝ) (fun _ => window w)
  exact (h.integral_comp' (Function.uncurry f)).trans (integral_prod _ <|
    (h.integrable_comp_emb (MeasurableEquiv.piFinTwo _).measurableEmbedding).mp (on_box hf))
end MWZ.Window.Split
