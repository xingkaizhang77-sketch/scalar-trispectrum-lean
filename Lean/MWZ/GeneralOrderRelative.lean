module
public import MWZ.GeneralProjection

/-! The ordered commutator at the physical quartet. The two opposite
powers share one time scale, for every pair of hard magnitudes. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.GeneralOrder
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Order MWZ.Moving

variable (w : Cutoffs) (p : Model) {t x : ℝ}

def relative (v t x : ℝ) := ((-t : ℝ) : ℂ)^3 * ((x/t : ℝ) : ℂ) ^ Δ v

lemma ratio (hx : x<0) (ht : t<0) (e : t≤x) : x/t ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos_of_neg_of_neg hx ht,(div_le_one_of_neg ht).mpr e⟩

lemma paired (v : ℝ) (hx : x<0) (ht : t<0) :
    Bulk.power (Δ (-v)) t * Bulk.power (Δ v) x = relative v t x := by
  have a := neg_pos.mpr ht
  have z : Δ (-v) + Δ v = (3:ℂ) := by simp [Δ,ix]; ring
  conv_lhs =>
    arg 2
    rw [Bulk.power,show -x = -t*(x/t) by field_simp [ht.ne],ofReal_mul,
      mul_cpow_ofReal_nonneg a.le (div_pos_of_neg_of_neg hx ht).le]
  rw [Bulk.power,← mul_assoc,← Complex.cpow_add _ _ (ofReal_ne_zero.mpr a.ne'),
    z,relative,show (3:ℂ) = ↑(3:ℕ) by norm_num,cpow_natCast]

lemma common_scale (v : ℝ) (hx : x<0) (ht : t<0) {r : ℝ} (hr : 0<r) :
    Bulk.power (Δ (-v)) (r*t) * Bulk.power (Δ v) (r*x) =
      (r:ℂ)^3 * relative v t x := by
  rw [paired v (mul_neg_of_pos_of_neg hr hx) (mul_neg_of_pos_of_neg hr ht),
    relative,relative,mul_div_mul_left _ _ hr.ne',← mul_neg,ofReal_mul,mul_pow,mul_assoc]

def retarded (a : Bool) (x : ℝ) (b : Bool) (t : ℝ) : ℂ :=
  if a=b ∧ t<x then MWZ.sign a * ∑ u : Bool,
    (-deltaWeight p.m 1 u u) * relative (index p.m u) t x else 0

theorem retarded_eq (a b : Bool) (hx : x<0) (ht : t<0) :
    Order.kernel p.m a x b t = retarded p a x b t := by
  unfold Order.kernel retarded
  rw [Order.jump_eq p hx ht]
  simp only [basis,mul_right_comm,← paired _ hx ht]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

def applyInside {n : ℕ} (F : Weight n) (i : Fin n) (b : Bool) (t : ℝ) :=
  ∑ a : Signs n, ∫ x, F a x * retarded p (a i) (x i) b t ∂base (window w) n

lemma apply_eq {n : ℕ} (F : Weight n) (i : Fin n) (b : Bool) (ht : t<0) :
    act w p.m F i b t = applyInside w p F i b t := by
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  filter_upwards [box_mem w] with x hx
  rw [retarded_eq p (a i) b ((hx i (mem_univ _)).2.trans_lt w.hb) ht]

def inner (i j : Vec) (q : Bool) : Tag → Bool → Wave
  | .inl x => applyInside w p (Split.direct p i j q x) 0
  | .inr (false,y) => applyInside w p (Split.mixed p i j q y) 0
  | .inr (true,y) => applyInside w p (Split.mixed p j i q y) 0

def wedge (K : Mom) := entry w p K (inner w p (K 0) (K 1))

lemma wedge_eq (K : Mom) : entry w p K (earlierEnd w p K) = wedge w p K := by
  unfold wedge Order.entry
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun i _ => ?_
  have h (b : Bool) (t : ℝ) (ht : t ∈ Icc w.a w.b) :
      earlierEnd w p K q z b t = inner w p (K 0) (K 1) q z b t := by
    rcases z with y|⟨_|_,y⟩
    · exact apply_eq w p (Split.direct p (K 0) (K 1) q y) 0 b (ht.2.trans_lt w.hb)
    · exact apply_eq w p (Split.mixed p (K 0) (K 1) q y) 0 b (ht.2.trans_lt w.hb)
    · exact apply_eq w p (Split.mixed p (K 1) (K 0) q y) 0 b (ht.2.trans_lt w.hb)
  rcases i with y|⟨_|_,y⟩ <;> exact against_congr w _ _ h

lemma order_eq {d D : ℝ} {K : Mom} (hd : 0<d) (cfg : GeneralDiff.Config d D K) :
    General.ordered w p K = wedge w p (sortedMom K) - General.extra w p K := by
  have z (ord : mag (K 0)+mag (K 1) ≤ mag (K 2)+mag (K 3)) :
      sortedMom K = K := ite_eq_right (by simp [flipAt,not_lt.mpr ord])
  rw [General.ordered,← wedge_eq]
  rcases lt_trichotomy (mag (K 0)+mag (K 1)) (mag (K 2)+mag (K 3)) with e|e|e
  · rw [z e.le,ite_eq_right e.ne,add_zero,ledger w p hd cfg.1 cfg.2.1 e]
  · rw [z e.le,ite_eq_left e,tie_ledger w p hd cfg.1 cfg.2.1 e]
  · have f : flipAt K = true := decide_eq_true e
    rw [sortedMom,ite_eq_left f,ite_eq_right e.ne',add_zero,reverse_ledger w p hd cfg.1 cfg.2.1 e]
end MWZ.GeneralOrder
