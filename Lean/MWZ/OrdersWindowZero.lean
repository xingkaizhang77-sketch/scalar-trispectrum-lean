module
public import MWZ.OrdersWindowed
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.InIn Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Orders.Windowed
open MWZ.Spectrum (pos0)
open MWZ.Window MWZ.External

open ExchangeSurfaceMix MWZ.Attach

variable {p : Model} {P : Bool → Wave} {r m s : ℝ} {u du : Wave}
lemma initial (l : ℝ) (hu : Free r (Δ m) u du) (bd : BDData r s u du) (hm : m ≠ 0)
    (hr : 0 < r) (hs : s^2=1) (c : ℂ) :
    AtZero (ExchangeSurfaceMix.early l r s hs u c) := by
  obtain ⟨S,hS,b⟩ := density_bound l hu hm hs
  let K := SoftRetarded.past (-1) u (src l r s hs)
  apply root (early_control l hu bd hm hr hs c).cont (K:=‖c‖*(S+‖K‖))
  intro t ht
  rw [ExchangeSurfaceMix.early,norm_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast_mul ht.1.le, show (↑(3:ℕ):ℝ)*(1/2)=3/2 by norm_num,
    remPast,intervalIntegral.integral_symm]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg ht.1.le _)).trans
  rw [mul_add,norm_neg]
  refine add_le_add ?_ (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one ht.1.le ht.2
      (by norm_num)))
  rcases ht.2.eq_or_lt with eq|e
  · rw [eq,intervalIntegral.integral_same,norm_zero,mul_zero];exact hS
  simpa only [neg_neg] using ExchangeCharged.weighted_bound
    (show -t ∈ Ioo (-1:ℝ) 0 from ⟨neg_lt_neg e,neg_lt_zero.mpr ht.1⟩) hS b

theorem reserved (hp : Physical p P) (ha : p.α ≠ 0)
    (V : Vacuum r m) (eq : V.u = BD.Schlafli.mode r m) (hv : m^2=p.m^2) (a : Bool) :
    ∃ F G D E : Wave, Early p.l (-I*2*r) F ∧ Early p.l (I*2*r) G ∧ AtZero F ∧ AtZero G ∧ Late D ∧ Late E ∧
      ∀ (w : Cutoffs) (x : ℝ), x < 0 →
        lineMix p V w a x - conj (SoftRetarded.rescale r p.l (P (!a)) x) =
          V.u x * (F (-w.a) + D w.b) + V.v x * (G (-w.a) + E w.b) := by
  let c := 1 - d p
  have hm := nz hv
  obtain ⟨f,g,d₁,d₂⟩ := controlled p.l V hm c a
  refine ⟨P1 p.l V c,P2 p.l V c,D1 p.l V c a,D2 p.l V c a,f,g,
    initial p.l V.negative V.negData hm V.pos (by norm_num) c,
    initial p.l V.free V.posData hm V.pos (by norm_num) (-c),d₁,d₂,?_⟩
  intro w x hx
  have := SoftRetarded.path_limit.neBot
  have t := (independent_signed hp ha V eq hv a hx).const_sub (lineMix p V w a x)
  have e := (difference_zero p.l V hm c a x).const_sub (difference p.l V c a w x)
  rw [sub_zero] at e
  exact tendsto_nhds_unique t (e.congr (fun z => (finite p V a w z hx).symm))


end MWZ.Orders.Windowed
