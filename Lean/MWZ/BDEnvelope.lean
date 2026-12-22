module
public import MWZ.BDGlobal
/-! Keep the dependence on the past cutoff explicit. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli QFT.InIn
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Window.Late
variable {L s m D d : ℝ}

lemma volumeOne (l : 0 < L) : (∫ t, r L t^13 ∂entire L) = 4 / L^3 := by
  unfold entire
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold Dyson.scale;fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : (∫ t in Ico (-L) 0, (ENNReal.ofReal (Dyson.scale t ^ 4)).toReal • r L t^13) =
      ∫ t in Ico (-L) 0, (L^((13:ℝ)/4))⁻¹*(-t)^(-(3/4:ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro t ht
    have hp := neg_pos.mpr ht.2
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity),r,← Real.rpow_mul_natCast (by positivity),
      Real.div_rpow hp.le l.le,show (1:ℝ)/4*↑(13:ℕ) = 13/4 by norm_num,
      show -(3/4:ℝ) = 13/4 - ↑(4:ℕ) by norm_num,Real.rpow_sub_natCast hp.ne',Dyson.scale,smul_eq_mul]
    ring
  rw [e,← integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr l.le),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (fun t : ℝ => t^(-(3/4:ℝ))),
    integral_rpow (Or.inl (by norm_num))]
  norm_num
  rw [show (13:ℝ)/4=1/4+↑(3:ℕ) by norm_num, Real.rpow_add_natCast l.ne']
  have j := Real.rpow_pos_of_pos l (1/4:ℝ)
  field_simp

lemma volumeCost (l : 0 < L) (U : ℝ) (n : ℕ) :
    normCost L U n = U*(4/L^3)^n := by
  unfold normCost majorant base
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun t : ℝ => r L t^13)]
  simp [volumeOne l,div_pow]

structure Profile (p : Model) where
  a : ℝ
  b : ℝ
  e : ℝ
  v : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  he : 0 ≤ e
  hv : 0 ≤ v
  j : JetBound true a
  k : JetBound false b
  h : GlobalModes p.m e v

theorem available (p : Model) : Nonempty (Profile p) := by
  have hm : p.m ≠ 0 := (Action.mu_pos p.principal).ne'
  obtain ⟨a,ha,j⟩ := all_unit true
  obtain ⟨b,hb,k⟩ := all_unit false
  obtain ⟨e,he,u⟩ := global_quad hm
  obtain ⟨v,hv,w⟩ := global_bound hm
  exact ⟨a,b,e,v,ha,hb,he,hv,j,k,u,w⟩

namespace Profile
variable {p : Model} (R : Profile p)
def leftCost (d D L : ℝ) := costA p L D (legCost d D R.a R.b L)
def armCost (d D L : ℝ) :=
  let C := legCost d D R.a R.b L
  4*costV p L C*costM p L C*(L^3*R.v^2)
def softCost (L : ℝ) := L^3*R.e*R.v*L^2
def aCost (d D L : ℝ) := 16*(R.leftCost d D L)^2*R.softCost L
def bCost (d D L : ℝ) := 8*R.leftCost d D L*R.armCost d D L*R.softCost L
def cCost (d D L : ℝ) := 4*(R.armCost d D L)^2*R.softCost L

theorem inputs (l : 0 < L) (hd : 0 < d) (hD : 0 < D) (ps : 0 < s) :
    0 ≤ R.aCost d D L ∧ 0 ≤ R.bCost d D L ∧ 0 ≤ R.cCost d D L ∧
    Covers p L d D s (R.aCost d D L) (R.bCost d D L) (R.cCost d D L) := by
  let C := legCost d D R.a R.b L
  have hc : Legs L d D C := all_legs R.ha R.j R.hb R.k l hd hD
  let H := L^3*R.v^2
  have hh : 0 ≤ H := by unfold H; positivity
  have h := all_hard R.h R.hv l
  let E := L^3*R.e*R.v*L^2
  have he : 0 ≤ E := by have := R.he; have := R.hv;unfold E;positivity
  have hS := all_soft R.h R.he R.hv l ps
  let A₀ := costA p L D C
  let B₀ := 4*costV p L C*costM p L C*H
  have c := hc.pos
  have a₀ : 0 ≤ A₀ := by unfold A₀ costA;positivity
  have b₀ : 0 ≤ B₀ := by unfold B₀ costV costM;positivity
  change 0 ≤ 16*A₀^2*E ∧ 0 ≤ 8*A₀*B₀*E ∧ 0 ≤ 4*B₀^2*E ∧
    Covers p L d D s (16*A₀^2*E) (8*A₀*B₀*E) (4*B₀^2*E)
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  have leaf {k j : Vec} (u : Band d D k) (v : Band d D j) (q : Bool) (e : Option Bool)
      {t : ℝ} (ht : t ∈ Ico (-L) 0) :
      Endpoint (r L t) A₀ (direct p q e k j t) :=
    (direct_ok l hd hc u v ht p q e).endpt (rp l ht.2).le (ru l ht)
  have pair {k j : Vec} (u : Band d D k) (v : Band d D j) (q e : Bool)
      {x y : ℝ} (hx : x ∈ Ico (-L) 0) (hy : y ∈ Ico (-L) 0) :
      Endpoint (r L x) (B₀*r L y^13)
        (half p.m (mag j) x y (mid p k x) (mix p q e j y)) :=
    half_bound l h hh (hd.trans_le v.1) hx hy (by unfold costV; positivity)
      (mid_ok l hc u hx p) (mix_ok l hc v hy p q e)
  constructor
  · intro k j q e f t ht
    rw [kernelA,norm_mul,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
    apply (mul_le_mul_of_nonneg_left (join_bound l hS he (ht 0) (ht 1)
      (leaf (j 0 (by decide)) (j 1 (by decide)) q e (ht 0))
      (leaf (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1))) (by norm_num : (0:ℝ) ≤ 4)).trans
    exact le_of_eq (by simp [Fin.prod_univ_succ];ring)
  · intro k j q e f t ht
    rw [kernelB,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    apply (mul_le_mul_of_nonneg_left (join_bound l hS he (ht 0) (ht 1)
      (leaf (j 0 (by decide)) (j 1 (by decide)) q e (ht 0))
      (pair (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1) (ht 2))) (by norm_num : (0:ℝ) ≤ 2)).trans
    exact le_of_eq (by simp [Fin.prod_univ_succ];ring)
  · intro k j q e f t ht
    rw [kernelC]
    apply (join_bound l hS he (ht 0) (ht 1)
      (pair (j 0 (by decide)) (j 1 (by decide)) q e (ht 0) (ht 2))
      (pair (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1) (ht 3))).trans
    exact le_of_eq (by simp [Fin.prod_univ_succ];ring)

theorem all_classes (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (l : 0 < L) (hd : 0 < d) (hD : 0 < D) (ps : 0 < s) :
    Classes l p d D s (normCost L (R.aCost d D L) 2)
      (normCost L (R.bCost d D L) 3) (normCost L (R.cCost d D L) 4) := by
  obtain ⟨_,_,_,f,v,h,_,_,_⟩ := from_action p g pot hg
  have eq := ((Action.settles h.1 p.scale_pos p.principal h.2.1).2.2.2 h.2.2).1
  have bg : f 0 = p.BG := by rw [eq]; simp [driven,Model.BG,Model.m]
  have e := (R.inputs l hd hD ps).2.2.2
  constructor
  · intro k band he q x y
    subst s
    apply control l ps (regA p k q x y) (e.a k band q x y)
    intro w
    have eq : rhsA p k q x y = fun a t => weightA p k q x y a t *
        Dline (mode (mag (k 0+k 1)) p.m) a t 0 1 := by
      funext a t
      rfl
    unfold segment
    rw [← bg,(diagramA h w k q x y ps).equality,eq]
  · intro k band he q x y
    subst s
    have h₃ := hd.trans_le (band 3 (by decide)).1
    apply control l ps (regB p k q x y h₃) (e.b k band q x y)
    intro w
    have eq : rhsB p k q x y = fun a t => weightB p k q x y a t *
        Dline (mode (mag (k 0+k 1)) p.m) a t 0 1 := by
      funext a t
      unfold rhsB weightB prop; ring
    unfold segment
    rw [← bg,(diagramB h w k q x y ⟨ps,h₃⟩).equality,eq]
  · intro k band he q x y
    subst s
    have h₁ := hd.trans_le (band 1 (by decide)).1
    have h₃ := hd.trans_le (band 3 (by decide)).1
    apply control l ps (regC p k q x y h₁ h₃) (e.c k band q x y)
    intro w
    have eq : rhsC p k q x y false = fun a t => weightC p k q x y a t *
        Dline (mode (mag (k 0+k 1)) p.m) a t 0 1 := by
      funext a t
      simp only [rhsC,weightC,prop,Bool.false_eq_true,↓reduceIte,add_zero]; ring
    unfold segment
    rw [← bg,(diagramC h w k q x y false ⟨ps,h₁,h₃,by simp⟩).equality,eq]

def cap (d D L : ℝ) :=
  98*(R.aCost d D L*4^2 + (R.bCost d D L*4^3 + R.cCost d D L*4^4))

theorem global (g : Action.Grad) (pot : Wave) (hg : g 0 = -1)
    (l : 0 < L) (lo : 1 ≤ L) (hd : 0 < d) (hD : 0 < D) (ps : 0 < s) {k : Mom}
    (j : HardBand d D k) (mom : k 0+k 1+(k 2+k 3)=0) (eq : mag (k 0+k 1)=s) :
    EstimateAll l s (R.cap d D L) (residual p k s) := by
  have a := sum_entries (R.all_classes g pot hg l hd hD ps) j mom eq collapsed (by rfl)
  rw [sizes.1] at a
  obtain ⟨u,v,w,_⟩ := R.inputs l hd hD ps
  have z : 4/L^3 ≤ (4:ℝ) := div_le_self (by norm_num) (one_le_pow₀ lo)
  have bound {X : ℝ} (hx : 0 ≤ X) (n : ℕ) : normCost L X n ≤ X*4^n := by
    rw [volumeCost l]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z _) hx
  have t : (↑(98:ℕ):ℝ) * max (normCost L (R.aCost d D L) 2)
      (max (normCost L (R.bCost d D L) 3) (normCost L (R.cCost d D L) 4)) ≤ R.cap d D L := by
    rw [cap]
    norm_num only [Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have eu := bound u 2
    have ev := bound v 3
    have ew := bound w 4
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have e := mul_le_mul_of_nonneg_right t (sq_nonneg s)
  obtain ⟨x,hx,kx⟩ := a.exists_limit
  exact ⟨fun b hb => (a.uniform b hb).trans e, x, hx, kx.trans e⟩
end Profile
end MWZ.Window.Late
