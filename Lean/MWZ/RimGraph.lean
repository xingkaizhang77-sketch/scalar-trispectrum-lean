module
public import MWZ.RimKernel
open Complex Filter Set MeasureTheory Clock Clock.Bulk
open Clock.BD.Schlafli (mode)
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Rim
open MWZ.Window MWZ.Window.Late

variable {L s D d : ℝ} {p : Model}
def ca (R : Profile p) (d D L : ℝ) := L^2*(8*R.leftCost d D L^2*(L^3*R.v^2))
def cb (R : Profile p) (d D L : ℝ) := L^2*(4*R.leftCost d D L*R.armCost d D L*(L^3*R.v^2))
def cc (R : Profile p) (d D L : ℝ) := L^2*(2*R.armCost d D L^2*(L^3*R.v^2))

theorem graphs (R : Profile p) (l : 0<L) (hd : 0<d) (hD : 0<D) (ps : 0<s)
    {k : Mom} (j : HardBand d D k) (q : Bool) :
    (∀ e f, Major L p.m s (ca R d D L) (weightA p k q e f) 0 1) ∧
    (∀ e f, Major L p.m s (cb R d D L) (weightB p k q e f) 0 1) ∧
    (∀ e f, Major L p.m s (cc R d D L) (weightC p k q e f) 0 1) := by
  let C := legCost d D R.a R.b L
  have hc : Window.Late.Legs L d D C := all_legs R.ha R.j R.hb R.k l hd hD
  let H := L^3*R.v^2
  have hh : 0 ≤ H := by unfold H; positivity
  have h := all_hard R.h R.hv l
  let A₀ := costA p L D C
  let B₀ := 4*costV p L C*costM p L C*H
  have c := hc.pos
  have leaf {k j : Vec} (u : Band d D k) (v : Band d D j) (q : Bool) (e : Option Bool)
      {t : ℝ} (ht : t ∈ Ico (-L) 0) :
      Endpoint (r L t) A₀ (Window.Late.direct p q e k j t) :=
    (direct_ok l hd hc u v ht p q e).endpt (rp l ht.2).le (ru l ht)
  have pair {k j : Vec} (u : Band d D k) (v : Band d D j) (q e : Bool)
      {x y : ℝ} (hx : x ∈ Ico (-L) 0) (hy : y ∈ Ico (-L) 0) :
      Endpoint (r L x) (B₀*r L y^13)
        (half p.m (mag j) x y (mid p k x) (Window.Late.mix p q e j y)) :=
    half_bound l h hh (hd.trans_le v.1) hx hy (by unfold costV; positivity)
      (mid_ok l hc u hx p) (mix_ok l hc v hy p q e)
  have gain {k j : Vec} (u : Band d D k) (v : Band d D j) (q e : Bool)
      {x y : ℝ} (hx : x ∈ Ico (-L) 0) (hy : y ∈ Ico (-L) 0) :
      Boost L x y (B₀*r L y^13)
        (half p.m (mag j) x y (mid p k x) (Window.Late.mix p q e j y)) :=
    outer l h hh (hd.trans_le v.1) hx hy (by unfold costV; positivity)
      (mid_ok l hc u hx p) (mix_ok l hc v hy p q e)
  refine ⟨?_,?_,?_⟩
  · intro e f t ht
    obtain ⟨u,hu⟩ := max_coord t
    have a := leaf (j 0 (by decide)) (j 1 (by decide)) q e (ht 0)
    have b := leaf (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1)
    have e₀ := weighted l h hh ps (ht 0) (ht 1) a b (ht u).2 (by
      fin_cases u
      · exact Or.inl (center l (ht 0) a)
      · exact Or.inr (center l (ht 1) b)
      )
    rw [kernelA,hu,norm_mul,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num,mul_left_comm (‖t u‖^2)]
    apply (mul_le_mul_of_nonneg_left e₀ (by norm_num : (0:ℝ)≤4)).trans
    exact le_of_eq (by simp [ca,Profile.leftCost,A₀,C,majorant,Fin.prod_univ_succ];ring)
  · intro e f t ht
    obtain ⟨u,hu⟩ := max_coord t
    have a := leaf (j 0 (by decide)) (j 1 (by decide)) q e (ht 0)
    have b := pair (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1) (ht 2)
    have e₀ := weighted l h hh ps (ht 0) (ht 1) a b (ht u).2 (by
      fin_cases u
      · exact Or.inl (center l (ht 0) a)
      · exact Or.inr (center l (ht 1) b)
      · exact Or.inr (gain (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1) (ht 2))
      )
    rw [kernelB,hu,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,mul_left_comm (‖t u‖^2)]
    apply (mul_le_mul_of_nonneg_left e₀ (by norm_num : (0:ℝ)≤2)).trans
    exact le_of_eq (by simp [cb,Profile.leftCost,Profile.armCost,A₀,B₀,C,H,majorant,Fin.prod_univ_succ];ring)
  · intro e f t ht
    obtain ⟨u,hu⟩ := max_coord t
    have a := pair (j 0 (by decide)) (j 1 (by decide)) q e (ht 0) (ht 2)
    have b := pair (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1) (ht 3)
    have e₀ := weighted l h hh ps (ht 0) (ht 1) a b (ht u).2 (by
      fin_cases u
      · exact Or.inl (center l (ht 0) a)
      · exact Or.inr (center l (ht 1) b)
      · exact Or.inl (gain (j 0 (by decide)) (j 1 (by decide)) q e (ht 0) (ht 2))
      · exact Or.inr (gain (j 2 (by decide)) (j 3 (by decide)) (!q) f (ht 1) (ht 3))
      )
    rw [kernelC,hu]
    apply e₀.trans
    exact le_of_eq (by simp [cc,Profile.armCost,B₀,C,H,majorant,Fin.prod_univ_succ];ring)

end MWZ.Rim
