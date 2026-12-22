module
public import MWZ.OrderEdge
/-! Move the subtraction inside the second time integral. No distribution
over a possibly nonintegrable summand is used. -/
open Complex Set MeasureTheory Clock Clock.Bulk
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Order
open MWZ.Window MWZ.Window.Split MWZ.FiniteCollapsed MWZ.Moving MWZ.Local
variable (w : Cutoffs) (p : Model) {u v : ℕ}
  {F : Weight u} {G : Weight v} (i : Fin u) (j : Fin v)

lemma joint (hf : acceptable w F) (hg : acceptable w G) (a : Signs u) (b : Signs v) :
    Integrable (fun z : Times u × Times v => G b z.2 *
      (F a z.1 * kernel p.m (a i) (z.1 i) (b j) (z.2 j)))
      ((base (window w) u).prod (base (window w) v)) := by
  let E := (box w u) ×ˢ (box w v)
  have hz : ∀ᵐ z ∂(base (window w) u).prod (base (window w) v), z ∈ E := by
    have l := (Measure.quasiMeasurePreserving_fst (μ := base (window w) u)
      (ν := base (window w) v)).ae (box_mem w)
    have r := (Measure.quasiMeasurePreserving_snd (μ := base (window w) u)
      (ν := base (window w) v)).ae (box_mem w)
    filter_upwards [l,r] with z x y using ⟨x,y⟩
  have hc (n : ℕ) : IsCompact (box w n) := isCompact_univ_pi fun _ => isCompact_Icc
  rw [← Measure.restrict_eq_self_of_ae_mem hz]
  apply ContinuousOn.integrableOn_compact ((hc u).prod (hc v))
  apply ((hg b).comp continuous_snd.continuousOn (fun _ (h : _ ∈ E) => h.2)).mul
  apply ((hf a).comp continuous_fst.continuousOn (fun _ (h : _ ∈ E) => h.1)).mul
  let M := fun z : Times u × Times v => (![z.1 i,z.2 j] : Times 2)
  have c : Continuous M := by
    apply continuous_pi
    intro r
    fin_cases r
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  have d : MapsTo M E (box w 2) := by
    intro z h r _
    fin_cases r
    · exact h.1 i (mem_univ _)
    · exact h.2 j (mem_univ _)
  apply ((reg w p.m false ![a i,b j] 0 1).comp c.continuousOn d).congr
  intro z _
  exact (change_order p.m false (a i) (b j) (z.1 i) (z.2 j)).symm

lemma outer_integrable (hf : acceptable w F) (hg : acceptable w G) (b : Signs v) :
    Integrable (fun y => G b y * act w p.m F i (b j) (y j)) (base (window w) v) := by
  simp only [act,Finset.mul_sum,← integral_const_mul]
  exact integrable_finsetSum _ fun a _ => (joint w p i j hf hg a b).integral_prod_right

variable {k l r s : Vec} (hk : 0 < mag k) (hl : 0 < mag l) (hr : 0 < mag r) (hs : 0 < mag s)
    (q : Bool) (x z : Tag)

include hk hl in
lemma inside_int (hg : acceptable w G) (b : Signs v) :
    Integrable (fun y => G b y * inside w p k l q x (b j) (y j)) (base (window w) v) := by
  rcases x with a|⟨_|_,y⟩
  · exact outer_integrable w p 0 j (direct_reg w p k l q a) hg b
  · exact outer_integrable w p 0 j (mix_reg w p k l hl q y) hg b
  · exact outer_integrable w p 0 j (mix_reg w p l k hk q y) hg b

include hk hl in
lemma minus (hg : acceptable w G) :
    against w G j (inside w p k l q x - field w p k l q x) =
      against w G j (inside w p k l q x) - against w G j (field w p k l q x) := by
  rw [against,against,against,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_sub (inside_int w p j hk hl q x hg b) (moment_integral w p k l q x j hg b)]
  simp only [Pi.sub_apply,mul_sub]

include hk hl hr hs in
lemma difference :
    outsideTag w p r s (!q) z (inside w p k l q x - field w p k l q x) =
    outsideTag w p r s (!q) z (inside w p k l q x) -
    outsideTag w p r s (!q) z (field w p k l q x) := by
  rcases z with a|⟨_|_,y⟩
  · exact minus w p 0 hk hl q x (direct_reg w p r s (!q) a)
  · exact minus w p 0 hk hl q x (mix_reg w p r s hs (!q) y)
  · exact minus w p 0 hk hl q x (mix_reg w p s r hr (!q) y)

def adjusted (K : Mom) := earlierEnd w p K - edgeEnd w p K

theorem subtract {K : Mom} {d D : ℝ} (hd : 0 < d) (hk : Late.HardBand d D K)
    : entry w p K (earlierEnd w p K) - entry w p K (edgeEnd w p K) =
      entry w p K (adjusted w p K) := by
  have h (n : ℕ) (hn : n < 4) := hd.trans_le (hk n hn).1
  simp only [entry,adjusted,earlierEnd,edgeEnd,Pi.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => ?_
  exact (difference w p (h 0 (by decide)) (h 1 (by decide))
    (h 2 (by decide)) (h 3 (by decide)) b x z).symm
end MWZ.Order
