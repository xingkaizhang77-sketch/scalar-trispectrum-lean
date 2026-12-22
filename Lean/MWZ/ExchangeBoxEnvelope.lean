module
public import MWZ.ExchangeBoxEnds

/-! Endpoint estimates before the soft measurement. In particular the
factor at the vertex attached to the soft line is the exact mixed mode,
including its source remainder. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.BD.Schlafli
open scoped Topology
@[expose] public noncomputable section
namespace MWZ.ExchangeBox
open MWZ.Window MWZ.Window.Late MWZ.External MWZ.Spectrum MWZ.Triad
open Clock.Bulk.SoftRetarded
open MWZ.Tilt (Degree)
variable {p : Model} {P : Bool → Wave} {x y L U V H m d D : ℝ}

lemma exact_bound (hp : Physical p P) (ha : p.α ≠ 0) (b : Bool) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ℝ, 1 ≤ L → ∀ x : ℝ, x<0 → ∀ k : ℝ, 0<k →
      ‖centered p b x k‖ ≤ A*L^2*r L x^6 := by
  obtain ⟨C,h⟩ := gap_bound p.l p.m p.c (hp.growth b) (hp.asymptote b)
  refine ⟨‖Triad.factor p p.m‖ + ‖Triad.factor p (-p.m)‖ + max C 0,by positivity,?_⟩
  intro L l x hx k hk
  have term (v : ℝ) : ‖tone v k * (Triad.factor p v * Bulk.power (Δ v) x)‖ ≤
      ‖Triad.factor p v‖*(L^2*r L x^6) := by
    rw [norm_mul,show ‖tone v k‖ = 1 from amp_unit _ hk,one_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (Tilt.power_norm v l hx) (norm_nonneg _)
  have w : ‖Bulk.power (3/2) x‖ ≤ L^2*r L x^6 := by
    simpa [Δ,ix] using Tilt.power_norm 0 l hx
  rw [resolve hp ha rfl b hx hk,softError_eq _ _ _ _ hk hx]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add (term _) (term _)))
    (mul_le_mul w ((h _ (mul_neg_of_pos_of_neg hk hx)).trans (le_max_left _ _))
      (norm_nonneg _) ((norm_nonneg _).trans w))).trans_eq (by ring)

lemma arm {f g : EndPt} (l : 0<L) (h : Hard L m H) (hh : 0≤H) {k : ℝ} (hk : 0<k)
    (hx : x ∈ Ico (-L) 0) (hy : y ∈ Ico (-L) 0) (v : 0≤V)
    (j : ∀ a, ‖f a‖ ≤ V*r L x^8) (w : Leaf (r L y) U g) (a : Bool) :
    ‖Window.Late.half m k x y f g a‖ ≤ 4*V*U*H*r L y^13*r L x^7 := by
  let F := fun b : Bool => if b=a then f a else 0
  have d (b : Bool) : ‖F b‖ ≤ V*r L x^8 := by
    unfold F
    split
    · exact j a
    · rw [norm_zero];positivity
  have z := (half_bound l h hh hk hx hy v d w).cancel
  cases a <;> simpa [Fintype.sum_bool,Window.Late.half,F] using z

def quartic (p : Model) (s : Bool) (k j : Vec) (t : ℝ) : EndPt :=
  fun a => ins p (.neutral s k j) a t * (Window.external k (!s) a t * Window.external j (!s) a t)

def qCost (p : Model) (L D C : ℝ) :=
  ‖(1-(p.c:ℂ))/(p.Λ:ℂ)^2‖*(L^2*(D^2+1))*C^2

lemma quartic_bound {C : ℝ} {k j : Vec} (l : 0<L) (hd : 0<d) (u : Window.Late.Legs L d D C)
    (h : Band d D k) (v : Band d D j) (hx : x ∈ Ico (-L) 0) (p : Model) (s a : Bool) :
    ‖quartic p s k j x a‖ ≤ qCost p L D C*r L x^8 := by
  have hc := u.pos
  have g : ‖if s then (scalar k j:ℂ) else 1‖ ≤ D^2+1 := by
    cases s
    · simp [sq_nonneg]
    · simp only [↓reduceIte,norm_real,Real.norm_eq_abs]
      exact (dotSize hd h v).trans (le_add_of_nonneg_right zero_le_one)
  unfold quartic
  rw [norm_mul,signedNorm,Window.factor,norm_mul,fac,norm_mul,norm_neg,norm_pow,norm_real,
    Real.norm_eq_abs,abs_of_neg hx.2,r4 l hx.2,norm_mul]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left g (by positivity)) (norm_nonneg _))
    (mul_le_mul (u.size _ h _ hx _ a) (u.size _ v _ hx _ a) (norm_nonneg _) hc)
    (by positivity) (by positivity)).trans
  exact le_of_eq (by unfold qCost; ring)

variable (R : Profile p)

def vCost (d D L : ℝ) := costV p L (legCost d D R.a R.b L)
def mCost (d D L : ℝ) := costM p L (legCost d D R.a R.b L)
def hCost (L : ℝ) := L^3*R.v^2
def eCost (d D L : ℝ) := qCost p L D (legCost d D R.a R.b L)

lemma degrees (d D : ℝ) :
    Degree 3 (vCost R d D) ∧ Degree 3 (mCost R d D) ∧ Degree 3 (hCost R) ∧
    Degree 6 (R.leftCost d D) ∧ Degree 6 (eCost R d D) := by
  let z := Degree.const
  have x := Degree.var
  have a : Degree 2 (legCost d D R.a R.b) :=
    (((z 2).mul ((z (1/(2*d^3)*(R.a+R.b)*D^2)).mul (x.pow 2))).add
      (((z (D^2)).mul x).mul (z (1/(2*d^3))))).add (z (1/(2*d^3)))
  have b : Degree 6 (R.leftCost d D) :=
    ((z _).mul ((z 2).mul (a.pow 2))).add ((z 2).mul
      ((((z _).mul (x.pow 2)).mul (z (D^2+1))).mul (a.pow 2)))
  exact ⟨((z _).mul x).mul a,((z _).mul a).add ((z 2).mul (((z _).mul x).mul a)),
    (x.pow 3).mul (z _),b,((z _).mul ((x.pow 2).mul (z (D^2+1)))).mul (a.pow 2)⟩

variable {K : Mom} {i j k : ℝ}
structure Band3 (d D : ℝ) (K : Mom) : Prop where
  lo : 0 < d
  hi : 0 < D
  x : Band d D (K 0)
  y : Band d D (K 1)
  z : Band d D (K 2)

lemma range3 (sh : Attach.Shape K i j k) : ∃ d D, Band3 d D K := by
  refine ⟨min i (min j k), max i (max j k),?_⟩
  have := sh.pr
  have := sh.pt
  have := sh.pu
  refine ⟨by positivity,by positivity,?_,?_,?_⟩ <;>
    simp only [Band,sh.R,sh.U,sh.T] <;> constructor <;> grind

end MWZ.ExchangeBox
