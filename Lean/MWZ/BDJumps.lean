module
public import MWZ.BDSources
/-! Integrate the cubic current on all three segments. The two interior
jumps give contact surfaces with the light field on each branch. -/
open Complex Filter Set MeasureTheory Clock Clock.Bulk Clock.Bulk.SK
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Original.Bridge.Raw
variable (P : MWZ.Window.Model) {r m : ℝ} (w : Cutoffs) (K : Kernel r (Δ m))
    (s t : Sign) (p : MWZ.Window.Vec)
def scale (m : ℝ) := factor (Δ m) P.c P.l / (2*Δ m)
def edge (m : ℝ) (U : Leg) (f v : Wave) (x : ℝ) :=
  -I * surface U (combined (Δ m) f v) x -
    scale P m * flux (Δ m) (power (Δ m)) U.f U.v f v x

def act (m : ℝ) (U : Leg) (H : Mode) :=
  measureVertex (currentAt P p 0 (-p) (lightMode U) (softLeg (Δ m) (ix P.l)) H)
def run (j : Region) (a b : ℝ) :=
  ∫ x in a..b, act P p m (leg r s) (raw P w K s t p j) x

theorem step (hm : m ≠ 0) (hp : MWZ.Window.mag p = r)
    (j : Region) {a b : ℝ} (ha : a < 0) (hb : b < 0)
    {F : Wave} (G : Sol r (Δ m) F) (hj : result P w K s t j = field P G.f G.v) :
    let U := leg r s
    run P w K s t p j a b = 1/(P.Λ:ℂ) * (
      edge P m U G.f G.v b - edge P m U G.f G.v a -
      scale P m * ((Cutoffs.mk a b ha hb).window 0 m).mass (U.f * F)) := by
  intro U
  have e : run P w K s t p j a b =
      1/(P.Λ:ℂ) * ∫ x in a..b, vertex U (Δ m) P.c P.l G.f G.v x := by
    rw [run,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have q := raw_eq P w K s t p hm hp x (InIn.negInterval ha hb hx) j
    rw [hj] at q
    have l : (raw P w K s t p j).val x = (field P G.f G.v).val x := q false
    have d : (raw P w K s t p j).dot x = (field P G.f G.v).dot x := q true
    have m₁ := cubic_action P p s.v s.sq (Δ m) G.f G.v x
    simp only [hp] at m₁
    refine Eq.trans ?_ m₁
    change act P p m (leg r s) (raw P w K s t p j) x = act P p m (leg r s) (field P G.f G.v) x
    simp only [act,measureVertex,current_eq,Original.current,grad,l,d]
  let b₀ := (Cutoffs.mk a b ha hb).window 0 m
  have k := Clock.Bulk.cut_eq b₀ U G (delta_ne m)
  dsimp only [Clock.Bulk.cut,Bulk.Window.edge,pinch] at k
  rw [e,current_ibp U P.c P.l G ha hb]
  have l := eq_sub_of_add_eq k
  dsimp only [b₀,Cutoffs.window] at l
  rw [l]
  simp only [edge,scale,factor,Cutoffs.window]
  ring

lemma joins {F G : Wave} (L : Sol r (Δ m) F) (R : Sol r (Δ m) G)
    (U : Leg) {x : ℝ} (hx : x < 0) {β : ℂ} (h : Join L R x β) :
    edge P m U L.f L.v x - edge P m U R.f R.v x =
      -scale P m * (power (Δ m) x * U.f x * β) := by
  have nx := ofReal_ne_zero.mpr hx.ne
  simp only [edge,flux,surface,combined,Pi.mul_apply,h.val,eq_add_of_sub_eq h.slope]
  field_simp
  ring

def pieceSum (T y : ℝ) :=
  run P w K s t p .early (-T) w.a + run P w K s t p .inside w.a w.b +
  run P w K s t p .late w.b y

def answer (r m : ℝ) (s : Sign) :=
  let U := leg r s
  let g (x : ℝ) := power (Δ m) x * U.f x * kick P r s x
  (-scale P m) * ((w.window 0 m).mass (U.f * src P r s) + (g w.b - g w.a))

theorem pieceSum_eq (hm : m ≠ 0) (hp : MWZ.Window.mag p = r)
    {T y : ℝ} (hT : 0 < T) (hy : y < 0) :
    let U := leg r s
    let L := before P w K s t
    let R := after P w K s t
    pieceSum P w K s t p T y = 1/(P.Λ:ℂ) * (answer P w r m s +
      edge P m U R.f R.v y - edge P m U L.f L.v (-T)) := by
  intro U L R
  let G := center P w K s t
  have i := joins P L G U w.ha (cuts P w K s t).1
  have j := joins P G R U w.hb (cuts P w K s t).2
  have z (c : Cutoffs) : (c.window 0 m).mass (U.f * 0) = 0 := by
    simp [Bulk.Window.mass]
  rw [pieceSum,step P w K s t p hm hp _ (neg_lt_zero.mpr hT) w.ha L rfl,
    step P w K s t p hm hp _ w.ha w.hb G rfl,step P w K s t p hm hp _ w.hb hy R rfl,
    z,z,eq_add_of_sub_eq i,eq_add_of_sub_eq j]
  dsimp only [answer,U]
  ring
end MWZ.Original.Bridge.Raw
