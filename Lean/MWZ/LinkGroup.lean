module
public import MWZ.LinkVertex
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
variable {n : ℕ} {w : Cutoffs}
def vc (u : V) := ∀ s, Reg (u s)
lemma cK (i) : vc (K i) := fun b => (leg _ b).reg
lemma cU (S i) : vc (U S i) := fun b => (speed _ b).reg.const_mul _
lemma cG (S i j) : vc (G S i j) := fun b => (gradient i j b).reg.const_mul _
lemma cF (S q i) : vc (F S q i) := fun b => (oscGood _).1.mul
  (((cK i b).const_mul _).add ((cU S i b).const_mul _))
lemma cH (S q i j) : vc (H S q i j) := fun b => (oscGood _).1.mul
  ((((cK i b).const_mul _).mul (cK j b)).add ((cG S i j b).const_mul _))
lemma cT (S q i j k) : vc (T S q i j k) := fun b => (oscGood _).1.mul
  ((((cK i b).const_mul _).mul (cK j b)).mul (cK k b))
lemma point {t : Times n} (ht : t ∈ box w n) (i : Fin n) : t i < 0 :=
  (Dyson.conformal w).negative _ (ht i trivial)
lemma csite {f : V} (h : vc f) (i : Fin n) (s : Bool) (w : Cutoffs) :
    ContinuousOn (fun t : Times n => f s (t i)) (box w n) :=
  (h s).comp (continuous_apply i).continuousOn (fun _ ht => point ht i)
lemma cline (M : Model) {r : Vec} (h : 0 < mag r) (i j : Fin n) (s b : Bool) (w : Cutoffs) :
    ContinuousOn (fun t : Times n => lineD M r s (t i) b (t j)) (box w n) := by
  have hfree := BD.Schlafli.free h (Action.mu_pos M.principal).ne'
  have c : Reg (BD.Schlafli.mode (mag r) M.m) :=
    fun t ht => (hfree.d t ht).continuousAt.continuousWithinAt
  have ev (k : Fin n) : ContinuousOn (fun t : Times n => t k) (box w n) :=
    (continuous_apply k).continuousOn
  exact ((Dyson.conformal w).line_continuous c s b).comp
    ((ev i).prodMk (ev j))
    (fun _ ht => ⟨ht i trivial,ht j trivial⟩)

lemma Has.smul {f : Wave} {z : ℂ} (h : Has w z f) (c : ℂ) :
    Has w (c*z) (fun x => c*f x) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

lemma collapse {ι : Type} [Fintype ι] (J : ι → KernelF n) (B : KernelF n)
    (c : ℂ) (start : ι → ℂ)
    (h : ∀ i, start i = Window.sk (window w) (J i) ∧
      ∀ b, Integrable (J i b) (Window.base (window w) n))
    (e : ∀ b t, t ∈ box w n → ∑ i, J i b t = c*B b t) :
    ∑ i, start i = c * Window.sk (window w) B := by
  simp_rw [fun i => (h i).1]
  rw [← sk_scale]
  unfold Window.sk
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_finsetSum _ (fun i _ => (h i).2 b)]
  exact integral_congr_ae ((box_mem w).mono (e b))

def overall (M : Model) (i j k l : Vec) :=
  (M.α:ℂ)^2/(M.Λ:ℂ)^4 * W i * W j * W k * W l
def mom (i j k l : Vec) : Mom
| 0 => i
| 1 => j
| 2 => k
| _ => l
lemma okA {u0 u1 : V} {r1 : Vec} (M : Model) (w : Cutoffs)
    (h0 : vc u0) (h1 : vc u1)
    (hr1 : 0 < mag r1) :
    ok w (pathA u0 u1 (lineD M r1)) := by
  intro b
  exact ((((continuousOn_const.mul (csite h0 0 (b 0) w)).mul continuousOn_const).mul (csite h1 1 (b 1) w)).mul (cline M hr1 0 1 (b 0) (b 1) w))

lemma okB {u0 u1 u2 : V} {r1 r2 : Vec} (M : Model) (w : Cutoffs)
    (h0 : vc u0) (h1 : vc u1) (h2 : vc u2)
    (hr1 : 0 < mag r1) (hr2 : 0 < mag r2) :
    ok w (pathB u0 u1 u2 (lineD M r1) (lineD M r2)) := by
  intro b
  exact (((((((continuousOn_const.mul (csite h0 0 (b 0) w)).mul continuousOn_const).mul (csite h1 1 (b 1) w)).mul continuousOn_const).mul (csite h2 2 (b 2) w)).mul (cline M hr1 0 1 (b 0) (b 1) w)).mul (cline M hr2 1 2 (b 1) (b 2) w))

lemma okE {u0 u1 u2 : V} {r1 r2 : Vec} (M : Model) (w : Cutoffs)
    (h0 : vc u0) (h1 : vc u1) (h2 : vc u2)
    (hr1 : 0 < mag r1) (hr2 : 0 < mag r2) :
    ok w (pathE u0 u1 u2 (lineD M r1) (lineD M r2)) := by
  intro b
  exact (((((((continuousOn_const.mul (csite h0 1 (b 1) w)).mul continuousOn_const).mul (csite h1 0 (b 0) w)).mul continuousOn_const).mul (csite h2 2 (b 2) w)).mul (cline M hr1 1 0 (b 1) (b 0) w)).mul (cline M hr2 0 2 (b 0) (b 2) w))

lemma okC {u0 u1 u2 u3 : V} {r1 r2 r3 : Vec} (M : Model) (w : Cutoffs)
    (h0 : vc u0) (h1 : vc u1) (h2 : vc u2) (h3 : vc u3)
    (hr1 : 0 < mag r1) (hr2 : 0 < mag r2) (hr3 : 0 < mag r3) :
    ok w (pathC u0 u1 u2 u3 (lineD M r1) (lineD M r2) (lineD M r3)) := by
  intro b
  exact ((((((((((continuousOn_const.mul (csite h0 2 (b 2) w)).mul continuousOn_const).mul (csite h1 0 (b 0) w)).mul continuousOn_const).mul (csite h2 1 (b 1) w)).mul continuousOn_const).mul (csite h3 3 (b 3) w)).mul (cline M hr1 2 0 (b 2) (b 0) w)).mul (cline M hr2 0 1 (b 0) (b 1) w)).mul (cline M hr3 1 3 (b 1) (b 3) w))
end MWZ.Link
