module
public import Clock.SharedWave

/-! The two signed mass indices of the hard four-point vertex. The
energy equation is solved at fixed parameters without dividing by the
contact response, which may vanish when the two frequencies coincide.
All statements keep the strict, nondegenerate momentum triangle. -/
open Complex Filter Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn Energy

variable {l m p q r t u : ℝ}

lemma finite_ode (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : r < p+q)
    (n : ℝ) (hn : n*m ≠ 0) :
    Evaluates (mixedLine (n*l) (n*m) p q r) (abel (mixedLine (n*l) (n*m) p q r)) ∧
    ∃ X Z : ℂ, Closure m r (p+q) n
      (Energy.source (l-m) r n (pref (n*(l-m)) p q r)) X ∧
      Endpoint m (l-m) r (p+q) n (pref (n*(l-m)) p q r) X Z ∧
      abel (mixedLine (n*l) (n*m) p q r) = -2*I*responseY p q X Z := by
  let V := BD.Schlafli.vacuum hr (neg_ne_zero.mpr hn)
  have contact : Stable r (p+q) (fun e a x => observation (energyContact (n*l) p q V.kernel x) e a)
      (sourceAt (n*(l-m)) p q r) := by
    obtain ⟨J,c,d⟩ := uniform_energy_source (n*l) p q V.kernel hp hq hr
    refine ⟨J,c,d.congr_right ?_⟩
    intro x _
    simp only [sourceAt,pref,Energy.A,← sub_eq_add_neg,← mul_sub,ofReal_div,
      ofReal_add,ofReal_mul,ofReal_pow]
  have b := boundary (n*l) p q V (neg_ne_zero.mpr hn)
  obtain ⟨X,Z,hX,hZ,c,z⟩ := stable_endpoint hr ha (Z := field (n*l) p q V.kernel 3)
    (stable_ode V.kernel hp hq hr contact b)
    (fun e a _ h s x _ => observation_deriv _ _ _ _ 2 e a x h s)
  have e := (read_leg (n*l) p q V.kernel hX hZ).2
  rw [mixedLine,dite_eq_left ⟨hr,hn⟩,abel_eq e]
  exact ⟨e,X,Z,c,z,rfl⟩

theorem mixedLine_finite (hm : m ≠ 0) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : r < p+q) : Evaluates (mixedLine l m p q r) (abel (mixedLine l m p q r)) := by
  simpa only [one_mul] using (finite_ode (l := l) hp hq hr ha 1
    (by simpa using hm : 1*m ≠ 0)).1

lemma sum_finite (hm : m ≠ 0)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Evaluates (triangleLine l m r t u)
      (abel (mixedLine l m t u r) + abel (mixedLine l m u r t) + abel (mixedLine l m r t u)) :=
  ((mixedLine_finite (l := l) hm ht hu hr (by linarith)).add
    (mixedLine_finite hm hu hr ht (l := l) (by linarith))).add
    (mixedLine_finite hm hr ht hu (l := l) (by linarith))

theorem triangleLine_finite (hm : m ≠ 0)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Evaluates (triangleLine l m r t u) (abel (triangleLine l m r t u)) := by
  have e := sum_finite (l := l) hm hr ht hu hs ar at' au
  rw [abel_eq e]
  exact e

private lemma read_mixed_finite (hm : m ≠ 0)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : r < p+q) :
    Reads (integral l p q (BD.Schlafli.vacuum hr (neg_ne_zero.mpr hm)).kernel)
      (abel (mixedLine l m p q r)) := by
  refine ⟨regular_integral _ _ _ _,?_⟩
  have e := mixedLine_finite (l := l) hm hp hq hr ha
  simp only [mixedLine,dite_eq_left (And.intro hr hm)] at e ⊢
  exact e

section
variable (l m r t u : ℝ) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hm : m ≠ 0)
    (d h : ℂ) (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1)

/-- Same finite integrands as `triangleJoint`, with signed mass index. -/
def triangleJointFinite (c : Cutoffs) : Four :=
  let ne := neg_ne_zero.mpr hm
  let D := (BD.Schlafli.vacuum hr ne).kernel
  let E := (BD.Schlafli.vacuum ht ne).kernel
  let F := (BD.Schlafli.vacuum hu ne).kernel
  let v := Triangle.signed d h hh D E F c
  (v.1,v.2.1,Triangle.graphE d h D E F l c,v.2.2.2)

/-- Full mixed propagator and outer neutral integrations before reduction. -/
def triangleIntegralsFinite : Cutoffs → Four :=
  let ne := neg_ne_zero.mpr hm
  Triangle.fullGraphs d h (BD.Schlafli.vacuum hr ne) (BD.Schlafli.vacuum ht ne)
    (BD.Schlafli.vacuum hu ne) l

lemma triangleJointFinite_pos (hp : 0 < m) :
    triangleJointFinite l m r t u hr ht hu hp.ne' d h hh =
    triangleJoint l m r t u hr ht hu hp d h hh := rfl

lemma triangleIntegralsFinite_pos (hp : 0 < m) :
    triangleIntegralsFinite l m r t u hr ht hu hp.ne' d h =
    triangleIntegrals l m r t u hr ht hu hp d h := rfl

end

theorem read_triangleJoint_finite (hm : m ≠ 0)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1)
    (d h : ℂ) (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1) :
    ReadsFour (triangleJointFinite l m r t u hr ht hu hm d h hh)
      (route d l (ix l) (Δ (-m)) h (Q (l-m) r t u) (abel (triangleLine l m r t u))) := by
  have ne := neg_ne_zero.mpr hm
  let D := BD.Schlafli.vacuum hr ne
  let E := BD.Schlafli.vacuum ht ne
  let F := BD.Schlafli.vacuum hu ne
  have hi : Reads (Triangle.lines l D.kernel E.kernel F.kernel)
      (abel (triangleLine l m r t u)) := by
    rw [abel_eq (sum_finite hm hr ht hu hs ar at' au)]
    exact ((read_mixed_finite (l := l) hm ht hu hr (by linarith)).add
      (read_mixed_finite (l := l) hm hu hr ht (by linarith))).add
      (read_mixed_finite (l := l) hm hr ht hu (by linarith))
  obtain ⟨a,b,e,c⟩ := Triangle.read_signed d h hh D.kernel E.kernel F.kernel hr ht hu hs hi
  refine ⟨a,b,?_,c⟩
  have f := Triangle.read_jointSurface l t u D ne (by linarith) d h
    (read_edge₂ l t u D ne (by linarith))
  have g := Triangle.read_jointSurface l u r E ne (by linarith) d h
    (read_edge₂ l u r E ne (by linarith))
  have j := Triangle.read_jointSurface l r t F ne (by linarith) d h
    (read_edge₂ l r t F ne (by linarith))
  have z := e.add (((f.add g).add j).scale (I*Bulk.quartic d))
  simp only [add_zero,mul_zero] at z
  convert z using 1
  ext k : 1
  simp only [triangleJointFinite,Triangle.fix_joint,Triangle.correction,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,D,E,F]
  ring

theorem read_triangle_integrals_finite (hm : m ≠ 0)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1)
    (d h : ℂ) (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1) :
    ReadsFour (triangleIntegralsFinite l m r t u hr ht hu hm d h)
      (route d l (ix l) (Δ (-m)) h (Q (l-m) r t u) (abel (triangleLine l m r t u))) := by
  have ne := neg_ne_zero.mpr hm
  let D := BD.Schlafli.vacuum hr ne
  let E := BD.Schlafli.vacuum ht ne
  let F := BD.Schlafli.vacuum hu ne
  obtain ⟨a,b,e,c⟩ := read_triangleJoint_finite hm hr ht hu hs ar at' au d h hh
  have old : ReadsFour (Triangle.graphs d h D E F l)
      (route d l (ix l) (Δ (-m)) h (Q (l-m) r t u) (abel (triangleLine l m r t u))) :=
    ⟨a,reads_window b (fun k hk => Triangle.graphB d h D E F l k hk hm hh),
     e,reads_window c (fun k hk => Triangle.graphC d h hh D E F k hk hm)⟩
  have z (k : Cutoffs) (hk : k.a ≤ k.b) :
      triangleIntegralsFinite l m r t u hr ht hu hm d h k = Triangle.graphs d h D E F l k :=
    Triangle.fullGraphs_eq d h D E F hh k hk hm
  exact ⟨reads_window old.1 (fun k hk => congrArg Prod.fst (z k hk)),
    reads_window old.2.1 (fun k hk => congrArg (fun v : Four => v.2.1) (z k hk)),
    reads_window old.2.2.1 (fun k hk => congrArg (fun v : Four => v.2.2.1) (z k hk)),
    reads_window old.2.2.2 (fun k hk => congrArg (fun v : Four => v.2.2.2) (z k hk))⟩

end Clock.Bulk.SK
