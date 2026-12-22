module
public import MWZ.MoveSignal
open Complex MeasureTheory Clock Clock.Bulk MWZ.Window MWZ.Window.Split
@[expose] public noncomputable section
namespace MWZ.Angle
open MWZ.Window.Late

structure Side (i j I J : Vec) (s : ℝ) : Prop where
  a : mag i = mag I
  b : mag j = mag J
  c : mag I = mag J
  pos : 0 < mag I
  mass : mag (i+j) = s
  zero : mag (I+J) = 0

lemma Side.swap {i j I J : Vec} {s : ℝ} (h : Side i j I J s) : Side j i J I s :=
  ⟨h.b,h.a,h.c.symm,h.c ▸ h.pos,add_comm j i ▸ h.mass,add_comm J I ▸ h.zero⟩

def Aligned (k K : Mom) (s : ℝ) :=
  Side (k 0) (k 1) (K 0) (K 1) s ∧ Side (k 2) (k 3) (K 2) (K 3) s
lemma routes {k K : Mom} {s : ℝ} (a : Aligned k K s) (i : Item) (hi : i ∈ collapsed) :
    Aligned (i.reroute k) (i.reroute K) s := by
  have t : ∀ i ∈ collapsed, i.place ∈ plain ++ pairB ++ pairC := by decide +kernel
  obtain ⟨x,y⟩ := a
  rcases i with ⟨pl,q,d⟩
  have v := t _ hi
  simp only [plain,pairB,pairC,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨x,y⟩ | exact ⟨x,y.swap⟩ | exact ⟨y,x⟩ | exact ⟨y,x.swap⟩ | exact ⟨x.swap,y⟩ | exact ⟨x.swap,y.swap⟩

def ratio (u : Vec) (x : Option Bool) : ℂ :=
  if x = some true then -1/(2*(mag u:ℂ)^2) else 0

variable (p : Model) {i j U V : Vec} {s : ℝ}
lemma charged (h : Side i j U V s) (q b : Bool) (t : ℝ) (x : Option Bool) :
    ins p (.charged q x i j) b t =
    (1 + ratio U x * (s:ℂ)^2) * ins p (.charged q x U V) b t := by
  have e : mag i = mag j := h.a.trans (h.c.trans h.b.symm)
  have d : (scalar i j:ℂ) = (1+ratio U (some true)*(s:ℂ)^2)*(scalar U V:ℂ) := by
    rw [Ray.scalar_product e,Ray.scalar_product h.c,h.b,← h.c,h.mass,h.zero]
    have z := ofReal_ne_zero.mpr h.pos.ne'
    simp only [ratio,ite_true]
    push_cast
    field_simp
    ring
  rcases x with _|(_|_)
  all_goals simp [ins,Window.factor,fac,ratio,d]
  ring

variable {k K : Mom}
def first (K : Mom) : Pick → ℂ
 | .a x y => ratio (K 0) x + ratio (K 2) y
 | .b x _ => ratio (K 0) x
 | _ => 0

def second (K : Mom) : Pick → ℂ
 | .a x y => ratio (K 0) x * ratio (K 2) y
 | _ => 0

def change (K : Mom) (d : Pick) (s : ℝ) := 1 + first K d * (s:ℂ)^2 + second K d * (s:ℂ)^4

lemma factorA (h : Aligned k K s) (q : Bool) (x y : Option Bool) (a : Signs 2) (t : Times 2) :
    weightA p k q x y a t = change K (.a x y) s * weightA p K q x y a t := by
  unfold weightA
  rw [charged p h.1,charged p h.2]
  simp only [Window.external,h.1.a,h.1.b,h.2.a,h.2.b,change,first,second]
  ring
lemma factorB (h : Aligned k K s) (q : Bool) (x : Option Bool) (y : Bool) (a : Signs 3) (t : Times 3) :
    weightB p k q x y a t = change K (.b x y) s * weightB p K q x y a t := by
  unfold weightB
  rw [charged p h.1]
  simp only [Window.external,prop,h.1.a,h.1.b,h.2.a,h.2.b,change,first,second]
  ring
lemma factorC (h : Aligned k K s) (q x y : Bool) (a : Signs 4) (t : Times 4) :
    weightC p k q x y a t = weightC p K q x y a t := by
  simp only [weightC,Window.external,prop,h.1.a,h.1.b,h.2.a,h.2.b]

variable (w : Cutoffs)
lemma rescale (h : Aligned k K s) (q : Bool) (d : Pick) :
    Split.value w p 1 k q true d = change K d s * Split.value w p 1 K q true d := by
  have z {n : ℕ} (F : Signs n → Times n → ℂ) (x : ℂ) :
      sk (window w) (fun a t => x*F a t) = x * sk (window w) F := by
    simp only [Window.sk,integral_const_mul,Finset.mul_sum]
  cases d with
  | a x y =>
    simp only [Split.value,ite_true,h.1.a,h.1.b,h.2.a,h.2.b,factorA p h, mul_assoc (change K _ s)]
    exact z _ _
  | b x y =>
    simp only [Split.value,ite_true,h.1.a,h.1.b,h.2.a,h.2.b,factorB p h, mul_assoc (change K _ s)]
    exact z _ _
  | c x y same =>
    cases same <;> simp [Split.value,h.1.a,h.1.b,h.2.a,h.2.b,factorC p h,change,first,second]
  | _ => simp [Split.value]

def termAt (k : Mom) (i : Item) :=
  Split.value w p 1 (i.reroute k) i.q true i.d
def coeffAt (k : Mom) (c : Mom → Pick → ℂ) :=
  (collapsed.map fun i => c (i.reroute k) i.d * termAt p w k i).sum

theorem order_exact (h : Aligned k K s) :
    timeOrder w p k = timeOrder w p K +
     (s:ℂ)^2 * coeffAt p w K first + (s:ℂ)^4 * coeffAt p w K second := by
  have z (L : List Item) (hL : ∀ i ∈ L, i ∈ collapsed) :
      (L.map (termAt p w k)).sum = (L.map (termAt p w K)).sum +
      (s:ℂ)^2 * (L.map (fun i => first (i.reroute K) i.d * termAt p w K i)).sum +
      (s:ℂ)^4 * (L.map (fun i => second (i.reroute K) i.d * termAt p w K i)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have e : termAt p w k i = change (i.reroute K) i.d s * termAt p w K i :=
        rescale p w (routes h i (hL i (by simp))) _ _
      simp only [List.map_cons,List.sum_cons,ih (fun j hj => hL j (by simp [hj])),e,change]
      ring
  exact z _ (fun _ h => h)

def reference (j l : Vec) := MWZ.Link.mom (-j) j (-l) l
lemma aligned {X : MWZ.Late.Legs} (eq : MWZ.Link.equalPairs X) (a : 0 < mag X.q)
    (b : 0 < mag X.s) (mass : mag (X.p+X.q) = s) :
    Aligned (MWZ.Link.mom X.p X.q X.r X.s) (reference X.q X.s) s := by
  have z : X.r+X.s = -(X.p+X.q) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← add_assoc]
    exact X.conservation
  have neg (j : Vec) : mag (-j) = mag j := by simp [mag,scalar]
  have m : mag (X.r+X.s)=s := by rw [z,neg,mass]
  have pos {i j : Vec} (a : 0 < mag j) (e : mag i = mag j) (r : mag (i+j)=s) :
      Side i j (-j) j s :=
    ⟨e.trans (neg j).symm,rfl,neg j,by rw [neg];exact a,r,by simp [mag,scalar]⟩
  exact ⟨pos a eq.1 mass,pos b eq.2 m⟩

theorem physical {X : MWZ.Late.Legs} (eq : MWZ.Link.equalPairs X)
    (a : 0 < mag X.q) (b : 0 < mag X.s) (mass : mag (X.p+X.q) = s) :
    let K := reference X.q X.s
    timeOrder w p (MWZ.Link.mom X.p X.q X.r X.s) = timeOrder w p K +
      (s:ℂ)^2 * coeffAt p w K first + (s:ℂ)^4 * coeffAt p w K second :=
  order_exact p w (aligned eq a b mass)

theorem fixed {X : MWZ.Late.Legs} (eq : MWZ.Link.equalPairs X)
    (a : 0 < mag X.q) (b : 0 < mag X.s) (mass : mag (X.p+X.q) = s)
    {j l : Vec} (e : mag X.q = mag j) (f : mag X.s = mag l) :
    let K := reference j l
    timeOrder w p (MWZ.Link.mom X.p X.q X.r X.s) = timeOrder w p K +
      (s:ℂ)^2 * coeffAt p w K first + (s:ℂ)^4 * coeffAt p w K second := by
  have n (t : Vec) : mag (-t) = mag t := by simp [mag,scalar]
  have h := aligned eq a b mass
  have changeRef {i k j u : Vec} (g : Side i k (-j) j s) (v : mag j = mag u) :
      Side i k (-u) u s :=
    ⟨g.a.trans ((n j).trans (v.trans (n u).symm)),g.b.trans v,n u,
      g.pos.trans_eq ((n j).trans (v.trans (n u).symm)),g.mass,by simp [mag,scalar]⟩
  exact order_exact p w (K := reference j l) (k := MWZ.Link.mom X.p X.q X.r X.s)
    (s := s) ⟨changeRef h.1 e,changeRef h.2 f⟩

/-- Test the dependence on the internal magnitude, at fixed hard scales.
The three differences remove powers 0,2,4 before any endpoint limit. -/
def eliminate (f : ℝ → ℂ) (r x : ℝ) :=
  f (r^3*x) - (1+(r:ℂ)^2+(r:ℂ)^4)*f (r^2*x) +
    ((r:ℂ)^2+(r:ℂ)^4+(r:ℂ)^6)*f (r*x) - (r:ℂ)^6 * f x

theorem annihilate (X : ℝ → MWZ.Late.Legs) (j l : Vec) (r x : ℝ)
    (h : ∀ t ∈ [x,r*x,r^2*x,r^3*x], MWZ.Link.equalPairs (X t) ∧
      0 < mag (X t).q ∧ 0 < mag (X t).s ∧ mag ((X t).p+(X t).q) = t ∧
      mag (X t).q=mag j ∧ mag (X t).s=mag l) :
    eliminate (fun t => timeOrder w p
      (MWZ.Link.mom (X t).p (X t).q (X t).r (X t).s)) r x = 0 := by
  have d (t : ℝ) (ht : t ∈ [x,r*x,r^2*x,r^3*x]) := by
    obtain ⟨eq,a,b,c,e,f⟩ := h t ht
    exact fixed p w eq a b c e f
  simp only [eliminate,d x (by simp),d (r*x) (by simp),d (r^2*x) (by simp),d (r^3*x) (by simp)]
  push_cast
  ring

theorem survives {m x : ℝ} (hm : 0<m) (hx : 0<x) :
    let r := Real.exp (Real.pi/(2*m))
    eliminate (fun t => (Modes.osc m t)^2) r x =
      -2*(1+(r:ℂ)^2)*(1+(r:ℂ)^4)*(Modes.osc m x)^2 ∧
    eliminate (fun t => (Modes.osc m t)^2) r x ≠ 0 := by
  let r := Real.exp (Real.pi/(2*m))
  have hr : 0 < r := Real.exp_pos _
  have a (t : ℝ) (ht : 0<t) : (Modes.osc m (r*t))^2 = -(Modes.osc m t)^2 := by
    rw [mul_comm r,show t*r = Moving.shift m t by rfl,Moving.shift_phase hm ht,mul_pow,I_sq,mul_neg_one]
  have z : eliminate (fun t => (Modes.osc m t)^2) r x =
      -2*(1+(r:ℂ)^2)*(1+(r:ℂ)^4)*(Modes.osc m x)^2 := by
    simp only [eliminate,show r^3*x=r*(r^2*x) by ring,a (r^2*x) (by positivity)]
    rw [show r^2*x=r*(r*x) by ring,a (r*x) (by positivity),a x hx]
    ring
  refine ⟨z,?_⟩
  change eliminate _ r _ ≠ 0
  rw [z]
  have e (n : ℕ) : 1+(r:ℂ)^n ≠ 0 := by
    rw [← ofReal_pow,← ofReal_one,← ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (e 2)) (e 4)) (pow_ne_zero _ (Complex.exp_ne_zero _))
end MWZ.Angle
