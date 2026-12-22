module
public import Clock.SurfaceAssembly
public import Clock.ContactSurface
public import Clock.ContactFlux
public import Clock.MixedInsertion
public import Clock.EdgeTwoFinal
public import Clock.OuterCutLimit
/-! The signed SK value of the four hard triangle topologies, in the
order (d), (b), (e), (c). The outer neutral vertices are evaluated on
the ordered contour with fixed source windows. For (e) the two branches
cancel the mixed-line surface after Abel averaging. -/
open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace Clock.Bulk.SK
open InIn

def ReadsFour (F : Cutoffs → Four) (v : Four) : Prop :=
  Reads (fun c => (F c).1) v.1 ∧ Reads (fun c => (F c).2.1) v.2.1 ∧
  Reads (fun c => (F c).2.2.1) v.2.2.1 ∧ Reads (fun c => (F c).2.2.2) v.2.2.2

namespace Triangle

variable {l m r t u : ℝ} (d h : ℂ) (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1)

/-- The three cyclic choices of hard mixing leg on one branch. -/
def branch (w : Window (Δ (-m)) (ix l)) (s : ℂ) (hs : s^2=1)
    (R : Kernel r (Δ (-m))) (T : Kernel t (Δ (-m))) (U : Kernel u (Δ (-m))) : Four :=
  let X := external r s hs
  let Y := external t s hs
  let Z := external u s hs
  let b := legB w X Y Z R d h (dot t u r)+legB w Y Z X T d h (dot u r t)+
    legB w Z X Y U d h (dot r t u)
  let e := legE w X Y Z R d l h (dot t u r) rfl hh+
    legE w Y Z X T d l h (dot u r t) rfl hh+legE w Z X Y U d l h (dot r t u) rfl hh
  let c := legC w X Y Z R T U d l h rfl hh+legC w Y Z X T U R d l h rfl hh+
    legC w Z X Y U R T d l h rfl hh
  (w.avg (X.f*Y.f*Z.f),-I*Bulk.cubic d l*b,-I*Bulk.quartic d*e,-I*Bulk.cubic d l^2*c)

private def reduced (d l t z h q H S J : ℂ) : Four :=
  let out := route d l t z h q H
  let v := -I*d*h*(S+S)
  (out.1, out.2.1+I*Bulk.cubic d l*pinch z (2*d*h*J),
    out.2.2.1-I*Bulk.quartic d*Bulk.split z (Bulk.cubic d l*h*S) v,
    out.2.2.2-I*Bulk.cubic d l^2*pinch z v)

private lemma branch_eq (w : Window (Δ (-m)) (ix l)) (s : ℂ) (hs : s^2=1)
    (R : Kernel r (Δ (-m))) (T : Kernel t (Δ (-m))) (U : Kernel u (Δ (-m))) :
    let X := external r s hs
    let Y := external t s hs
    let Z := external u s hs
    let f := X.f*Y.f*Z.f
    branch d h hh w s hs R T U =
      reduced d l (ix l) (Δ (-m)) h (w.avg f) (mixed w X Y Z R T U)
        (w.surf f) (Bulk.surface w f (triD X Y Z)) := by
  intro X Y Z f
  have rel (a b c : ℝ) : (external c s hs).k^2 =
      (external a s hs).k^2+(external b s hs).k^2+2*dot a b c := by
    simp only [external,light,dot]
    ring
  have E := triangle_integrals w X Y Z R T U d l h (dot r t u) rfl hh
    (dot t u r) (dot u r t) (delta_ne (-m)) (rel r t u) (rel t u r) (rel u r t)
  unfold reduced
  unfold f
  rw [← E]
  unfold X Y Z
  simp only [branch,rawTriangle,Prod.mk.injEq]
  exact ⟨trivial, by ring, by ring, by ring⟩

set_option maxHeartbeats 800000 in
private lemma linear (d l t z h k q H S J q' H' S' J' : ℂ) :
    k • (reduced d l t z h q H S J - reduced d l t z h q' H' S' J') =
    reduced d l t z h (k*(q-q')) (k*(H-H')) (k*(S-S')) (k*(J-J')) := by
  ext <;> simp only [reduced,route,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    smul_eq_mul,pinch,Bulk.split,Bulk.source,current,move,charged] <;> ring

private lemma read_linear {F G S J : Cutoffs → ℂ} {q H : ℂ}
    (a : Reads F q) (b : Reads G H) (s : Reads S 0) (j : Reads J 0)
    (v : ℂ → ℂ → ℂ → ℂ → ℂ)
    (hv : ∀ f g s j, v f g s j =
      v 1 0 0 0*f + v 0 1 0 0*g + v 0 0 1 0*s + v 0 0 0 1*j) :
    Reads (fun c => v (F c) (G c) (S c) (J c)) (v q H 0 0) := by
  rw [hv q H 0 0]
  convert (((a.scale (v 1 0 0 0)).add (b.scale (v 0 1 0 0))).add (s.scale (v 0 0 1 0))).add
    (j.scale (v 0 0 0 1)) using 1
  ext c : 1
  exact hv _ _ _ _

set_option maxHeartbeats 1000000 in
private lemma read_reduced (d l t z h : ℂ) {F G S J : Cutoffs → ℂ} {q H : ℂ}
    (a : Reads F q) (b : Reads G H) (s : Reads S 0) (j : Reads J 0) :
    ReadsFour (fun c => reduced d l t z h (F c) (G c) (S c) (J c)) (route d l t z h q H) := by
  have e : route d l t z h q H = reduced d l t z h q H 0 0 := by
    simp [reduced,pinch,Bulk.split]
  rw [e]
  refine ⟨a,read_linear a b s j (fun x y r t' => (reduced d l t z h x y r t').2.1) ?_,
    read_linear a b s j (fun x y r t' => (reduced d l t z h x y r t').2.2.1) ?_,
    read_linear a b s j (fun x y r t' => (reduced d l t z h x y r t').2.2.2) ?_⟩ <;>
    intro x y r t' <;> simp only [reduced,route,pinch,Bulk.split,Bulk.source,current,move,
      charged] <;> ring

def norm (r t u : ℝ) : ℂ := 8*((t:ℂ)*u*r)^2

variable (R : Kernel r (Δ (-m))) (T : Kernel t (Δ (-m))) (U : Kernel u (Δ (-m)))

def signed (c : Cutoffs) :=
  norm r t u • (branch d h hh (c.window l (-m)) 1 (by norm_num)
      (minus l t u R c).A (minus l u r T c).A (minus l r t U c).A -
    branch d h hh (c.window l (-m)) (-1) (by norm_num)
      (plus l t u R c).A (plus l u r T c).A (plus l r t U c).A)

def lines (l : ℝ) (R : Kernel r (Δ (-m))) (T : Kernel t (Δ (-m)))
    (U : Kernel u (Δ (-m))) (c : Cutoffs) :=
  integral l t u R c + integral l u r T c + integral l r t U c

private lemma lines_eq (l : ℝ) (c : Cutoffs) :
    let x := external r 1 (by norm_num)
    let y := external t 1 (by norm_num)
    let z := external u 1 (by norm_num)
    let x' := external r (-1) (by norm_num)
    let y' := external t (-1) (by norm_num)
    let z' := external u (-1) (by norm_num)
    let w := c.window l (-m)
    norm r t u *
      (mixed w x y z (minus l t u R c).A (minus l u r T c).A (minus l r t U c).A -
       mixed w x' y' z' (plus l t u R c).A (plus l u r T c).A (plus l r t U c).A) =
      lines l R T U c := by
  intro x y z x' y' z' w
  simp only [lines,integral_eq,extract,LinearMap.coe_mk,AddHom.coe_mk,norm,mixed]
  change _ = -2*I*(8*((t:ℂ)*u*r)^2*
      (bareSlope w x y z (minus l t u R c).A - bareSlope w x' y' z' (plus l t u R c).A)) +
    -2*I*(8*((u:ℂ)*r*t)^2*
      (bareSlope w y z x (minus l u r T c).A - bareSlope w y' z' x' (plus l u r T c).A)) +
    -2*I*(8*((r:ℂ)*t*u)^2*
      (bareSlope w z x y (minus l r t U c).A - bareSlope w z' x' y' (plus l r t U c).A))
  ring

lemma read_signed (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (hs : r+t+u=1) {H : ℂ} (hi : Reads (lines l R T U) H) :
    ReadsFour (signed d h hh R T U)
      (route d l (ix l) (Δ (-m)) h (Q (l-m) r t u) H) := by
  obtain ⟨s,_,j⟩ := triangle_surfaces l (-m) r t u hs
  have a := read_Q l t u R (by linarith) ht.ne' hu.ne' hr.ne'
  have b := s.scale (norm r t u)
  have e := j.scale (norm r t u)
  rw [mul_zero] at b e
  convert read_reduced d l (ix l) (Δ (-m)) h a hi b e using 1
  ext c : 1
  simp only [signed,branch_eq,linear,Pi.smul_apply,smul_eq_mul]
  rw [lines_eq R T U l c]
  rfl

def vacuum {m r : ℝ} (hr : 0 < r) (hm : 0 < m) :=
  (BD.Schlafli.vacuum hr (neg_ne_zero.mpr hm.ne')).kernel

private lemma regular_add {F G : Cutoffs → ℂ} (a : Regular F) (b : Regular G) :
    Regular (F+G) := by
  intro e t he ht hs
  have v (x : ℝ) : sampleAt (F+G) t x = sampleAt F t x + sampleAt G t x := by
    unfold sampleAt; split <;> simp
  simp only [v,mul_add]
  exact (a e t he ht hs).add (b e t he ht hs)

private lemma obs_add {F G : Cutoffs → ℂ} {e a : ℝ} (he : 0 < e) (ha : 0 < a) (hs : a < 1)
    (hf : Regular F) (hg : Regular G) :
    observation F e a + observation G e a = observation (F+G) e a := by
  simpa only [one_mul] using! obs_combine he ha hs hf hg 1 1

private lemma read_lines (l : ℝ) (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1) :
    Reads (lines l (vacuum hr hm) (vacuum ht hm) (vacuum hu hm))
      (abel (triangleLine l m r t u)) := by
  have v : Evaluates (triangleLine l m r t u) (abel (triangleLine l m r t u)) := by
    simpa only [one_mul,physical] using (response_integral hm hl hr ht hu hs ar at' au).1 1 one_pos
  have a := regular_integral l t u (vacuum hr hm)
  have b := regular_integral l u r (vacuum ht hm)
  have c := regular_integral l r t (vacuum hu hm)
  obtain ⟨L,k,j⟩ := v
  refine ⟨regular_add (regular_add a b) c,L,fun e he => (k e he).congr' ?_,j⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with t ht' hs'
  unfold triangleLine
  simp only [mixedLine,dite_eq_left (And.intro hr hm.ne'),dite_eq_left (And.intro ht hm.ne'),
    dite_eq_left (And.intro hu hm.ne')]
  exact (congrArg (· + _) (obs_add he ht' hs' a b)).trans (obs_add he ht' hs' (regular_add a b) c)

end Triangle

variable (l m r t u : ℝ) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hm : 0 < m)
    (d h : ℂ) (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1)

/-- Signed finite-cutoff graph integrals with the three physical BD kernels. -/
def triangle : Cutoffs → Four :=
  Triangle.signed d h hh (Triangle.vacuum hr hm) (Triangle.vacuum ht hm) (Triangle.vacuum hu hm)

theorem read_triangle {l m r t u : ℝ} (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1)
    (d h : ℂ) (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1) :
    ReadsFour (triangle l m r t u hr ht hu hm d h hh)
      (route d l (ix l) (Δ (-m)) h (Q (l-m) r t u) (abel (triangleLine l m r t u))) :=
  Triangle.read_signed d h hh _ _ _ hr ht hu hs (Triangle.read_lines l hm hl hr ht hu hs ar at' au)

namespace Triangle

/-- Isolate the bare mixed-line flux from the combined energy boundary. -/
lemma read_edge_of_quad (l p q : ℝ) {r m : ℝ} (V : Vacuum r m) (hm : m ≠ 0)
    (hx : r ≤ p+q)
    (h₂ : Reads (fun c => extract l p q V.kernel c Sample.edge₂) 0) :
    Reads (fun c => extract l p q V.kernel c Sample.edge) 0 := by
  obtain ⟨J,j,k⟩ := boundary l p q V hm
  have a := Set.right_mem_Icc.mpr hx
  have e : Reads (surface l p q V.kernel (p+q)) 0 :=
    ⟨regular_surface _ _ _ _ _,fun x => J x (p+q),
      fun x hx => (j x hx).tendsto_at a,k.tendsto_at a⟩
  have y := (e.add (h₂.scale (-(p:ℂ)*q))).scale (1/2)
  rw [mul_zero,add_zero,mul_zero] at y
  convert y using 1
  ext c : 1
  have z (A : Sample (Δ m) (ix l) p q r) : (A.atSum (p+q)).edge=A.edge ∧
      (A.atSum (p+q)).edge₂=A.edge₂ := by
    constructor
    · simp only [Sample.edge,Sample.G,Sample.U,Sample.V,Sample.W,Sample.atSum,add_sub_cancel_right]
    · apply congrArg A.w.edge
      ext x : 1
      simp only [Sample.concomitant,Sample.weight,Sample.logSlope,Sample.G,Sample.U,Sample.E,
        Sample.F,Sample.atSum,add_sub_cancel_right]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,surface,extract,LinearMap.coe_mk,
    AddHom.coe_mk,add_sub_cancel_right,(z _).1,(z _).2]
  ring

variable {m l p q r : ℝ}
def jointIntegral (d h : ℂ) (A : Sample (Δ m) (ix l) p q r) :=
  ∫ x in A.w.a..A.w.b, rhs A.w.S (cross A.V A.W (dot p q r))
    (shifted A.w A.U A.G d h) x

def jointSurface (d h : ℂ) (A : Sample (Δ m) (ix l) p q r) :=
  (1-d)*A.edge + (-I*d*h/2)*shiftFlux A.w A.U A.V A.W

lemma remove_joint (d h : ℂ) (hh : h*(3-Δ m-ix l)*(Δ m-ix l)=1)
    (A : Sample (Δ m) (ix l) p q r) :
    legE A.w A.U A.V A.W A.A d l h (dot p q r) rfl hh =
      jointIntegral d h A + jointSurface d h A := by
  unfold legE joint jointIntegral jointSurface Sample.edge shiftFlux
  simp only [shiftSol,Sample.G]
  congr 1
  simp only [Window.edge,flux,shifted,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma read_jointSurface (l p q : ℝ) {m r : ℝ} (V : Vacuum r m) (hm : m ≠ 0)
    (hx : r ≤ p+q) (d h : ℂ)
    (h₂ : Reads (fun c => extract l p q V.kernel c Sample.edge₂) 0) :
    Reads (fun c => extract l p q V.kernel c (jointSurface d h)) 0 := by
  have a := read_edge_of_quad l p q V hm hx h₂
  have b := shift_flux_zero l m p q r (add_pos (V.pos.trans_le hx) V.pos)
  have k := (a.scale (1-d)).add (b.scale (8*((p:ℂ)*q*r)^2*(-I*d*h/2)))
  rw [mul_zero,mul_zero,add_zero] at k
  convert k using 1
  ext c : 1
  simp only [jointSurface,extract,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  ring!

variable {t u : ℝ} (d h : ℂ) (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1)
    (R : Kernel r (Δ (-m))) (T : Kernel t (Δ (-m))) (U : Kernel u (Δ (-m)))

/-- Three placements of graph (e), using the shifted mixed field inside
the actual time integral on each branch. -/
def graphE (l : ℝ) (c : Cutoffs) :=
  -I*Bulk.quartic d*(extract l t u R c (jointIntegral d h) +
    extract l u r T c (jointIntegral d h) + extract l r t U c (jointIntegral d h))

def correction (l : ℝ) (c : Cutoffs) :=
  -I*Bulk.quartic d*(extract l t u R c (jointSurface d h) +
    extract l u r T c (jointSurface d h) + extract l r t U c (jointSurface d h))

lemma fix_joint (c : Cutoffs) :
    (signed d h hh R T U c).2.2.1 = graphE d h R T U l c + correction d h R T U l c := by
  let E := fun {k p q : ℝ} (A : Sample (Δ (-m)) (ix l) p q k) =>
    legE A.w A.U A.V A.W A.A d l h (dot p q k) rfl hh
  change norm r t u *
    (-I*Bulk.quartic d*(E (minus l t u R c) + E (minus l u r T c) + E (minus l r t U c)) -
      -I*Bulk.quartic d*(E (plus l t u R c) + E (plus l u r T c) + E (plus l r t U c))) = _
  simp only [E,remove_joint,norm,graphE,correction,extract,LinearMap.coe_mk,AddHom.coe_mk]
  ring

end Triangle

/-- Graphs (d), (b), (e), (c) after removal of all outer light surfaces
and the mixed-line surface of (e). -/
def triangleJoint (c : Cutoffs) : Four :=
  let v := triangle l m r t u hr ht hu hm d h hh c
  (v.1,v.2.1,Triangle.graphE d h (Triangle.vacuum hr hm) (Triangle.vacuum ht hm)
    (Triangle.vacuum hu hm) l c,v.2.2.2)

theorem read_triangle_of_edges {l m r t u : ℝ} (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1)
    (d h : ℂ) (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1)
    (er : Reads (fun c => extract l t u (Triangle.vacuum hr hm) c Sample.edge₂) 0)
    (et : Reads (fun c => extract l u r (Triangle.vacuum ht hm) c Sample.edge₂) 0)
    (eu : Reads (fun c => extract l r t (Triangle.vacuum hu hm) c Sample.edge₂) 0) :
    ReadsFour (triangleJoint l m r t u hr ht hu hm d h hh)
      (route d l (ix l) (Δ (-m)) h (Q (l-m) r t u) (abel (triangleLine l m r t u))) := by
  obtain ⟨a,b,e,c⟩ := read_triangle hm hl hr ht hu hs ar at' au d h hh
  refine ⟨a,b,?_,c⟩
  have ne := neg_ne_zero.mpr hm.ne'
  have f := Triangle.read_jointSurface l t u (BD.Schlafli.vacuum hr ne) ne (by linarith) d h er
  have g := Triangle.read_jointSurface l u r (BD.Schlafli.vacuum ht ne) ne (by linarith) d h et
  have j := Triangle.read_jointSurface l r t (BD.Schlafli.vacuum hu ne) ne (by linarith) d h eu
  have z := e.add (((f.add g).add j).scale (I*Bulk.quartic d))
  simp only [add_zero,mul_zero] at z
  convert z using 1
  ext k : 1
  simp only [triangleJoint,triangle,Triangle.fix_joint,Triangle.correction,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Triangle.vacuum]
  ring
namespace Triangle

variable {m r t u l : ℝ}

/-- The return branch enters the triangle before the outward branch.
For a charge-neutral outer cut this gives the negative of OuterCut.source.
The homogeneous coefficients of the two inner solvers can be arbitrary. -/
theorem signed_cut (c : Cutoffs) (l : ℝ) (R T : Kernel r (Δ m)) {F G : Wave}
    (hf : Bulk.Reg F) (hg : Bulk.Reg G) :
    let w := c.window l m
    cut w (external r 1 (by norm_num)) (w.solve R _ hg) -
    cut w (external r (-1) (by norm_num)) (w.solve T _ hf) =
      -OuterCut.source c r m F G := by
  intro w
  erw [cut_eq _ _ _ (delta_ne m),cut_eq _ _ _ (delta_ne m)]
  unfold OuterCut.source pinch Window.mass w Cutoffs.window
  ring

variable (d h : ℂ) (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1)
    (R : Kernel r (Δ (-m))) (T : Kernel t (Δ (-m))) (U : Kernel u (Δ (-m)))

/-- The two branch sources of the hard outer line for a placement of (b). -/
def bSource {p q r : ℝ} (A : Sample (Δ (-m)) (ix l) p q r) :=
  lightSource A.w A.V A.W d h (dot p q r)

def cSource₁ {p q r : ℝ} (A : Sample (Δ (-m)) (ix l) p q r) :=
  vel A.W.v * shifted A.w A.U A.G d h

def cSource₂ {p q r : ℝ} (A : Sample (Δ (-m)) (ix l) p q r) :=
  vel A.V.v * shifted A.w A.U A.G d h

/-- Remove the outer vertex cutoffs, with the inner window fixed. -/
def outerValue {r m : ℝ} (c : Cutoffs) (V : Vacuum r m) (F G : Wave) :=
  limUnder (𝓝[>] 0) (fun e => ∫ T in Ioi (-c.a),
    weightAt e T * limUnder future (OuterCut.raw c V.kernel F G T))

lemma outerValue_eq {r m : ℝ} (c : Cutoffs) (V : Vacuum r m) (F G : Wave)
    (hab : c.a ≤ c.b) (hf : Bulk.Reg F) (hg : Bulk.Reg G) (hm : m ≠ 0) :
    outerValue c V F G = OuterCut.source c r m F G := by
  obtain ⟨L,k,_,h⟩ := OuterCut.cut c V F G hab hf hg hm
  have e (ε : ℝ) : (∫ T in Ioi (-c.a), weightAt ε T * L T) =
      ∫ T in Ioi (-c.a), weightAt ε T * limUnder future (OuterCut.raw c V.kernel F G T) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := -c.a))] with T hT
    rw [(k T (mem_Ioi.mp hT).le).limUnder_eq]
  exact (h.congr e).limUnder_eq

variable (D : Vacuum r (-m)) (E : Vacuum t (-m)) (F : Vacuum u (-m))

def bPlacement (l t u : ℝ) (c : Cutoffs) :=
  -outerValue c D (bSource d h (plus l t u D.kernel c))
    (bSource d h (minus l t u D.kernel c))

def cPlacement (l : ℝ) (c : Cutoffs) :=
  -outerValue c E (cSource₁ d h (plus l t u D.kernel c))
    (cSource₁ d h (minus l t u D.kernel c)) +
  -outerValue c F (cSource₂ d h (plus l t u D.kernel c))
    (cSource₂ d h (minus l t u D.kernel c))

private lemma b_eq (l t u : ℝ) (c : Cutoffs) (hab : c.a ≤ c.b) (hm : m ≠ 0) :
    let X := minus l t u D.kernel c
    let Y := plus l t u D.kernel c
    legB X.w X.U X.V X.W X.A d h (dot t u r) - legB Y.w Y.U Y.V Y.W Y.A d h (dot t u r) =
      bPlacement d h D l t u c := by
  intro X Y
  have a := clight Y.w Y.V Y.W d h (dot t u r)
  have b := clight X.w X.V X.W d h (dot t u r)
  unfold bPlacement
  erw [outerValue_eq c D _ _ hab a b (neg_ne_zero.mpr hm)]
  exact signed_cut c l X.A Y.A a b

private lemma c_eq (c : Cutoffs) (hab : c.a ≤ c.b) (hm : m ≠ 0) :
    let X := minus l t u D.kernel c
    let Y := plus l t u D.kernel c
    legC X.w X.U X.V X.W X.A (minus l u r E.kernel c).A (minus l r t F.kernel c).A d l h rfl hh -
    legC Y.w Y.U Y.V Y.W Y.A (plus l u r E.kernel c).A (plus l r t F.kernel c).A d l h rfl hh =
      cPlacement d h D E F l c := by
  intro X Y
  have a := (shiftSol X.w X.U X.G d l h rfl hh).cont
  have b := (shiftSol Y.w Y.U Y.G d l h rfl hh).cont
  unfold legC cPlacement
  dsimp only
  erw [add_sub_add_comm,outerValue_eq c E _ _ hab ((cvel Y.W.cv).mul b) ((cvel X.W.cv).mul a)
    (neg_ne_zero.mpr hm),outerValue_eq c F _ _ hab ((cvel Y.V.cv).mul b) ((cvel X.V.cv).mul a)
    (neg_ne_zero.mpr hm)]
  exact congrArg₂ (· + ·)
    (signed_cut c l (minus l u r E.kernel c).A (plus l u r E.kernel c).A
      ((cvel Y.W.cv).mul b) ((cvel X.W.cv).mul a))
    (signed_cut c l (minus l r t F.kernel c).A (plus l r t F.kernel c).A
      ((cvel Y.V.cv).mul b) ((cvel X.V.cv).mul a))

/-- The physical outer integrations for the three placements of (b)
and six placements of (c), followed by their shared SK normalization. -/
def graphs (l : ℝ) (c : Cutoffs) : Four :=
  (extract l t u D.kernel c Sample.Q,
    norm r t u*(-I*Bulk.cubic d l)*(bPlacement d h D l t u c + bPlacement d h E l u r c +
      bPlacement d h F l r t c),
    graphE d h D.kernel E.kernel F.kernel l c,
    norm r t u*(-I*Bulk.cubic d l^2)*(cPlacement d h D E F l c + cPlacement d h E F D l c +
      cPlacement d h F D E l c))

lemma graphB (l : ℝ) (c : Cutoffs) (hab : c.a ≤ c.b) (hm : m ≠ 0)
    (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1) :
    (graphs d h D E F l c).2.1 = (signed d h hh D.kernel E.kernel F.kernel c).2.1 := by
  simp only [graphs,← b_eq d h D l t u c hab hm,← b_eq d h E l u r c hab hm,
    ← b_eq d h F l r t c hab hm,signed,branch,Prod.smul_snd,Prod.smul_fst,Prod.snd_sub,
    Prod.fst_sub,smul_eq_mul]
  ring!

lemma graphC (c : Cutoffs) (hab : c.a ≤ c.b) (hm : m ≠ 0) :
    (graphs d h D E F l c).2.2.2 = (signed d h hh D.kernel E.kernel F.kernel c).2.2.2 := by
  simp only [graphs,← c_eq d h hh D E F c hab hm,← c_eq d h hh E F D c hab hm,
    ← c_eq d h hh F D E c hab hm,signed,branch,Prod.smul_snd,Prod.snd_sub,smul_eq_mul]
  ring!


private lemma outer_replace {m r : ℝ} (c : Cutoffs) (V : Vacuum r m) (hm : m ≠ 0)
    (hab : c.a ≤ c.b) {F G F' G' : Wave} (hf : Bulk.Reg F) (hg : Bulk.Reg G)
    (f : EqOn F' F (Iio 0)) (g : EqOn G' G (Iio 0)) :
    outerValue c V F' G' = outerValue c V F G := by
  erw [outerValue_eq c V _ _ hab (hf.congr f) (hg.congr g) hm,
    outerValue_eq c V _ _ hab hf hg hm]
  have e {P Q : Wave} (a : EqOn P Q (Iio 0)) (W : Wave) :
      (c.window 0 m).mass (W*P) = (c.window 0 m).mass (W*Q) := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [Pi.mul_apply,a ((c.window 0 m).neg hx)]
  simp only [OuterCut.source,e f,e g]

variable (hz : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1)
def fullC (l : ℝ) (c : Cutoffs) :=
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  let A := incoming l t u D d h c
  let B := returning l t u D d h c
  (-outerValue c E (vel X.W.v*A) (vel Y.W.v*B) +
    -outerValue c F (vel X.V.v*A) (vel Y.V.v*B))

include hz in
private lemma fullC_eq (c : Cutoffs) (hab : c.a ≤ c.b) (hm : m ≠ 0) :
    fullC d h D E F l c = cPlacement d h D E F l c := by
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  have ne := neg_ne_zero.mpr hm
  have a := (shiftSol X.w X.U X.G d l h rfl hz).cont
  have b := (shiftSol Y.w Y.U Y.G d l h rfl hz).cont
  have i := incoming_eq l t u D d h ne hz c
  have j := returning_eq l t u D d h ne hz c
  have f (P : Wave) : EqOn (P * incoming l t u D d h c) (P * shifted X.w X.U X.G d h) (Iio 0) :=
    fun _ hx => congrArg (P _ * ·) (i hx)
  have g (P : Wave) : EqOn (P * returning l t u D d h c) (P * shifted Y.w Y.U Y.G d h) (Iio 0) :=
    fun _ hx => congrArg (P _ * ·) (j hx)
  exact congrArg₂ (fun x y : ℂ => -x + -y)
    (outer_replace c E ne hab ((cvel X.W.cv).mul a) ((cvel Y.W.cv).mul b)
      (f (vel X.W.v)) (g (vel Y.W.v)))
    (outer_replace c F ne hab ((cvel X.V.cv).mul a) ((cvel Y.V.cv).mul b)
      (f (vel X.V.v)) (g (vel Y.V.v)))

def fullE (l t u : ℝ) (c : Cutoffs) :=
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  norm r t u *
    ((∫ x in c.a..c.b, rhs Y.w.S (cross Y.V Y.W (dot t u r)) (returning l t u D d h c) x) -
      (∫ x in c.a..c.b, rhs X.w.S (cross X.V X.W (dot t u r)) (incoming l t u D d h c) x))

include hz in
private lemma fullE_eq (t u : ℝ) (c : Cutoffs) (hm : m ≠ 0) :
    fullE d h D l t u c = extract l t u D.kernel c (jointIntegral d h) := by
  have ne := neg_ne_zero.mpr hm
  have i := incoming_eq l t u D d h ne hz c
  have j := returning_eq l t u D d h ne hz c
  let X := plus l t u D.kernel c
  let Y := minus l t u D.kernel c
  apply congrArg (fun v => norm r t u * v)
  apply congrArg₂ (· - ·)
  · apply intervalIntegral.integral_congr
    intro x hx
    simp only [rhs,j (negInterval c.ha c.hb hx)]
  · apply intervalIntegral.integral_congr
    intro x hx
    simp only [rhs,i (negInterval c.ha c.hb hx)]

def fullGraphs (l : ℝ) (c : Cutoffs) : Four :=
  (extract l t u D.kernel c Sample.Q,
    norm r t u*(-I*Bulk.cubic d l)*(bPlacement d h D l t u c + bPlacement d h E l u r c +
      bPlacement d h F l r t c),
    -I*Bulk.quartic d*(fullE d h D l t u c + fullE d h E l u r c + fullE d h F l r t c),
    norm r t u*(-I*Bulk.cubic d l^2)*(fullC d h D E F l c + fullC d h E F D l c +
      fullC d h F D E l c))

include hz in
theorem fullGraphs_eq (c : Cutoffs) (hab : c.a ≤ c.b) (hm : m ≠ 0) :
    fullGraphs d h D E F l c = graphs d h D E F l c := by
  simp only [fullGraphs,graphs,fullC_eq _ _ _ _ _ hz c hab hm,fullE_eq _ _ _ hz _ _ c hm]
  rfl

end Triangle
lemma reads_window {F G : Cutoffs → ℂ} {x : ℂ}
    (h : Reads F x) (k : ∀ c : Cutoffs, c.a ≤ c.b → G c = F c) : Reads G x := by
  have v {a t : ℝ} (ha : 0 < a) (hs : a < 1) (ht : t ∈ uIcc a a⁻¹) :
      sampleAt G a t = sampleAt F a t := by
    have p := pos ha hs ht
    rw [uIcc_of_le (hs.trans ((one_lt_inv₀ ha).mpr hs)).le] at ht
    rw [sampleAt,sampleAt,dite_eq_left ⟨ha,p⟩,dite_eq_left ⟨ha,p⟩]
    exact k _ (neg_le_neg ht.1)
  constructor
  · intro e a he ha hs
    apply (h.1 e a he ha hs).congr
    intro t ht
    simp only [v ha hs (uIoc_subset_uIcc ht)]
  · apply h.2.congr
    intro e a ha hs
    unfold observation InIn.average
    rw [v ha hs right_mem_uIcc]
    congr 1
    exact intervalIntegral.integral_congr fun t ht => by rw [v ha hs ht]

/-- The four signed graph integrals. For the neutral outer cubic vertex
the inner window stays fixed while the outer time is integrated over both
sides. For (e) and (c) the difference of the full and rescaled bare
mixed propagators is integrated to both endpoints at fixed outer time. -/
def triangleIntegrals : Cutoffs → Four :=
  let ne := neg_ne_zero.mpr hm.ne'
  Triangle.fullGraphs d h (BD.Schlafli.vacuum hr ne) (BD.Schlafli.vacuum ht ne)
    (BD.Schlafli.vacuum hu ne) l

/-- Each individual graph has the indicated Abel value. The only
coupling relation is the background equation for h. -/
theorem read_triangle_integrals {l m r t u : ℝ} (hm : 0 < m) (hl : m < l)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r+t+u=1)
    (ar : 2*r < 1) (at' : 2*t < 1) (au : 2*u < 1)
    (d h : ℂ) (hh : h*(3-Δ (-m)-ix l)*(Δ (-m)-ix l)=1) :
    ReadsFour (triangleIntegrals l m r t u hr ht hu hm d h)
      (route d l (ix l) (Δ (-m)) h (Q (l-m) r t u) (abel (triangleLine l m r t u))) := by
  have ne := neg_ne_zero.mpr hm.ne'
  let D := BD.Schlafli.vacuum hr ne
  let E := BD.Schlafli.vacuum ht ne
  let F := BD.Schlafli.vacuum hu ne
  obtain ⟨a,b,e,c⟩ := read_triangle_of_edges hm hl hr ht hu hs ar at' au d h hh
    (read_edge₂ l t u D ne (by linarith))
    (read_edge₂ l u r E ne (by linarith))
    (read_edge₂ l r t F ne (by linarith))
  have old : ReadsFour (Triangle.graphs d h D E F l)
      (route d l (ix l) (Δ (-m)) h (Q (l-m) r t u) (abel (triangleLine l m r t u))) :=
    ⟨a,reads_window b (fun k hk => Triangle.graphB d h D E F l k hk hm.ne' hh),
     e,reads_window c (fun k hk => Triangle.graphC d h hh D E F k hk hm.ne')⟩
  have z (k : Cutoffs) (hk : k.a ≤ k.b) :
      triangleIntegrals l m r t u hr ht hu hm d h k = Triangle.graphs d h D E F l k :=
    Triangle.fullGraphs_eq d h D E F hh k hk hm.ne'
  exact ⟨reads_window old.1 (fun k hk => congrArg Prod.fst (z k hk)),
    reads_window old.2.1 (fun k hk => congrArg (fun v : Four => v.2.1) (z k hk)),
    reads_window old.2.2.1 (fun k hk => congrArg (fun v : Four => v.2.2.1) (z k hk)),
    reads_window old.2.2.2 (fun k hk => congrArg (fun v : Four => v.2.2.2) (z k hk))⟩
end Clock.Bulk.SK
