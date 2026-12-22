module
public import MWZ.LinkSolve
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
variable {w : Cutoffs} {S : Setup} {M : Model} {r i j k l : Vec} {z : ℂ}
structure Fits (M : Model) (S : Setup) (r i : Vec) : Prop where
  pos : 0 < mag i
  u : (S.L r).u = Bmode M i
  v : (S.L r).v = Bdual M i

def Reads (w : Cutoffs) (S : Setup) (q : Bool) (u : Arm z) (g : V) :=
  cv w g ∧ ∀ b x, inside w x → P S q x * u.run b w.b x = g b x

def endV (S : Setup) (q : Bool) (c : ℂ) (u v : Q 1) : V :=
  fun b t => P S q t * (c*(if b then u else v).f t)
lemma solve (fit : Fits M S r i) (ha : S.a = w.a) (q : Bool) {v : V}
    (h : cv w v) (s : Bool) {x} (hx : inside w x) :
    P S q x * Late.sk (S.L r) S.a (lam S q) (v true) (v false) s w.b x =
      join w (lineD M i) v s x := by
  rw [solve_join (L := S.L r) fit.u fit.v fit.pos h s hx, Late.sk, ← mul_assoc, ha]
  have a : lam S (!q) = -lam S q := by cases q <;> simp [lam]
  have e := phasePair S q x hx.neg
  unfold P at *
  rw [a] at e
  rw [e,one_mul]
lemma end_read (fit : Fits M S r i) (ha : S.a = w.a) (q : Bool)
    (c : ℂ) (u v : Q 1) :
    Reads w S q (Late.direct S (lam S q) r c u v) (join w (lineD M i) (endV S q c u v)) := by
  have h : cv w (endV S q c u v) :=
    vc.cut (fun b => (oscGood _).1.mul ((if b then u else v).reg.const_mul _)) w
  exact ⟨cjoin M fit.pos h,fun s _ hx => solve fit ha q h s hx⟩
lemma bg_read (w : Cutoffs) (S : Setup) (q : Bool) :
    Reads w S q (bare S (lam S q)) (fun _ t => P S q t*chi S (lam S q)) :=
  ⟨vc.cut (fun _ => (oscGood _).1.mul continuousOn_const) w,fun _ _ _ => rfl⟩
lemma next_read (fit : Fits M S r i) (ha : S.a = w.a) (q : Bool)
    (u v : Q 0) {a : Arm z} {f : V} (h : Reads w S q a f) :
    Reads w S q (extraLine S (lam S q) r u v a)
      (join w (lineD M i) (times (fun b => (if b then u else v).f) f)) := by
  have p : cv w (fun b => (if b then u else v).f) :=
    vc.cut (fun b => (if b then u else v).reg) w
  have c : cv w (fun b x => P S q x * (if b then u else v).f x * a.run b w.b x) := by
    intro b
    have cr : Reg (a.run b w.b) :=
      (a.p.rat b w.b).congr (fun _ hx => (a.same b w.hb hx).symm)
    exact vc.cut (v := fun _ x => P S q x*(if b then u else v).f x*a.run b w.b x)
      (fun _ => ((oscGood _).1.mul (if b then u else v).reg).mul cr) w b
  refine ⟨cjoin M fit.pos (p.times h.1),?_⟩
  intro s x hx
  refine (solve fit ha q c s hx).trans (jcong _ _ _ ?_)
  intro b y hy
  simp only [times,← h.2 b y hy]
  ring

def J1 (w : Cutoffs) (M : Model) (S : Setup) (q : Bool) (i : Vec) :=
  join w (lineD M i) (F S q i)
def J2 (w : Cutoffs) (M : Model) (S : Setup) (q : Bool) (i j : Vec) :=
  join w (lineD M (i+j)) (H S q i j) +
  join w (lineD M (i+j)) (times (U S i) (J1 w M S q j)) +
  join w (lineD M (i+j)) (times (U S j) (J1 w M S q i))

lemma read1 (fi : Fits M S i i) (ha : S.a = w.a) (q : Bool) :
    Reads w S q (arm1 S (lam S q) (d q) i) (J1 w M S q i) := by
  have a := end_read fi ha q (d q) (leg (mag i) true) (leg (mag i) false)
  have b := next_read fi ha q ((speed (mag i) true).fac (Late.current S))
    ((speed (mag i) false).fac (Late.current S)) (bg_read w S q)
  refine ⟨cjoin M fi.pos ((cF _ _ _).cut w),?_⟩
  intro s t ht
  simp only [arm1,Arm.extra,oneVertex,mul_add,a.2 s t ht,b.2 s t ht]
  let A := endV S q (d q) (leg (mag i) true) (leg (mag i) false)
  let B := times (U S i) (fun _ t => P S q t * chi S (lam S q))
  have ca : cv w A := vc.cut (v := A) (fun b => (oscGood (lam S q)).1.mul
    ((if b then leg (mag i) true else leg (mag i) false).reg.const_mul (d q))) w
  have cb : cv w B := ((cU S i).cut w).times (bg_read w S q).1
  have e : F S q i = A+B := by
    funext r x; cases r <;> simp [A,B,F,times,endV,K] <;> ring
  rw [J1,e,join_sum M fi.pos ca cb s ht]
  congr 2
  funext r x
  cases r <;> rfl

lemma nextU (fit : Fits M S r i) (ha : S.a = w.a) (q : Bool)
    (j : Vec) {a : Arm z} {f : V} (h : Reads w S q a f) :
    Reads w S q (oneVertex S (lam S q) r j a)
      (join w (lineD M i) (times (U S j) f)) := by
  have d := next_read fit ha q ((speed (mag j) true).fac (Late.current S))
    ((speed (mag j) false).fac (Late.current S)) h
  rw [show (fun b : Bool => (if b then (speed (mag j) true).fac (Late.current S)
      else (speed (mag j) false).fac (Late.current S)).f) = U S j by
    funext b; cases b <;> rfl] at d
  exact d

lemma nextG (fit : Fits M S r i) (ha : S.a = w.a) (q : Bool)
    (j k : Vec) {a : Arm z} {f : V} (h : Reads w S q a f) :
    Reads w S q (twoVertex S (lam S q) r j k a)
      (join w (lineD M i) (times (G S j k) f)) := by
  have d := next_read fit ha q ((gradient j k true).fac (pair S))
    ((gradient j k false).fac (pair S)) h
  rw [show (fun b : Bool => (if b then (gradient j k true).fac (pair S)
      else (gradient j k false).fac (pair S)).f) = G S j k by
    funext b; cases b <;> rfl] at d
  exact d

lemma read2 (fi : Fits M S i i) (fj : Fits M S j j) (fij : Fits M S (i+j) (i+j))
    (ha : S.a = w.a) (q : Bool) :
    Reads w S q (arm2 S (lam S q) (d q) i j) (J2 w M S q i j) := by
  have a := end_read fij ha q (d q^2) (light2 i j true) (light2 i j false)
  have b := nextU fij ha q i (read1 fj ha q)
  have c := nextU fij ha q j (read1 fi ha q)
  have g := nextG fij ha q i j (bg_read w S q)
  refine ⟨((cjoin M fij.pos ((cH _ _ _ _).cut w)).plus b.1).plus c.1,?_⟩
  intro s t ht
  let A := endV S q (d q^2) (light2 i j true) (light2 i j false)
  let B := times (G S i j) (fun _ t => P S q t * chi S (lam S q))
  have ca : cv w A := vc.cut (v := A) (fun b => (oscGood (lam S q)).1.mul
    ((if b then light2 i j true else light2 i j false).reg.const_mul _)) w
  have cb : cv w B := ((cG S i j).cut w).times (bg_read w S q).1
  have e : H S q i j = A+B := by
    funext r x; cases r <;> simp [A,B,H,times,endV,K,light2,Q.prod,Late.W.times] <;> ring
  simp only [arm2,Arm.extra,mul_add,a.2 s t ht,b.2 s t ht,c.2 s t ht,g.2 s t ht,
    J2,Pi.add_apply,e,join_sum M fij.pos ca cb s ht]
  unfold A B
  ring

def J3 (w : Cutoffs) (M : Model) (S : Setup) (q : Bool) (i j k l : Vec) :=
  join w (lineD M l) (T S q i j k) +
  join w (lineD M l) (times (U S i) (J2 w M S q j k)) +
  join w (lineD M l) (times (U S j) (J2 w M S q i k)) +
  join w (lineD M l) (times (U S k) (J2 w M S q i j)) +
  join w (lineD M l) (times (G S i j) (J1 w M S q k)) +
  join w (lineD M l) (times (G S i k) (J1 w M S q j)) +
  join w (lineD M l) (times (G S j k) (J1 w M S q i))

lemma read3 (fi : Fits M S i i) (fj : Fits M S j j) (fk : Fits M S k k)
    (fij : Fits M S (i+j) (i+j)) (fik : Fits M S (i+k) (i+k)) (fjk : Fits M S (j+k) (j+k))
    (f : Fits M S (i+j+k) l) (ha : S.a = w.a) (q : Bool) :
    Reads w S q (arm3 S (lam S q) (d q) i j k) (J3 w M S q i j k l) := by
  have a := end_read f ha q (d q^3) (light3 i j k true) (light3 i j k false)
  have b := nextU f ha q i (read2 fj fk fjk ha q)
  have c := nextU f ha q j (read2 fi fk fik ha q)
  have e := nextU f ha q k (read2 fi fj fij ha q)
  have r := nextG f ha q i j (read1 fk ha q)
  have u := nextG f ha q i k (read1 fj ha q)
  have v := nextG f ha q j k (read1 fi ha q)
  have eq : endV S q (d q^3) (light3 i j k true) (light3 i j k false) = T S q i j k := by
    funext s x
    cases s <;> simp only [endV,T,K,light3,light2,Q.prod,Late.W.times,ite_true,ite_false,Bool.false_eq_true] <;> ring
  rw [eq] at a
  refine ⟨((((((a.1.plus b.1).plus c.1).plus e.1).plus r.1).plus u.1).plus v.1),?_⟩
  intro s t ht
  simp only [arm3,Arm.extra,mul_add,a.2 s t ht,b.2 s t ht,c.2 s t ht,e.2 s t ht,
    r.2 s t ht,u.2 s t ht,v.2 s t ht,J3,Pi.add_apply]

lemma spread (M : Model) (hi : 0 < mag i) (hj : 0 < mag j) (hij : 0 < mag (i+j))
    (hl : 0 < mag l) (k : Vec) (q : Bool) (s : Bool) {t} (ht : inside w t) (S : Setup) :
    join w (lineD M l) (times (U S k) (J2 w M S q i j)) s t =
    join w (lineD M l) (times (U S k) (join w (lineD M (i+j)) (H S q i j))) s t +
    join w (lineD M l) (times (U S k) (join w (lineD M (i+j)) (times (U S i) (J1 w M S q j)))) s t +
    join w (lineD M l) (times (U S k) (join w (lineD M (i+j)) (times (U S j) (J1 w M S q i)))) s t := by
  have hu := (cU S k).cut w
  have p := hu.times (cjoin M hij ((cH S q i j).cut w))
  have b := hu.times (cjoin M hij (((cU S i).cut w).times (cjoin M hj ((cF S q j).cut w))))
  have c := hu.times (cjoin M hij (((cU S j).cut w).times (cjoin M hi ((cF S q i).cut w))))
  erw [← join_sum M hl p b s ht,← join_sum M hl (p.plus b) c s ht]
  apply jcong
  intro a x _
  simp only [J2,J1,Pi.add_apply,times,mul_add]

end MWZ.Link
