module
public import MWZ.LinkPath
open Complex Set MeasureTheory Filter Clock Clock.Bulk MWZ.Window
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace MWZ.Link
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Late
def lam (S : Setup) (q : Bool) := if q then S.l else -S.l
def d (q : Bool) := if q then -I else I
def P (S : Setup) (q : Bool) := Bulk.power (ix (lam S q))
def K (i : Vec) : V := fun b => (leg (mag i) b).f
def U (S : Setup) (i : Vec) : V := fun b t => current S * (speed (mag i) b).f t
def G (S : Setup) (i j : Vec) : V := fun b t => pair S * (gradient i j b).f t
def F (S : Setup) (q : Bool) (i : Vec) : V := fun b t =>
  P S q t * (d q*K i b t + chi S (lam S q)*U S i b t)
def H (S : Setup) (q : Bool) (i j : Vec) : V := fun b t =>
  P S q t * ((d q)^2*K i b t*K j b t + chi S (lam S q)*G S i j b t)
def T (S : Setup) (q : Bool) (i j k : Vec) : V := fun b t =>
  P S q t * ((d q)^3*K i b t*K j b t*K k b t)
def W (i : Vec) := extNorm (mag i)
def lineD (M : Model) (r : Vec) : Bond := fun b x s y =>
  let h := BD.Schlafli.mode (mag r) M.m
  MWZ.line x y b s (heavy (h x) (h y))
lemma symD (M : Model) (r : Vec) : symmetry (lineD M r) :=
  fun _ _ _ _ => (Dyson.swap_line _ _ _ _ _).symm

lemma ext_light (i : Vec) (h : 0 < mag i) (b : Bool) (t : ℝ) :
    Window.external i false b t = W i * K i b t ∧
    (-(t:ℂ)) * Window.external i true b t = W i * (speed (mag i) b).f t := by
  have e : (Real.sqrt (2*(mag i)^3):ℂ)^2 = 2*(mag i:ℂ)^3 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2*(mag i)^3)
  cases b <;> constructor <;>
    simp [Window.external,Light.external,Light.slope,Light.u,Light.du,W,K,speed,leg,light,plane,vel,
      extNorm,sg,ix,← exp_conj, -Real.sqrt_mul, -Real.sqrt_mul',← e] <;>
    ring_nf

lemma grad_eq (i j : Vec) (b : Bool) (t : ℝ) :
    (gradient i j b).f t = -((speed (mag i) b).f t*(speed (mag j) b).f t) +
      fac true i j t*K i b t*K j b t := by
  simp [gradient,Q.sum0,Q.insert,Q.fac,Late.W.times,tSquare,K,fixed,fac]
  ring

lemma phase_eq (l t : ℝ) (ht : t < 0) : Modes.osc l (-t) = Bulk.power (ix l) t := by
  unfold Modes.osc Bulk.power
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (neg_pos.mpr ht).ne'),
    ← ofReal_log (neg_pos.mpr ht).le]
  unfold ix
  push_cast
  ring_nf

lemma phase_star (l t : ℝ) : conj (Modes.osc l t) = Modes.osc (-l) t := by
  simp [Modes.osc,← exp_conj,ix]
lemma bg_star (M : Model) : conj M.BG = χ M.α (-M.l) M.m := by
  simp [Model.BG,χ,ix,map_ofNat]
lemma phasePair (S : Setup) (q : Bool) (t : ℝ) (ht : t < 0) :
    P S q t * P S (!q) t = 1 := by
  have e : lam S (!q) = -lam S q := by cases q <;> simp [lam]
  unfold P
  rw [e,← phase_eq _ _ ht,← phase_eq _ _ ht]
  unfold Modes.osc
  rw [← exp_add]
  simp [ix]

def light1 (M : Model) (i : Vec) (q x b : Bool) (t : ℝ) :=
  factor M t (.mixing q x) * Window.external i x b t
def lightPair (M : Model) (i j : Vec) (q : Bool) (x : Option Bool) (b : Bool) (t : ℝ) :=
  2 * factor M t (.charged q x i j) * Window.external i (timeFlag x) b t *
    Window.external j (timeFlag x) b t
def lightTriple (M : Model) (i j k : Vec) (q b : Bool) (t : ℝ) :=
  6 * factor M t (.contact q) * Window.external i false b t *
    Window.external j false b t * Window.external k false b t
def current1 (M : Model) (i : Vec) (b : Bool) (t : ℝ) :=
  factor M t .current * Window.external i true b t
def neutral2 (M : Model) (i j : Vec) (x b : Bool) (t : ℝ) :=
  2 * factor M t (.neutral x i j) * Window.external i (!x) b t * Window.external j (!x) b t

variable (M : Model) (X : Late.Legs) {a : ℝ} (ha : a < 0)
local notation "S" => Late.physical M X ha

lemma vel_ext (i : Vec) (hi : 0 < mag i) (b : Bool) (t : ℝ) (ht : t < 0) :
    Window.external i true b t = W i * (speed (mag i) b).f t / (-(t:ℂ)) := by
  rw [← (ext_light i hi b t).2,mul_comm]
  exact (mul_div_cancel_right₀ _ (neg_ne_zero.mpr (ofReal_ne_zero.mpr ht.ne))).symm
lemma ml : (S).l = M.l := rfl
lemma mm : (S).m = M.m := rfl
lemma mc : (S).c = M.c := rfl
lemma match1 (i : Vec) (hi : 0 < mag i) (q b : Bool) (t : ℝ) (ht : t < 0) :
    (∑ x, light1 M i q x b t) = (M.α:ℂ)/M.Λ * W i * F S q i b t := by
  have e := ofReal_ne_zero.mpr ht.ne
  cases q <;>
    simp [map_ofNat,light1,factor,Window.charge,F,U,d,lam,P,chi_eq,Late.current,
      ml,mm,mc,(ext_light i hi b t).1,vel_ext i hi b t ht,phase_star] <;>
    simp only [phase_eq _ _ ht,bg_star] <;>
    simp only [Model.BG,χ,ofReal_one] <;>
    field_simp <;> ring

lemma match2 (i j : Vec) (hi : 0 < mag i) (hj : 0 < mag j) (q b : Bool)
    (t : ℝ) (ht : t < 0) :
    (∑ x, lightPair M i j q x b t) = (M.α:ℂ)/M.Λ^2 * W i * W j * H S q i j b t := by
  have e := ofReal_ne_zero.mpr ht.ne
  cases q <;>
    simp [map_ofNat,Fintype.sum_option,lightPair,factor,Window.charge,H,G,d,lam,P,chi_eq,Late.pair,
      ml,mm,mc,(ext_light i hi b t).1,(ext_light j hj b t).1,vel_ext i hi b t ht,vel_ext j hj b t ht,
      phase_star,grad_eq,timeFlag,fac] <;>
    simp only [phase_eq _ _ ht,bg_star] <;>
    simp only [Model.BG,χ,ofReal_one] <;>
    field_simp <;> ring

lemma match3 (i j k : Vec) (hi : 0 < mag i) (hj : 0 < mag j) (hk : 0 < mag k) (q b : Bool)
    (t : ℝ) (ht : t < 0) :
    lightTriple M i j k q b t = (M.α:ℂ)/M.Λ^3 * W i * W j * W k * T S q i j k b t := by
  have hi3 : I^3= -I := by rw [pow_succ,I_sq]; ring
  cases q <;>
    simp [map_ofNat,lightTriple,factor,Window.charge,T,d,lam,P,
      ml,(ext_light i hi b t).1,(ext_light j hj b t).1,(ext_light k hk b t).1,phase_star] <;>
    simp only [phase_eq _ _ ht] <;> ring_nf
  simp [hi3]

lemma matchU (i : Vec) (hi : 0 < mag i) (b : Bool) (t : ℝ) (ht : t < 0) :
    current1 M i b t = W i/M.Λ * U S i b t := by
  have e := ofReal_ne_zero.mpr ht.ne
  simp only [current1,factor,vel_ext i hi b t ht,U,Late.current,ml,mc]
  field_simp

lemma matchG (i j : Vec) (hi : 0 < mag i) (hj : 0 < mag j) (b : Bool)
    (t : ℝ) (ht : t < 0) :
    (∑ x, neutral2 M i j x b t) = W i * W j/M.Λ^2 * G S i j b t := by
  have e := ofReal_ne_zero.mpr ht.ne
  simp [neutral2,factor,G,Late.pair,mc,(ext_light i hi b t).1,(ext_light j hj b t).1,
      vel_ext i hi b t ht,vel_ext j hj b t ht,grad_eq,fac]
  field_simp
  ring
end MWZ.Link
