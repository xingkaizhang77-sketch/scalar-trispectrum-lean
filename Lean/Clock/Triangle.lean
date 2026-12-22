module
public import Clock.Routing
/-! Single-soft triangle. The first leg U is singled out at the neutral
vertex in (b) and at the charged mixing in (e),(c). -/
open Complex
@[expose] public noncomputable section
namespace Clock.Bulk
variable {z t : ℂ} (w : Window z t) (U V W : Leg)
  (A : Kernel U.k z) (B : Kernel V.k z) (C : Kernel W.k z)
  (d l h : ℂ) (a : ℂ)

def lightSource :=
  (-1:ℂ) • (w.P*(V.f*W.f)) + (2*d*h) • (w.P*cross V W a)

lemma clight : Reg (lightSource w V W d h a) :=
  ((w.cp.mul (V.cf.mul W.cf)).const_smul _).add ((w.cp.mul (ccross V W a)).const_smul _)

def legB := cut w U (w.solve A _ (clight w V W d h a))

lemma legB_eq (hz : z ≠ 0) :
    legB w U V W A d h a = pinch z (charged d h (w.avg (U.f*V.f*W.f))
      (w.avg (cross V W a*U.f))) := by
  unfold legB
  rw [cut_eq w _ _ hz]
  have e : U.f*lightSource w V W d h a =
      (-1:ℂ) • (w.P*(U.f*V.f*W.f))+(2*d*h) • (w.P*(cross V W a*U.f)) := by
    ext x : 1
    simp only [lightSource,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,mass_add w ((w.cp.mul ((U.cf.mul V.cf).mul W.cf)).const_smul _)
    ((w.cp.mul ((ccross V W a).mul U.cf)).const_smul _),mass_scale,mass_scale,
    mass_phase,mass_phase,charged,neg_one_mul]

def bare := w.solve A _ (ccharge w U)
def bareSlope := w.mass (vel (dp V W)*(bare w U A).f)
def slope (p r : ℂ) := (1-d)*p+(-I*d*h)*r

variable (ht : t = l*I) (hh : h*(3-z-t)*(z-t)=1)
include ht hh in
lemma slope_eq :
    w.mass (vel (dp V W)*(shiftSol w U (bare w U A) d l h ht hh).f) =
    slope d h (bareSlope w U V W A) (w.avg (vel (dp V W)*U.f)) := by
  have e : vel (dp V W)*(shiftSol w U (bare w U A) d l h ht hh).f =
      (1-d) • (vel (dp V W)*(bare w U A).f)+(-I*d*h) • (w.P*(vel (dp V W)*U.f)) := by
    ext x : 1
    simp only [shiftSol,shifted,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have cv := cvel (cdp V W)
  rw [e,mass_add w ((cv.mul (bare w U A).cont).const_smul _)
    ((w.cp.mul (cv.mul U.cf)).const_smul _),mass_scale,mass_scale,mass_phase]
  rfl

def legE (ht : t = l*I) (hh : h*(3-z-t)*(z-t)=1) :=
  joint w V W a (shiftSol w U (bare w U A) d l h ht hh)

lemma legE_eq (hk : U.k^2 = V.k^2+W.k^2+2*a) :
    legE w U V W A d l h a ht hh =
      split z (source d l h (w.avg (U.f*V.f*W.f)) (w.avg (vel U.v*V.f*W.f)))
        (slope d h (bareSlope w U V W A) (w.avg (vel (dp V W)*U.f))) := by
  unfold legE
  rw [joint_eq w _ _ _ _ hk,slope_eq]
  have e : V.f*W.f*full w U d l h =
      (-I) • (w.P*(U.f*V.f*W.f))+(cubic d l*h) • (w.P*(vel U.v*V.f*W.f)) := by
    ext x : 1
    simp only [full,charge,neutral,cubic,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,mass_add w ((w.cp.mul ((U.cf.mul V.cf).mul W.cf)).const_smul _)
    ((w.cp.mul (((cvel U.cv).mul V.cf).mul W.cf)).const_smul _),
    mass_scale,mass_scale,mass_phase,mass_phase]
  rfl

def legC (ht : t = l*I) (hh : h*(3-z-t)*(z-t)=1) :=
  let G := shiftSol w U (bare w U A) d l h ht hh
  cut w V (w.solve B _ ((cvel W.cv).mul G.cont)) +
  cut w W (w.solve C _ ((cvel V.cv).mul G.cont))

lemma legC_eq (hz : z ≠ 0) :
    legC w U V W A B C d l h ht hh =
      pinch z (slope d h (bareSlope w U V W A) (w.avg (vel (dp V W)*U.f))) := by
  let G := shiftSol w U (bare w U A) d l h ht hh
  have e : V.f*(vel W.v*G.f)+W.f*(vel V.v*G.f) = vel (dp V W)*G.f := by
    ext x : 1
    simp only [vel,dp,InIn.dprod,Pi.mul_apply,Pi.add_apply]
    ring
  unfold legC
  dsimp only
  rw [cut_sum w _ _ _ _ hz,e,slope_eq]

lemma avg_sum {f g r : Wave} (hf : Reg f) (hg : Reg g) (hr : Reg r) :
    w.avg f + w.avg g + w.avg r = w.avg (f+g+r) := by
  simp only [← mass_phase, mul_add]
  rw [mass_add w ((w.cp.mul hf).add (w.cp.mul hg)) (w.cp.mul hr),
    mass_add w (w.cp.mul hf) (w.cp.mul hg)]

lemma slopes :
    w.avg (vel U.v*V.f*W.f)+w.avg (vel V.v*W.f*U.f)+w.avg (vel W.v*U.f*V.f) =
      w.avg (vel (triD U V W)) ∧
    w.avg (vel (dp V W)*U.f)+w.avg (vel (dp W U)*V.f)+w.avg (vel (dp U V)*W.f) =
      w.avg (vel (triD U V W))+w.avg (vel (triD U V W)) := by
  rw [avg_sum w (((cvel U.cv).mul V.cf).mul W.cf) (((cvel V.cv).mul W.cf).mul U.cf)
        (((cvel W.cv).mul U.cf).mul V.cf),
      avg_sum w ((cvel (cdp V W)).mul U.cf) ((cvel (cdp W U)).mul V.cf)
        ((cvel (cdp U V)).mul W.cf)]
  constructor
  · congr 1
    ext x : 1
    simp only [vel,triD,dp,InIn.dprod,Pi.mul_apply,Pi.add_apply]
    ring
  · rw [← two_mul,← mass_phase,← mass_phase,← mass_scale]
    congr 1
    ext x : 1
    simp only [vel,triD,dp,InIn.dprod,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

variable (b c : ℂ)
def mixed := -2*I*(bareSlope w U V W A+bareSlope w V W U B+bareSlope w W U V C)

/-- Before reduction. The subtractions after each cyclic sum are the
remaining total derivatives of the common product of three light legs. -/
def rawTriangle (ht : t = l*I) (hh : h*(3-z-t)*(z-t)=1) : Four :=
  let f := U.f*V.f*W.f
  let s := w.surf f
  let r := -I*d*h*(s+s)
  let J := surface w f (triD U V W)
  let X := legB w U V W A d h b+legB w V W U B d h c+legB w W U V C d h a
  let Y := legE w U V W A d l h b ht hh + legE w V W U B d l h c ht hh +
    legE w W U V C d l h a ht hh
  let Z := legC w U V W A B C d l h ht hh + legC w V W U B C A d l h ht hh +
    legC w W U V C A B d l h ht hh
  (w.avg f, -I*cubic d l*(X+pinch z (2*d*h*J)),
    -I*quartic d*(Y-split z (cubic d l*h*s) r), -I*cubic d l^2*(Z-pinch z r))

set_option maxHeartbeats 1200000 in
theorem triangle_integrals (hz : z ≠ 0)
    (ha : W.k^2 = U.k^2+V.k^2+2*a) (hb : U.k^2 = V.k^2+W.k^2+2*b)
    (hc : V.k^2 = W.k^2+U.k^2+2*c) :
    rawTriangle w U V W A B C d l h a b c ht hh =
    route d l t z h (w.avg (U.f*V.f*W.f)) (mixed w U V W A B C) := by
  have e := triple U V W a b c ha hb hc
  have hJ := closed_avg w e
  have hD := ibp w (v := triD U V W)
    (fun x hx => (e.second x hx).continuousAt.continuousWithinAt) e.first
  have hS := slopes w U V W
  have v := avg_sum w ((ccross U V a).mul W.cf) ((ccross V W b).mul U.cf)
    ((ccross W U c).mul V.cf)
  unfold triJ at hJ
  rw [← v] at hJ
  have hH : I/2*mixed w U V W A B C =
      bareSlope w U V W A+bareSlope w V W U B+bareSlope w W U V C := by
    unfold mixed
    rw [← mul_assoc,show I/2*(-2*I) = 1 by linear_combination -I_sq,one_mul]
  simp only [rawTriangle,route,surface,legB_eq _ _ _ _ _ _ _ _ hz,
    legE_eq _ _ _ _ _ _ _ _ _ _ _ ha,legE_eq _ _ _ _ _ _ _ _ _ _ _ hb,
    legE_eq _ _ _ _ _ _ _ _ _ _ _ hc,legC_eq _ _ _ _ _ _ _ _ _ _ _ _ hz,
    show V.f*W.f*U.f = U.f*V.f*W.f by ring,
    show W.f*U.f*V.f = U.f*V.f*W.f by ring, hH, Prod.mk.injEq]
  refine ⟨trivial,?_,?_,?_⟩
  · rw [← hJ]
    unfold charged pinch
    ring
  · rw [← hD]
    unfold split source slope
    rw [show w.avg (vel U.v*V.f*W.f) = _ from eq_sub_of_add_eq (eq_sub_of_add_eq hS.1)]
    rw [show w.avg (vel (dp V W)*U.f) = _ from eq_sub_of_add_eq
      (eq_sub_of_add_eq hS.2)]
    ring
  · rw [← hD]
    unfold pinch slope
    rw [show w.avg (vel (dp V W)*U.f) = _ from eq_sub_of_add_eq
      (eq_sub_of_add_eq hS.2)]
    ring
end Clock.Bulk
