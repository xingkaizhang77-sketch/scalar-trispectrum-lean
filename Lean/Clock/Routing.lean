module
public import Clock.HardLine
/-! The finite-interval reductions act linearly on two unevaluated integrals.
Couplings here strip α and Λ. J is a Lorentz contraction and D a cosmic
derivative. No division by a graph amplitude is used. -/
open Complex Set
@[expose] public noncomputable section
namespace Clock.Bulk
open InIn

abbrev Four := ℂ × ℂ × ℂ × ℂ
def sum (p : Four) := p.1 + p.2.1 + p.2.2.1 + p.2.2.2
def scale (q : ℂ) (p : Four) : Four := (p.1*q,p.2.1*q,p.2.2.1*q,p.2.2.2*q)

/-- Stripped charged cubic, neutral cubic and neutral quartic. -/
def charged (d h q j : ℂ) := -q+2*d*h*j
def cubic (d l : ℂ) := -2*d*l
def quartic (d : ℂ) := 2*d
def source (d l h q v : ℂ) := -I*q+cubic d l*h*v

/-- Two placements of the mixing. Divide by the direct cubic −1. -/
def hard (d l t z h q : ℂ) : Four :=
  (q, -quartic d*h*current z t q,
    -cubic d l*pinch z (-I*(q+q)),
    -cubic d l*pinch z (cubic d l*h*move z t q))

/-- Three choices of the mixed leg. In the last graph each derivative of
a pair represents two routings. H = −2 i times the bare mixed slope integral
in units of the quartic (the SK difference in Q has reversed branch order). -/
def route (d l t z h q H : ℂ) : Four :=
  let v := move z t q
  let j := current z t q
  let b := (1-d)*(I/2*H) + (-I*d*h)*(v+v)
  let r := q+q+q
  (q, -I*cubic d l*pinch z (charged d h r j),
    -I*quartic d*split z (source d l h r v) b,
    -I*cubic d l^2*pinch z b)

lemma hard_eq (d l t z h q : ℂ) (ht : t = l*I) :
    hard d l t z h q = scale q (1,C d t z h,Clock.M d t z,N d t z h) := by
  subst t
  simp only [hard,scale,quartic,cubic,pinch,current,move,C,Clock.M,N,Prod.mk.injEq]
  refine ⟨by ring,by ring,by ring,?_⟩
  rw [mul_pow,I_sq]
  ring

/-- One identity per topology, including the coefficient of the independent
mixed integral in each of (e) and (c). -/
lemma route_eq (d l t z h q H : ℂ) (ht : t = l*I) (hh : h*(3-z-t)*(z-t)=1) :
    route d l t z h q H =
    (q,Clock.M d t z/2*(3+C d t z h)*q,
      d*(3*(1-d)+C d t z h)*q-(1-d)*d*z*H,
      2*d*N d t z h*q+(1-d)*d^2*t^2/z*H) := by
  subst t
  simp only [route,charged,quartic,cubic,source,pinch,split,current,move,C,Clock.M,N,
    Prod.mk.injEq]
  refine ⟨trivial,by ring,?_,?_⟩
  · have e := I_sq
    linear_combination -3*d^2*q*hh +
      (-(3*d*q) + d*z*(1-d)*H + 4*d^2*h*z*(3-z-l*I)*q)*e
  · rw [mul_pow l,I_sq]
    linear_combination (d^2*l^2/z*(4*d*h*(3-z-l*I)*q+(1-d)*H))*I_sq

variable {z t : ℂ} (w : Window z t)

lemma cut_sum (U V : Leg) {F G : Wave} (A : Sol U.k z F) (B : Sol V.k z G) (hz : z ≠ 0) :
    cut w U A + cut w V B = pinch z (w.mass (U.f*F+V.f*G)) := by
  rw [cut_eq w U A hz,cut_eq w V B hz,mass_add w (U.cf.mul A.cf) (V.cf.mul B.cf)]
  unfold pinch
  ring

def surface (w : Window z t) (f v : Wave) :=
  (w.surf (vel v)+(z+t)*w.surf f)/2

/-- Both ordered placements of each hard mixing, with the two displayed
endpoint corrections from moving light derivatives. -/
def rawPair (U V : Leg) (A : Kernel U.k z) (B : Kernel V.k z) (d l h : ℂ) : Four :=
  let q := w.avg (U.f*V.f)
  let j := w.avg (cross U V (-U.k^2)) + surface w (U.f*V.f) (dp U V)
  let a := cut w U (w.solve A _ (ccharge w V)) + cut w V (w.solve B _ (ccharge w U))
  let b := cut w U (w.solve A _ (cneutral w V d l h)) +
    cut w V (w.solve B _ (cneutral w U d l h))
  (q,-quartic d*h*j,-cubic d l*a,
    -cubic d l*(b-pinch z (cubic d l*h*w.surf (U.f*V.f))))

theorem pair_integrals (U V : Leg) (A : Kernel U.k z) (B : Kernel V.k z) (d l h : ℂ)
    (hk : V.k^2=U.k^2) (hz : z ≠ 0) :
    rawPair w U V A B d l h = hard d l t z h (w.avg (U.f*V.f)) := by
  have e := pair U V hk
  have p : U.f*charge w V+V.f*charge w U =
      (-I) • (w.P*(U.f*V.f)+w.P*(U.f*V.f)) := by
    ext x : 1
    simp only [charge,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have r : U.f*neutral w V d l h+V.f*neutral w U d l h =
      (cubic d l*h) • (w.P*vel (dp U V)) := by
    ext x : 1
    simp only [cubic,neutral,dp,dprod,vel,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have cf := w.cp.mul (U.cf.mul V.cf)
  unfold rawPair surface hard
  dsimp only
  rw [closed_avg w e,cut_sum w _ _ _ _ hz,cut_sum w _ _ _ _ hz,p,r,
    mass_scale,mass_scale,mass_add w cf cf,mass_phase,mass_phase,
    ← ibp w (cdp U V) e.first]
  unfold pinch
  congr 1
  exact Prod.ext rfl (Prod.ext rfl (by ring))
end Clock.Bulk
