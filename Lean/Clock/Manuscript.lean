module
public import Clock.Leading
/-! Generated from main.tex by Lean/sync.py. Do not edit by hand.
Notation is specified by the symbol map in that script. -/
open Complex
@[expose] public noncomputable section
namespace Clock.TeX

def background (α mass l : ℂ) := (α/(((mass^2)-(l^2))+(3*I*l)))

-- A.21. w = λ ± μ, z = Δ±.
def vertices (c l w z α χbar : ℂ) : ℂ × ℂ × ℂ × ℂ :=
  ⟨1,
   -((((1-c)*χbar)/α)*((w^2)+(9/4))),
   ((2*I*(1-c)*l)/z),
   -(((2*((1-c)^2)*(l^2)*χbar)/α)*(((3/2)-(I*w))/z))⟩

-- B.7, B.11, B.13, B.16. Independent targets in the order (d,b,e,c).
def diagrams (c l z g q H : ℂ) (v : ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  let (C0,C2,M0,M1) := v
  let Ad := (c*g*q)
  let Ab := ((M0/2)*((3*C0)+C2)*Ad)
  let Ae := (((1-c)*((3*c)+C2)*Ad)-((c^2)*(1-c)*g*z*H))
  let Ac := ((2*(1-c)*M1*Ad)-((((c^2)*((1-c)^2)*(l^2))/z)*g*H))
  (Ad,Ab,Ae,Ac)

-- (3.32), (3.46), (C.8) after stripping the common kinematic factors.
def collapsed (c l m : ℝ) :=
  ((c^2)*((1-((2*(1-c)*(l^2))/(m*(l+m))))^2))
def singleSoft (c l m r t u : ℝ) :=
  ((c^2)*((((2*(1-c)*l*(l-m))/(l+m))*(1-(((1-c)*(l^2))/(m^2)))*(tri (fun x => ((x*(1-(2*x)))/((l+m)-(2*l*x)))) r t u))+((1-(((1-c)*l)/m))*(1-((2*(1-c)*(l^2))/(m*(l+m)))))))
def squeezed (c l m : ℝ) :=
  ((c^2)*(1-((2*(1-c)*(l^2))/(m*(l+m)))))
def hard_C (c l m : ℝ) := ((1-c)*((l-m)/(l+m)))
def hard_M (c l m : ℝ) := -((2*(1-c)*l)/m)
def hard_N (c l m : ℝ) := ((2*((1-c)^2)*(l^2))/(m*(l+m)))

-- Three individual large-parameter coefficients relative to (d).
def weight_b (c l m : ℝ) :=
  -((((1-c)*l)/m)*(3+((1-c)*((l-m)/(l+m)))))
def weight_e (c l m r t u : ℝ) :=
  ((1-c)*(l-m)*(((1-c)/(l+m))+(c*(tri (fun x => ((1-(2*x))/((l+m)-(2*l*x)))) r t u))))
def weight_c (c l m r t u : ℝ) :=
  (((2*((1-c)^2)*(l^2))/m)*(((2*(1-c))/(l+m))+(c*(tri (fun x => ((1-x)/((l+m)-(2*l*x)))) r t u))))

-- (3.45). Comparison target for the triangle sum.
def response (l m r t u : ℝ) :=
  (tri (fun x => ((1-x)/((l+m)-(2*l*x)))) r t u)
end Clock.TeX
