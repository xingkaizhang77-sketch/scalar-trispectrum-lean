module
public import Clock.HardQuadrature
/-! Generated from main.tex by finite_tex.py. The symbol dictionary for
J, cross, g, Q and the hard mixed integral is checked there. -/
open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Clock.TeX

-- (A.22)–(A.24), including the common normalization from (A.7).
def finiteVertex (c l z : ℂ) : ℂ := (c*(1+((2*(1-c)*(l^2))/(z*(z-(I*l))))))

def collapsedFinite (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) : ℝ :=
  let K := k₁+k₂
  let L := k₃+k₄
  let prodK := k₁*k₂*k₃*k₄
  let X := ks^2/(K*L)
  let N := (((α^2)*(((k₁+k₂)*L)^(3/2:ℝ)))/(32*m*(Λ^4)*(prodK^3)*(1-(Real.exp (-(2*Real.pi*m))))))
  (2*N) * (
    ((Complex.normSq (finiteVertex c l (Δ (-m)) * J (l-m)))*((((Real.exp ((Real.pi*(l-m))))+(Real.exp (-(Real.pi*(l+m)))))*(Real.cos ((l-m)*(Real.log (L/K)))))-((1-(Real.exp (-(2*Real.pi*m))))*(Real.sin (((l-m)*|Real.log (L/K)|)))))) +
    ((Complex.normSq (finiteVertex c l (Δ m) * J (l+m)))*((((Real.exp ((Real.pi*(l-m))))+(Real.exp (-(Real.pi*(l+m)))))*(Real.cos ((l+m)*(Real.log (L/K)))))+((1-(Real.exp (-(2*Real.pi*m))))*(Real.sin (((l+m)*|Real.log (L/K)|))))))) +
  (4*N*(Complex.re (((((Real.exp ((Real.pi*(l-m))))+(Real.exp (-(Real.pi*(l+m)))))+(I*(1-(Real.exp (-(2*Real.pi*m))))))*(finiteVertex c l (Δ m))*(conj (finiteVertex c l (Δ (-m))))*(cross l m)*((X:ℂ)^ix m))))*(Real.cos (l*(Real.log (L/K)))))

-- (B.18)–(B.19). j=m is the minus branch and j=−m the plus branch.
def singleCoefficient (c l z g q H : ℂ) : ℂ :=
  ((c^2)*g*((q+((1-c)*(((4+((3*I*l)/z))*q)-(z*H))))+(((1-c)^2)*((((4*(l^2))/(z*(z-(I*l))))*q)-(((l^2)/z)*H)))))

def singleFinite (α Λ c l m k₁ k₂ k₃ k₄ : ℝ) : ℝ :=
  let K := k₁+k₂+k₃
  let r := k₁/K
  let t := k₂/K
  let u := k₃/K
  let A := fun j => singleCoefficient c l (Δ (-j)) (BD.g l m (-j))
    (Q (l-j) r t u) (Bulk.SK.triangleQuadrature l j r t u)
  let Am := A m
  let Ap := A (-m)
  ((α^2)/(4*(Λ^4)*((k₁*k₂*k₃)^2)*(k₄^3))) * (
    (‖Am‖*(((k₁+k₂+k₃)/k₄)^(-(3/2:ℝ)))*(Real.cos (((l-m)*(Real.log ((k₁+k₂+k₃)/k₄)))-Am.arg))) +
    (‖Ap‖*(((k₁+k₂+k₃)/k₄)^(-(3/2:ℝ)))*(Real.cos (((l+m)*(Real.log ((k₁+k₂+k₃)/k₄)))-Ap.arg))))

-- (C.6)–(C.7).
def squeezedCoefficient (c g V w j : ℂ) : ℂ :=
  (c*g*V*-(2*I*(Complex.sinh (((((Real.pi:ℂ)*w)/2)-((I*(Real.pi:ℂ))/4)))))*j)

def squeezedFinite (α Λ c l m k₁ k₂ k₃ : ℝ) : ℝ :=
  let A := fun y => squeezedCoefficient c (BD.g l m y) (finiteVertex c l (Δ y)) (↑(l+y:ℝ)) (J (l+y))
  let Am := A (-m)
  let Ap := A m
  (((α^2)*((k₁+k₂)^3))/(2*(Λ^3)*((k₁*k₂*k₃)^3))) * (
    (‖Am‖*(((k₁+k₂)/k₃)^(-(3/2:ℝ)))*(Real.cos (((l-m)*(Real.log ((k₁+k₂)/k₃)))-Am.arg))) +
    (‖Ap‖*(((k₁+k₂)/k₃)^(-(3/2:ℝ)))*(Real.cos (((l+m)*(Real.log ((k₁+k₂)/k₃)))-Ap.arg))))
end Clock.TeX
