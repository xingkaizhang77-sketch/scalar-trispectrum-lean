module
public import Clock.Leading
/-! Generated from main.tex by Lean/sync.py. Do not edit by hand.
K = k₁₂, L = k₃₄, prodK = k₁ k₂ k₃ k₄. The other channels use
the magnitudes directly. The three ratios are expanded in place. -/
@[expose] public noncomputable section
namespace Clock.TeX

def phaseShift (l m : ℝ) : ℝ :=
  ((l*(Real.log ((2*l)/(l+m))))+(m*(Real.log ((2*m)/(l+m)))))

def collapsedWave (α Λ c l m K L prodK : ℝ) : ℝ :=
  (((Real.pi*(c^2)*(α^2))/(128*m*(Λ^4)))*(((K*L)^(3/2:ℝ))/(prodK^3))*((1-((2*(1-c)*(l^2))/(m*(l+m))))^2)*(Real.cos ((l-m)*(Real.log (L/K)))))

def singleWave (α Λ c l m k₁ k₂ k₃ k₄ r t u : ℝ) : ℝ :=
  (((Real.pi*(c^2)*(α^2))/(4*(Λ^4)*(k₁^2)*(k₂^2)*(k₃^2)*(k₄^3)))*(Real.sqrt (l/m))*((((k₁+k₂+k₃)/k₄)^(-(3/2:ℝ)))/(l+m))*((((2*(1-c)*l*(l-m))/(l+m))*(1-(((1-c)*(l^2))/(m^2)))*(tri (fun x => ((x*(1-(2*x)))/((l+m)-(2*l*x)))) r t u))+((1-(((1-c)*l)/m))*(1-((2*(1-c)*(l^2))/(m*(l+m))))))*(Real.cos (((l-m)*(Real.log ((k₁+k₂+k₃)/k₄)))-(phaseShift l m))))

def squeezedWave (α Λ c l m k₁ k₂ k₃ : ℝ) : ℝ :=
  (((Real.pi*(c^2)*(α^2)*((k₁+k₂)^3))/(8*(Λ^3)*((k₁*k₂*k₃)^3)))*(Real.sqrt (l/m))*((((k₁+k₂)/k₃)^(-(3/2:ℝ)))/((l^2)-(m^2)))*(1-((2*(1-c)*(l^2))/(m*(l+m))))*(Real.cos (((l-m)*(Real.log ((k₁+k₂)/k₃)))-(phaseShift l m))))
end Clock.TeX
