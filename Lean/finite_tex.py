"""Translate Appendix A–C finite-parameter signals using the sync.py grammar."""
import re

from sync import Parser, WaveParser, check_momentum_symbols, eq as read_eq, root, source, split1, strip

target = root / "Clock" / "ManuscriptFinite.lean"


def eq(label):
    tex = read_eq(label)
    suffix = source.split(r"\label{eq:" + label + "}")[1]
    if not suffix.lstrip().startswith(r"\end{equation}"):
        raise ValueError(f"Unexpected material after the label of {label}")
    return tex


def exact(label, expected):
    if eq(label) != expected:
        raise ValueError(f"Check the definition of the symbol used in {label}")


def check_symbols():
    """Check the definitions represented by single Lean identifiers.

    The mixed time integral is interpreted by triangleQuadrature. Its
    equality to the regulated hard response is proved in HardQuadrature.
    """
    check_momentum_symbols()
    text = re.sub(r"\s+", "", source)
    for convention in [r"X\equivk_s^2/(k_{12}k_{34})\)", r"w_\pm\equiv\lambda\pm\mu\)",
                       r"\Delta_\pm\equiv3/2\pmi\mu$"]:
        if convention not in text:
            raise ValueError(f"Check the convention {convention}")
    exact("app-vertex-gamma",
          r"\mathcalJ(w)=-\frac14\frac{iw+5/2}{iw-3/2}\Gamma\!\left(\frac12+iw\right).")
    exact("app-nonlocal-coefficient",
          r"\mathcalJ_\times\equiv2^{-2i\mu}\frac{\Gamma(-i\mu)}{\Gamma(i\mu)}"
          r"\mathcalJ(w_+)\mathcalJ(w_-)^*.")
    exact("app-d-soft-mixing-coefficients",
          r"g_\pm^{\xi\widetilde\sigma^\dagger}=-\frac{i\,2^{iw_\mp}\Gamma(\mpi\mu)}"
          r"{\sqrt{2\pi}\,\Gamma(-i\lambda)}\cosh\!\left(\frac{\piw_\mp}{2}-\frac{i\pi}{4}\right)"
          r"\frac{\Gamma(\tfrac12-iw_+)\Gamma(\tfrac12-iw_-)}{(\tfrac32+iw_+)(\tfrac32+iw_-)},"
          r"\quadw_\pm=\lambda\pm\mu.")
    exact("app-d-hard-vertex-factor",
          r"\mathcalQ_\pm^{\xi^3\widetilde\sigma}=2\sinh\!\left(\frac{\piw_\pm}{2}-"
          r"\frac{i\pi}{4}\right)\Gamma\!\left(\tfrac12+iw_\pm\right)\left[\tfrac12+iw_\pm+"
          r"\sum_{j=1}^{3}\frac{1}{r_j}+\frac{1}{(iw_\pm-\tfrac32)r_1r_2r_3}\right].")
    exact("app-e-hard-mixed-integral",
          r"\begin{aligned}\mathcalI_\pm={}&16i(k_1k_2k_3)^2k_{123}^{3/2+iw_\pm}"
          r"\sum_{\mathsfa=\pm1}\mathsfa\sum_{j=1}^{3}\int_{-\infty}^{0}d\eta_1\,"
          r"a^4(\eta_1)(-\eta_1)^{\Delta_\pm}\\[-2pt]&\qquad\times\frac{d}{dt}\!"
          r"\left[K_{\mathsfa}(k_i;\eta_1)K_{\mathsfa}(k_\ell;\eta_1)\right]"
          r"\frac{\Lambda}{\alpha}\,\mathcalG_{\mathsfa}^{\xi\widetilde\sigma}(k_j;\eta_1),\end{aligned}")


class FiniteParser(WaveParser):
    """Add the complex real part, conjugated vertex and signed branches."""

    def __init__(self, tex, extra=None):
        for size in [r"\Bigl", r"\Bigr", r"\bigl", r"\bigr"]:
            tex = tex.replace(size, "")
        super().__init__(tex, "finite")
        self.extra = {**self.extra, **(extra or {})}

    def atom(self):
        for token, name in [(r"\sinh", "Complex.sinh"), (r"\sin", "Real.sin"),
                            (r"e^", "Real.exp"), (r"\operatorname{Re}", "Complex.re")]:
            if self.take(token):
                return f"({name} ({self.atom()}))"
        return super().atom()


def collapsed():
    v = strip(eq("b-vertex-multiplier"),
              r"\mathcalV_\pm\equiv\widehat{\mathcalC}_{\xi^2}(w_\pm)+"
              r"\widehat{\mathcalC}_{(\partial\xi)^2}(w_\pm)+\widehat{\mathcalM}_\xi(w_\pm)+"
              r"\widehat{\mathcalM}_{\dot\xi}(w_\pm)=", ",")
    n = strip(eq("app-common-prefactor"), r"\mathcalN\equiv", ".")
    f = strip(eq("b-collapsed-local"), r"\begin{aligned}T_\xi^{12|34,\mathrm{loc}}=",
              r",\end{aligned}")
    a, b = split1(f, r"\sum_{\pm}")
    left, right = split1(b, r"\\&\pm")
    left = left.replace(r"\Bigl[&", "[")
    g = strip(eq("b-collapsed-nonlocal"), r"T_\xi^{12|34,\mathrm{nonloc}}=", ".")
    common = {r"\mathcalN": "N", "w_-": "(l-m)", "w_+": "(l+m)"}
    terms = []
    for sign, y in [("-", "(-m)"), ("+", "m")]:
        names = {**common, r"|\mathcalV_\pm\mathcalJ(w_\pm)|^2":
                 f"(Complex.normSq (finiteVertex c l (Δ {y}) * J (l{sign}m)))",
                 r"w_\pm": f"(l{sign}m)", r"|\lnR|": "|Real.log (L/K)|"}
        terms.append(FiniteParser(left + sign + right, names).parse())
    names = {**common, r"\mathcalV_+": "(finiteVertex c l (Δ m))",
             r"\mathcalV_-^*": "(conj (finiteVertex c l (Δ (-m))))",
             r"\mathcalJ_\times": "(cross l m)", r"X^{i\mu}": "((X:ℂ)^ix m)"}
    return f"""
-- (A.22)–(A.24), including the common normalization from (A.7).
def finiteVertex (c l z : ℂ) : ℂ := {Parser(v).parse()}

def collapsedFinite (α Λ c l m k₁ k₂ k₃ k₄ ks : ℝ) : ℝ :=
  let K := k₁+k₂
  let L := k₃+k₄
  let prodK := k₁*k₂*k₃*k₄
  let X := ks^2/(K*L)
  let N := {FiniteParser(n).parse()}
  {FiniteParser(a, common).parse()} * (
    {terms[0]} +
    {terms[1]}) +
  {FiniteParser(g, names).parse()}
"""


def external(label, prefix, suffix, token):
    pref, wave = split1(strip(eq(label), prefix, suffix), r"\sum_{\pm}")
    terms = []
    for sign, name in [("-", "Am"), ("+", "Ap")]:
        names = {f"|{token}|": f"‖{name}‖", r"\arg" + token: f"{name}.arg",
                 r"w_\pm": f"(l{sign}m)"}
        terms.append(FiniteParser(wave, names).parse())
    return f"{FiniteParser(pref).parse()} * (\n    {terms[0]} +\n    {terms[1]})"


def single():
    b = strip(eq("app-external-soft-total-coefficient"),
              r"\begin{aligned}\mathcalA_\pm=", r".\end{aligned}")
    b = b.replace(r"\Bigg\{&", "(").replace(r"\\&", "").replace(r"\Bigg\}", ")")
    sig = external("app-external-soft-total-signal", r"T_\xi^{123|4}\simeq", ",", r"\mathcalA_\pm")
    return f"""
-- (B.18)–(B.19). j=m is the minus branch and j=−m the plus branch.
def singleCoefficient (c l z g q H : ℂ) : ℂ :=
  {Parser(b).parse()}

def singleFinite (α Λ c l m k₁ k₂ k₃ k₄ : ℝ) : ℝ :=
  let K := k₁+k₂+k₃
  let r := k₁/K
  let t := k₂/K
  let u := k₃/K
  let A := fun j => singleCoefficient c l (Δ (-j)) (BD.g l m (-j))
    (Q (l-j) r t u) (Bulk.SK.triangleQuadrature l j r t u)
  let Am := A m
  let Ap := A (-m)
  {sig}
"""


def squeezed():
    c = strip(eq("app-bispectrum-total-coefficient"),
              r"\mathcalA_{3,\pm}=\mathcalA_{3,\pm}^{(a)}+\mathcalA_{3,\pm}^{(b)}=", ",")
    names = {r"\mathcalV_\pm": "V", r"\mathcalJ(w_\pm)": "j", r"\pi": "(Real.pi:ℂ)"}
    sig = external("app-bispectrum-total-signal", r"B_\xi^{12|3}\simeq", ".", r"\mathcalA_{3,\pm}")
    return f"""
-- (C.6)–(C.7).
def squeezedCoefficient (c g V w j : ℂ) : ℂ :=
  {FiniteParser(c, names).parse()}

def squeezedFinite (α Λ c l m k₁ k₂ k₃ : ℝ) : ℝ :=
  let A := fun y => squeezedCoefficient c (BD.g l m y) (finiteVertex c l (Δ y)) (↑(l+y:ℝ)) (J (l+y))
  let Am := A (-m)
  let Ap := A m
  {sig}
"""


def generate():
    check_symbols()
    return """module
public import Clock.HardQuadrature
/-! Generated from main.tex by finite_tex.py. The symbol dictionary for
J, cross, g, Q and the hard mixed integral is checked there. -/
open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Clock.TeX
""" + collapsed() + single() + squeezed() + "end Clock.TeX\n"


def check(write=False):
    tex = generate()
    if not target.exists() or target.read_text() != tex:
        if not write:
            raise SystemExit("Stale ManuscriptFinite.lean. Run python3 sync.py --write and lake build.")
        target.write_text(tex)
    print("Matched the finite-parameter signals in A.23–24, B.18–19 and C.6–7.")
