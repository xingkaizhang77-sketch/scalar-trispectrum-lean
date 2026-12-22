"""Read selected scalar expressions from main.tex. Run before lake build.
Only a small, explicit grammar is accepted. No text is evaluated as code.
"""
import argparse
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
source = (root.parent / "main.tex").read_text()
target = root / "Clock" / "Manuscript.lean"


def eq(label):
    marker = r"\label{eq:" + label + "}"
    if source.count(marker) != 1:
        raise ValueError(label)
    prefix = source.split(marker)[0]
    start = list(re.finditer(r"\\begin\{(?:equation|align)\}", prefix))[-1]
    return re.sub(r"\s+", "", prefix[start.end():])


def split1(s, delim):
    if s.count(delim) != 1:
        raise ValueError(f"Expected one {delim!r} in {s!r}")
    return s.split(delim)


def strip(s, left, right):
    if not (s.startswith(left) and s.endswith(right)):
        raise ValueError(f"Unsupported equation layout {s!r}")
    return s[len(left):len(s)-len(right)]


# Each token translates to a Lean identifier. The types are fixed below.
symbols = {
    r"\lambda": "l", r"\mu": "m", "c": "c", "i": "I",
    r"\alpha": "α", r"\chi_0^*": "χbar", r"\Delta_\pm": "z", r"w_\pm": "w",
    r"\widehat{\mathcalC}_{\xi^2}(w_\pm)": "C0",
    r"\widehat{\mathcalC}_{(\partial\xi)^2}(w_\pm)": "C2",
    r"\widehat{\mathcalM}_{\xi}(w_\pm)": "M0",
    r"\widehat{\mathcalM}_\xi(w_\pm)": "M0",
    r"\widehat{\mathcalM}_{\dot\xi}(w_\pm)": "M1",
    r"\mathcalA_\pm^{(d)}": "Ad", r"\mathcalI_\pm": "H",
    r"g_\pm^{\xi\widetilde\sigma^\dagger}": "g",
    r"\mathcalQ_\pm^{\xi^3\widetilde\sigma}": "q",
    r"\sum_{j=1}^{3}": "sum3", "r_j": "x",
    r"M_{\mathrm{eff}}": "mass"
}


class Parser:
    def __init__(self, s):
        self.s = s.replace(r"\left", "").replace(r"\right", "").replace(r"\,", "").replace("3/2", r"\frac{3}{2}")
        self.i = 0

    def take(self, text):
        if self.s.startswith(text, self.i):
            self.i += len(text)
            return True
        return False

    def atom(self):
        if self.take(r"\frac"):
            return f"({self.atom()}/{self.atom()})"
        for a, b in [("{", "}"), ("(", ")"), ("[", "]")]:
            if self.take(a):
                v = self.add()
                if not self.take(b):
                    raise ValueError("Unclosed group in " + self.s)
                return v
        for k, v in symbols.items():
            if self.take(k):
                if v == "sum3":
                    return "(tri (fun x => " + self.atom() + ") r t u)"
                return v
        # TeX gives one digit to an unbraced argument, as in \frac94.
        if self.i < len(self.s) and self.s[self.i] in "0123456789":
            self.i += 1
            return self.s[self.i-1]
        raise ValueError("Unsupported token at " + self.s[self.i:])

    def product(self):
        parts = []
        while self.i < len(self.s) and self.s[self.i] not in "+-)]}":
            v = self.atom()
            if self.take("^"):
                if not self.take("2"):
                    raise ValueError("Only squares are supported")
                v = f"({v}^2)"
            parts.append(v)
        if not parts:
            raise ValueError("Missing operand in " + self.s)
        return "(" + "*".join(parts) + ")" if len(parts) > 1 else parts[0]

    def add(self):
        sign = "-" if self.take("-") else ""
        v = sign + self.product()
        while self.i < len(self.s) and self.s[self.i] in "+-":
            op = self.s[self.i]
            self.i += 1
            v = f"({v}{op}{self.product()})"
        return v

    def parse(self):
        if re.search("[0-9]{2}", self.s.replace(r"\frac94", "")):
            raise ValueError("Multi-digit constant needs explicit parsing")
        v = self.add()
        if self.i != len(self.s):
            raise ValueError("Trailing tokens in " + self.s)
        return v


def wave_rows():
    """Read the last equality in (3.32) and the full RHSs of (3.46), (C.8)."""
    coll = split1(eq("collapsed-total-clock"), r"\\&\simeq")[1]
    single = eq("single-soft-total")
    squeezed = eq("app-bispectrum-large-parameter-signal")
    return [
        ("collapsed", "K L prodK", strip(coll, "", r".\end{aligned}")),
        ("single", "k₁ k₂ k₃ k₄ r t u", strip(single, r"T_\xi^{123|4}\simeq{}&", ".")),
        ("squeezed", "k₁ k₂ k₃", strip(squeezed,
            r"\begin{aligned}B_\xi^{12|3}\simeq{}&", r".\end{aligned}")),
    ]


class WaveParser(Parser):
    """Real expressions, including elementary functions and rational powers.

    K,L are k12,k34 and prodK is the product of the four magnitudes. The
    other channels take the magnitudes separately. R,P,p follow the definitions
    in sections 3 and C. TeX's unbraced powers consume just one digit.
    """

    def __init__(self, tex, channel):
        for token in (r"\left", r"\right", r"\,", r"\!", r"\big", r"\notag\\&",
                      r"\\[-2pt]&\qquad{}\times"):
            tex = tex.replace(token, "")
        self.s = tex.replace(r"\Bigg\{", "(").replace(r"\Bigg\}", ")")
        # For multi-digit constants require grouped fractions. In TeX,
        # ungrouped \frac12 would otherwise look like the integer 12.
        if re.search(r"\\frac(?!\{)", self.s):
            raise ValueError("Expected a grouped wave fraction")
        self.i = 0
        self.extra = {
            r"\pi": "Real.pi", r"\Lambda": "Λ", r"\delta_0": "(phaseShift l m)",
            r"\prod_{i=1}^4k_i": "prodK",
            "k_{12}": "K" if channel == "collapsed" else "(k₁+k₂)",
            "k_{34}": "L", "k_1": "k₁", "k_2": "k₂", "k_3": "k₃", "k_4": "k₄",
            "R": "(L/K)", "P": "((k₁+k₂+k₃)/k₄)", "p": "((k₁+k₂)/k₃)",
        }

    def atom(self):
        for token, fn in [(r"\cos", "Real.cos"), (r"\ln", "Real.log"), (r"\sqrt", "Real.sqrt")]:
            if self.take(token):
                return f"({fn} {self.atom()})"
        for token, name in self.extra.items():
            if self.take(token):
                return name
        number = re.match("[0-9]+", self.s[self.i:])
        if number:
            self.i += len(number[0])
            return number[0]
        return super().atom()

    def product(self):
        parts = []
        while self.i < len(self.s) and self.s[self.i] not in "+-)]}":
            v = self.atom()
            if self.take("^"):
                power = re.match(r"\{(-?)([0-9]+)(?:/([1-9][0-9]*))?\}|([0-9])", self.s[self.i:])
                if not power:
                    raise ValueError("Unexpected exponent in " + self.s)
                self.i += len(power[0])
                sign, num, den, digit = power.groups()
                exponent = digit or num
                if den or sign:
                    q = f"({num}/{den}:ℝ)" if den else f"({num}:ℝ)"
                    exponent = f"(-{q})" if sign else q
                v = f"({v}^{exponent})"
            parts.append(v)
        if not parts:
            raise ValueError("Missing operand in " + self.s)
        return "(" + "*".join(parts) + ")" if len(parts) > 1 else parts[0]

    def parse(self):
        v = self.add()
        if self.i != len(self.s):
            raise ValueError("Trailing tokens in " + self.s)
        return v


def check_momentum_symbols():
    """Check the manuscript shorthand used in the WaveParser symbol map."""
    text = re.sub(r"\s+", "", source)
    for key, value in [("k_{12}", "k_1+k_2"), ("k_{34}", "k_3+k_4"),
                       ("k_{123}", "k_1+k_2+k_3"), ("R", "k_{34}/k_{12}"),
                       ("p", "k_{12}/k_3")]:
        lhs = key + r"\equiv"
        rhs = re.escape(value) + r"(?=\$|\\\)|\\gg)"
        if lhs not in text or any(not re.match(rhs, rest) for rest in text.split(lhs)[1:]):
            raise ValueError(f"Check the momentum convention for {key}")
    if eq("single-soft-momenta") != (
            r"P\equiv\frac{k_{123}}{k_4},\qquadr_j\equiv\frac{k_j}{k_{123}}\quad(j=1,2,3),"):
        raise ValueError("Check the single-soft momentum convention")


def generate_waves():
    check_momentum_symbols()
    out = ['''module
public import Clock.Leading
/-! Generated from main.tex by Lean/sync.py. Do not edit by hand.
K = k₁₂, L = k₃₄, prodK = k₁ k₂ k₃ k₄. The other channels use
the magnitudes directly. The three ratios are expanded in place. -/
@[expose] public noncomputable section
namespace Clock.TeX
''']
    delta = strip(eq("single-soft-phase"), r"\delta_0\equiv", ".")
    out.append("def phaseShift (l m : ℝ) : ℝ :=\n  " + WaveParser(delta, "delta").parse())
    for channel, momenta, tex in wave_rows():
        out.append(f"\ndef {channel}Wave (α Λ c l m {momenta} : ℝ) : ℝ :=\n  "
                   + WaveParser(tex, channel).parse())
    return "\n".join(out) + "\nend Clock.TeX\n"


def generate():
    out = ['''module
public import Clock.Leading
/-! Generated from main.tex by Lean/sync.py. Do not edit by hand.
Notation is specified by the symbol map in that script. -/
open Complex
@[expose] public noncomputable section
namespace Clock.TeX
''']
    bg = split1(eq("background-solution"), r"\chi_0=")[1].removesuffix(".")
    out.append("def background (α mass l : ℂ) := " + Parser(bg).parse())
    rules = strip(eq("b-vertex-coefficients"), r"\begin{aligned}", r".\end{aligned}")
    rules = rules.replace(r"\\", "").replace(r"\qquad", "").replace("&", "")
    keys = ["C0", "C2", "M0", "M1"]
    defs = {}
    for row in rules.split(","):
        lhs, rhs = split1(row, "=")
        defs[symbols[lhs]] = Parser(rhs).parse()
    if list(defs) != keys:
        raise ValueError("Unexpected hard vertices")
    out.append("\n-- A.21. w = λ ± μ, z = Δ±.\ndef vertices (c l w z α χbar : ℂ) : ℂ × ℂ × ℂ × ℂ :=\n  ⟨" +
               ",\n   ".join(defs[k] for k in keys) + "⟩")
    out.append("\n-- B.7, B.11, B.13, B.16. Independent targets in the order (d,b,e,c).\n"
               "def diagrams (c l z g q H : ℂ) (v : ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=\n"
               "  let (C0,C2,M0,M1) := v")
    for k in "dbec":
        tex = eq(f"app-{k}-frequency-coefficient")
        rhs = strip(tex, r"\mathcalA_\pm^{(" + k + ")}=", ".")
        out.append(f"  let A{k} := " + Parser(rhs).parse())
    out.append("  (Ad,Ab,Ae,Ac)")
    # Keep the original coefficient comparisons for callers of Manuscript.
    # The independent, full expressions are parsed by generate_waves above.
    out.append("\n-- (3.32), (3.46), (C.8) after stripping the common kinematic factors.")
    for channel, _, tex in wave_rows():
        name = "singleSoft" if channel == "single" else channel
        factor = split1(split1(tex, r"\pi")[1], r"\alpha")[0]
        prefix = split1(tex, r"\cos")[0].removesuffix(r"\\[-2pt]&\qquad{}\times")
        if channel == "single":
            bracket = strip(split1(prefix, r"\Bigg\{")[1], "", r"\Bigg\}")
        else:
            bracket = r"\left[" + split1(prefix, r"\left[")[1]
        bracket = bracket.replace(r"\notag\\&", "")
        args = "c l m r t u" if name == "singleSoft" else "c l m"
        out.append(f"def {name} ({args} : ℝ) :=\n  " + Parser(factor + "(" + bracket + ")").parse())
    # The three leading hard-vertex factors in the main text.
    for key, label, lhs, end in [
        ("C", "direct-vertex-coefficients", r"\mathcalC_{(\partial\xi)^2}", "."),
        ("M", "single-mixing-nonderivative-clock-result", r"\mathcalM_\xi", ","),
        ("N", "mixed-derivative-ratio", r"\mathcalM_{\dot\xi}", "."),
    ]:
        rhs = strip(split1(eq(label), r"\qquad")[1], lhs + r"\simeq", end)
        out.append(f"def hard_{key} (c l m : ℝ) := " + Parser(rhs).parse())
    out.append("\n-- Three individual large-parameter coefficients relative to (d).")
    for k in "bec":
        rhs = strip(eq("single-soft-" + k), r"T_{(" + k + r")}^{123|4}\simeq",
                    r"T_{(d)}^{123|4}" + ("." if k == "c" else ","))
        args = "c l m" if k == "b" else "c l m r t u"
        out.append(f"def weight_{k} ({args} : ℝ) :=\n  " + Parser(rhs).parse())
    # The response is described in README.md. Only its triangle sum
    # is in the paper, as the last sum of the class-(c) expression (3.45).
    rhs = eq("single-soft-c")
    branch = split1(split1(rhs, r"+c\sum_{j=1}^{3}")[1], r"\right]")[0]
    out.append("\n-- (3.45). Comparison target for the triangle sum.\n"
               "def response (l m r t u : ℝ) :=\n  " +
               Parser(r"\sum_{j=1}^{3}" + branch).parse())
    return "\n".join(out) + "\nend Clock.TeX\n"


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="refresh Lean source after a manuscript change")
    args = cli.parse_args()
    for file, content in [(target, generate()), (target.with_name("ManuscriptWave.lean"), generate_waves())]:
        if args.write:
            if not file.exists() or file.read_text() != content:
                file.write_text(content)
        elif not file.exists() or file.read_text() != content:
            sys.exit(f"Stale {file.name}. Run python3 sync.py --write and lake build.")
    print("Matched 2.8, A.21, B.7, B.11, B.13, B.16 and the full leading expressions in 3.32, 3.46, C.8 including the phase shift. Matched individual factors in 3.17, 3.27, 3.28, 3.42, 3.44, 3.45.")
    import finite_tex
    finite_tex.check(args.write)
