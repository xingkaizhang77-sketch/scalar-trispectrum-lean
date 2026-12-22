#!/usr/bin/env python3
"""Run after building the modules under Lean/. Use the same lean and LEAN_PATH."""
from pathlib import Path
import re
import subprocess

home = Path(__file__).resolve().parent
src = home / "Lean"
head = """import MWZ.OrdersComplete
import MWZ.CommonBCExtra
import MWZ.CommonVariants
import MWZ.CommonRayVariants
open Complex Filter Set Clock Clock.Bulk Clock.Bulk.SK Clock.Paper
open MWZ MWZ.Window MWZ.Spectrum MWZ.Orders
open scoped Topology
noncomputable section
set_option maxHeartbeats 150000
"""
names = [
    "Orders.completeMain", "Orders.complete", "Orders.main", "Orders.verify",
    "Orders.A.all", "Orders.Reference.moved", "Orders.Reference.all",
    "Orders.Windowed.all_B", "Orders.Windowed.all_C", "Orders.Outermost.complete",
    "Orders.B.complete", "Orders.C.complete", "Orders.line", "Orders.inner",
    "Orders.Slit.split_lower", "Orders.CPair.hard", "GeneralDiff.ordered",
    "CommonBC.extraAdmits", "CommonBC.extraGap", "CommonBC.extraInside", "CommonBC.extraBound",
    "CommonBC.vanishE", "CommonBC.vanishU", "CommonBC.vanishG",
    "CommonRay.rayE", "CommonRay.rayU", "CommonRay.rayG"
]
# Each row is the exact same proof under a correct target and a mutation.
# The negative pass must fail on the associated example line, at elaboration.
tests = [
    ("01 late first", "(F : Orders.Field) (z : ℂ) (h : Orders.Proven F z)",
      "Three pos0 atBot future (fun e T b => F e (T,b)) z", "h.lateFirst", "atBot future", "future atBot"),
    ("02 early first", "(F : Orders.Field) (z : ℂ) (h : Orders.Proven F z)",
      "Three pos0 future atBot (fun e b T => F e (T,b)) z", "h.pastFirst", "(T,b)", "(b,T)"),
    ("03 switch before late", "(F : Orders.Field) (z : ℂ) (h : Orders.Proven F z)",
      "Three future pos0 atBot (fun b e T => F e (T,b)) z", "h.switchBeforeLate", "future pos0", "pos0 future"),
    ("04 linked path", "(F : Orders.Field) (z : ℂ) (h : Orders.Proven F z)",
      "Twice pos0 pos0 (fun e r => F e (Orders.diagonal r)) z", "h.linked", "Orders.diagonal r", "(-r,-r)"),
    ("inner endpoint", "(F : Box) (z : ℂ) (h : Orders.Ends F z)",
      "Tendsto (fun r => F (diagonal r)) pos0 (𝓝 z)", "h.path", "(𝓝 z)", "(𝓝 (-z))"),
    ("single mean", "(F : Cutoffs → ℂ) (e r : ℝ)",
      "mean F e (diagonal r) = observation F e r", "mean_eq F e r", "observation F e r", "observation F r e"),
    ("two means", "(F : Shared.Matrix) (e r : ℝ)",
      "averageBoth F e (diagonal r) = Shared.simultaneous F e r", "diagonal_both F e r", "simultaneous F e r", "simultaneous F e (2*r)"),
    ("central difference", "(p : Window.Model) (K : Mom) (s : ℝ) (t : Orders.A.Inspection p K s)",
      "Orders.Proven (GeneralDiff.difference p K s) (GeneralDiff.value p K s)", "t.diff", "value p K s", "value p K (2*s)"),
    ("central waveform", "(p : Window.Model) (K : Mom) (s : ℝ) (t : Orders.A.Inspection p K s)",
      "Orders.Proven (Orders.A.fromTree p K s) (General.read p K s)", "t.tree", "General.read p K s", "-General.read p K s"),
    ("ordered term", "(p : Window.Model) (K : Mom) (n : ℕ) (q : ℝ) (t : Reference.Inspection p K n q)",
      "Orders.Proven (Orders.Sector.reference p K n) (Central.tailValue p K n)", "t.ordered", "tailValue p K n", "tailValue p K (n+1)"),
    ("finite window B", "(D : Central.Data) (p : Window.Model) (K : Mom) (e r : ℝ)",
      "Windowed.fullB D p K e (diagonal r) = Selection.kernels p p.BG K D.x D.y D.z D.r e r", "Windowed.sync_B D p K e r", "D.x D.y", "D.y D.x"),
    ("finite window C", "(D : Central.Data) (p : Window.Model) (s e r : ℝ)",
      "Windowed.fullC .total D p s e (diagonal r) = AppendixC.kernels .total p.α p.Λ p.c p.l p.m D.k D.k s e r",
      "Windowed.sync_C .total D p s e r", "kernels .total", "kernels .b"),
    ("Appendix B", "(D : Central.Data) (p : Window.Model) (g : Action.Grad) (u : Wave) (t : Orders.Complete D p g u) (K : Mom) (k : Central.route D K)",
      "Orders.Four (Windowed.fullB D p K) (Central.EqB D p)", "t.appendixB K k", "Central.EqB D p", "-(Central.EqB D p : ℂ)"),
    ("Appendix C", "(D : Central.Data) (p : Window.Model) (g : Action.Grad) (u : Wave) (t : Orders.Complete D p g u) (s : ℝ) (h : 0<s)",
      "Orders.Four (Windowed.fullC .total D p s) (Central.EqC D p s)", "t.appendixC s h", "EqC D p s", "EqC D p (s/2)")
]

assumptions = ("(p : Window.Model) (g : Action.Grad) (pot f u : Wave) (P : Bool → Wave) "
    "(h : EOM p g pot f u) (hp : External.Physical p P) (ha : p.α≠0) (q : ℝ) (hq : 0<q) (a : Bool) ")
geometry = assumptions + ("(R : ℝ) (i j s : ℝ → Vec) (c : ExchangeSqueezed.Moving R i j s) "
    "(hi : 0<mag (i q)) (hj : 0<mag (j q))")
legs = assumptions + "(K : Mom) (l : BDOrderBC.OpenLegs K q)"
tests.extend([
    ("finite E", legs,
      "CommonTransport.Vanish (fun e b x => ExchangeSurface.wickE p (f 0) K a q e x - CommonBC.commonE p K a q e b x)",
      "CommonBC.vanishE h hp ha l hq a", " - CommonBC", " + CommonBC"),
    ("finite U", geometry,
      "CommonTransport.Vanish (fun e b x => ExchangeSqueezed.surfaceU p (f 0) i j s a q e x - CommonBC.commonU p i j s a q e b x)",
      "CommonBC.vanishU h hp ha c hq hi hj a", "commonU p i j", "commonU p j i"),
    ("gradient pair", geometry,
      "CommonTransport.Vanish (fun e b x => ExchangeGradient.original p (f 0) i j s a q e x - CommonBC.commonG p i j s a q e b x)",
      "CommonBC.vanishG h hp ha c hq hi hj a", " q e b x", " q e x b"),
    ("E ray", legs, "CommonRay.Has a (CommonBC.commonE p K a q)",
      "CommonRay.rayE h hp ha l hq a", "Has a", "Has (!a)"),
    ("U ray", geometry, "CommonRay.Has a (CommonBC.commonU p i j s a q)",
      "CommonRay.rayU h hp ha c hq hi hj a", " s a q", " s (!a) q"),
    ("gradient ray", geometry, "CommonRay.Has a (CommonBC.commonG p i j s a q)",
      "CommonRay.rayG h hp ha c hq hi hj a", "commonG", "commonU"),
])

def make(negative):
    body = head
    by_line = {}
    for label, assumptions, target, proof, old, new in tests:
        if target.count(old) != 1:
            raise RuntimeError(label)
        if negative:
            target = target.replace(old, new)
        by_line[body.count("\n") + 1] = label
        body += f"example {assumptions} : {target} := by with_reducible exact {proof}\n"
    if not negative:
        body += "".join("#print axioms MWZ." + n + "\n" for n in names)
    return body, by_line

def run(negative):
    body, rows = make(negative)
    result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], cwd=src, text=True,
                            input=body, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = result.stdout
    if not negative:
        if result.returncode:
            raise RuntimeError(out)
        expected = {"propext", "Classical.choice", "Quot.sound"}
        for n in names:
            pattern = re.escape("'MWZ."+n+"' depends on axioms:") + r"\s*\[([^\]]*)\]"
            match = re.search(pattern,out)
            if not match or not set(re.split(r",\s*", match[1].strip())) <= expected:
                raise RuntimeError(f"Unexpected axiom report {n}\n{out}")
        print(out,end="")
        print(f"{len(names)} axiom reports checked, {len(tests)} positive controls passed.")
    else:
        errors = re.findall(r"^.*?:(\d+):\d+: error(?:\([^)]+\))?: (.*)$", out, re.MULTILINE)
        if (result.returncode != 1 or len(errors) != len(rows)
                or {int(i) for i,_ in errors} != set(rows)
                or not all("type mismatch" in v.lower() for _,v in errors)):
            raise RuntimeError("Unverified rejection(s)\n" + out)
        for line, reason in errors:
            print(f"REJECTED  {rows[int(line)]}  ({reason.rstrip(':')})")
        print(f"{len(rows)} targeted mutations rejected.")

if __name__ == "__main__":
    print(subprocess.check_output(["lean","--version"], cwd=src, text=True).strip())
    run(False)
    run(True)
