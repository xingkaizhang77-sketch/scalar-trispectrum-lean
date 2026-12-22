"""Re-elaborate mutated modules from stdin, leaving all originals untouched."""
from concurrent.futures import ThreadPoolExecutor
import pathlib, re, subprocess, os
changes = [
 [
  "Rate",
  "pt a (Real.log (-T)) θ",
  "pt a (Real.log (-T)) (-θ)",
  "reverse branch angle inside the incoming estimate"
 ],
 [
  "Calc",
  "prim (U θ T) (start a θ T)",
  "prim (U θ T) (start a θ (2*T))",
  "unpair the incoming lower bound and moving amplitude"
 ],
 [
  "Ordered",
  "(fun d => drive p K q o b d θ T) θ T b z",
  "(fun d => drive p K q o b d θ (2*T)) θ T b z",
  "shift deepest charged cutoff independently in graph c"
 ],
 [
  "Ordered",
  "line p (mag (K 1)) true d b θ T z",
  "line p (mag (K 1)) false d b θ T z",
  "reverse the innermost conjugation"
 ],
 [
  "Ordered",
  "θ T b z) (center p q a b θ T z)",
  "θ T b z) (center p q a b θ (2*T) z)",
  "move only the external soft mixing cutoff"
 ],
 [
  "Same",
  "(U w.2 θ w.1) θ w.1 w.2",
  "(U w.2 θ w.1) θ (2*w.1) w.2",
  "move the outer integration cutoff only"
 ],
 [
  "Kernels",
  "drawn false (simple p v L false) θ w +",
  "drawn false (simple p v L false) θ w -",
  "reverse common late subtraction"
 ],
 [
  "Kernels",
  "center p (mag (s q)) a b θ T z",
  "center p (mag (s q)) a b (-θ) T z",
  "reverse soft angle only in the squeezed derivative kernel"
 ],
 [
  "BC",
  "θ w + row p K q (some false) θ w",
  "θ w - row p K q (some false) θ w",
  "reverse second graph c link"
 ],
 [
  "BC",
  "θ w + neutral p Z u r t q θ w",
  "θ w - neutral p Z u r t q θ w",
  "reverse one graph e cycle"
 ],
 [
  "BC",
  "drawn true (graphU p j i s true q) θ w",
  "drawn true (graphU p i j s true q) θ w",
  "discard the hard-leg interchange in squeezed"
 ],
 [
  "Curve",
  "leaf_eq hw ht θ p hq false",
  "leaf_eq hw ht θ p hq true",
  "use reflected branch in the finite charged integral"
 ],
 [
  "Angle",
  "(BDOrderBC.sloped w θ) := by",
  "(BDOrderBC.sloped w (2*θ)) := by",
  "use the wrong opening angle at finite T"
 ],
 [
  "Anchor",
  "LogPlane.channel (sloped (clip w T) θ)",
  "LogPlane.channel (sloped (clip w T) (2*θ))",
  "change the finite collapsed channel slope"
 ],
 [
  "Anchor",
  "p K θ s w.1 - exactReference",
  "p K θ s w.1 + exactReference",
  "add the collapsed reference instead of subtracting"
 ],
 [
  "A",
  "exactRays p K s θ w + restored",
  "exactRays p K s θ w - restored",
  "reverse collapsed hard-arm restoration"
 ],
 [
  "A",
  "line p (mag j) q a b θ T z",
  "line p (mag j) q a b θ (2*T) z",
  "move the past endpoint of the collapsed mixed arm"
 ],
 [
  "Main",
  "limUnder atBot fun T => X θ (T,b)",
  "limUnder atTop fun T => X θ (T,b)",
  "send the signed past endpoint to the future"
 ],
 [
  "Bridge",
  "signalB D p (frame X s) q - q^(3/2:ℝ)",
  "signalB D p (frame X s) q + q^(3/2:ℝ)",
  "reverse the finite signal sign in B"
 ],
 [
  "Bridge",
  "signalC p i j s q - ↑(q^(3/2:ℝ))",
  "signalC p i j s q + ↑(q^(3/2:ℝ))",
  "reverse the finite signal sign in C"
 ]
]
def test(job):
    name, old, new, label = job
    module = pathlib.Path(__file__).resolve().parent / "MWZ" / ("SyncedPast"+name+".lean")
    source = module.read_text()
    if source.count(old) != 1:
        raise RuntimeError("Wrong mutation count: " + label)
    proc = subprocess.run(["lean","--stdin"], input=source.replace(old,new),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
    report = proc.stdout
    if proc.returncode != 1 or not re.search(r"error: (unsolved goals|.*proved that the proposition|.*mismatch|.*failed|.*invalid|.*assumption|.*simp)",report,re.I) or re.search(
        r"PANIC|unknown module|unknown identifier|unexpected token|not found on disk|unknown constant|timed out|timeout at|deep recursion",report,re.I):
        return "REVIEW "+label+"\n"+report[:650]
    return "REJECTED "+label+" - "+next(line for line in report.splitlines() if "error:" in line)

with ThreadPoolExecutor(max_workers=int(os.environ.get("SCP_MUTATION_JOBS","2"))) as pool:
    reports=[]
    for x in pool.map(test,changes):
        reports.append(x)
        print(x, flush=True)
if not all(x.startswith("REJECTED") for x in reports):
    raise SystemExit("Unverified rejection.")
print(f"Rejected all {len(changes)} common-cutoff mutations.")
