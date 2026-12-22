"""Negative checks for the common-endpoint, order and contour results. Run inside lake env."""
from concurrent.futures import ThreadPoolExecutor
import os
import pathlib
import re
import subprocess
import tempfile

changes = [
    ('OrdersCore', '(-(r⁻¹),-r)', '(-r,-r)', 'move past endpoint to zero in the linked path'),
    ('OrdersAverage', 'damping e (-w.1) * g (-w.1) +', 'damping e (-w.1) * g (-w.1) -', 'subtract the Abel density integral'),
    ('BoundaryFlatGreen', '(surface g p j q y a v (g.z a w.b)-surface', '(surface g p j q y a v (g.z a w.b)+surface', 'reverse the past boundary sign in contour IBP'),
    ('CommonABDFinal', 'rays p K s θ w + raysPair', 'rays p K s θ w - raysPair', 'subtract the restored collapsed contour pair'),
    ('CommonBCExact', 'Triad.centered p a x (mag i) - correction', 'Triad.centered p a x (mag i) + correction', 'reverse the finite-surface tail'),
    ('CommonSourceProduct', '(1/(z p true)^2 - 1/(z p false)^2)', '(1/(z p true)^2 + 1/(z p false)^2)', 'discard the antisymmetric pairing of the two exponents'),
    ('CommonOuterLimit', 'N * residueOuter p / softScale p k', 'N * residueOuter p * softScale p k', 'wrong normalization of the common late residue'),
    ('CommonTransportAll', 'Proven J (d-c)', 'Proven J (d+c)', 'reverse the transport of the finite remainder'),
    ('CommonTransportSum', 'Loss (Orders.C.totalAt p (f 0) i j s q) (atC p i j s q) (offsetC p i j q)', 'Loss (Orders.C.totalAt p (f 0) i j s q) (atC p i j s q) 0', 'drop the squeezed endpoint contribution at fixed momentum'),
    ('CommonRayRead', 'contour a (extension a U w.2)', 'contour (!a) (extension a U w.2)', 'interchange the two BD tilt signs'),
    ('CommonRayTotal', 'rayPair p Y q e w + rayPair p Z q e w', 'rayPair p Y q e w - rayPair p Z q e w', 'reverse a charged placement on the tilted contour'),
    ('CommonRayTotal', 'bend true (commonU p j i s true q)', 'bend true (commonU p i j s true q)', 'omit one hard assignment in a reversed mixed term'),
    ('CommonEnd', 'ExchangeGradient.amplitude p * observe', '-ExchangeGradient.amplitude p * observe', 'reverse the extracted squeezed amplitude on the contour'),
    ('CommonEnd', 'valB D p Z q - offsetB D p Z q)\n  target', 'valB D p Z q + offsetB D p Z q)\n  target', 'wrong common-time correction in all fixed B readouts'),
    ('CommonReadouts', 'Margin F G v := by\n  obtain', 'Margin F G (-v) := by\n  obtain', 'flip the fixed-endpoint contour result'),
    ('CommonReadouts', 'CommonA.value p (X q) q -\n      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m D.k D.k D.t D.t q : ℂ)) pos0 (𝓝 0) := by', 'CommonA.value p (X q) q +\n      (TeX.collapsedFinite p.α p.Λ p.c p.l p.m D.k D.k D.t D.t q : ℂ)) pos0 (𝓝 0) := by', 'reverse the appendix A comparison'),
    ('CommonReadouts', 'D.x D.y D.z (total D*q)) pos0 (𝓝 0) := by', 'D.x D.y D.z (2*total D*q)) pos0 (𝓝 0) := by', 'double the physical soft momentum in appendix B'),
    ('CommonReadouts', '(mag (i q)) (mag (j q)) q))\n    pos0 (𝓝 0) :=', '(mag (i q)) (mag (i q)) q))\n    pos0 (𝓝 0) :=', 'silently equate the two hard moduli in appendix C'),
    ('CommonOrderReadings', 'limUnder future fun b => F e (T,b)', 'limUnder future fun b => F e (b,T)', 'transpose the real endpoints in route 01'),
    ('CommonOrderReadings', 'limUnder pos0 fun e => limUnder future fun b =>', 'limUnder pos0 fun e => limUnder pos0 fun b =>', 'approach the late endpoint from the wrong side in route 02'),
    ('CommonOrderReadings', 'limUnder future fun b => limUnder pos0 fun e =>', 'limUnder future fun b => limUnder future fun e =>', 'remove damping from the wrong side in route 03'),
    ('CommonOrderReadings', 'F e (Orders.diagonal t)', 'F e (-t,-t)', 'collapse both endpoints to the late surface in route 04'),
    ('CommonOrderReadings', 'limUnder atBot fun T => G θ (T,b)', 'limUnder atBot fun T => F θ (T,b)', 'substitute the real family for the BD contour'),
    ('CommonOrderReadings', 'rawB r D p Z q = valB D p Z q - offsetB', 'rawB r D p Z q = valB D p Z q + offsetB', 'reverse the fixed single-soft surface offset across all routes'),
    ('CommonOrderReadings', 'rawC r p i j s q = valC p p.BG i j s q - offsetC p i j q', 'rawC r p i j s q = valC p p.BG i j s q', 'discard the squeezed surface offset before the soft limit'),
    ('CommonOrderReadings', 'Central.A (General.setS D q) p j', 'Central.A (General.setS D (2*q)) p j', 'change the collapsed momentum passed to the finite family'),
    ('CommonOrderReadings', 'Central.B (General.setR D (total D*q)) p K', 'Central.B (General.setR D q) p K', 'drop the hard energy scale from the finite single-soft family'),
    ('CommonOrderReadings', 'Central.C D p q) pos0 (𝓝 0) := by', 'Central.C D p (2*q)) pos0 (𝓝 0) := by', 'change the squeezed momentum in the bridge to the finite family'),
]
root = pathlib.Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix="boundary-tests-",dir=root) as d:
    def reject(job):
        index, (name, old, new, label) = job
        src = (root / "MWZ" / (name + ".lean")).read_text()
        if src.count(old) != 1:
            raise RuntimeError("Mutation site changed: " + label)
        test = pathlib.Path(d) / (f"Variant{index:02d}" + name + ".lean")
        test.write_text(src.replace(old, new))
        proc = subprocess.run(["lean", str(test.relative_to(root))], cwd=root,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        result = proc.stdout
        if proc.returncode != 1 or not re.search(r"error: (unsolved goals|.*proved that the proposition|.*[Mm]ismatch|.*failed|.*[Ff]ailed|.*invalid)",result) or re.search(
                r"PANIC|unknown module|unknown identifier|unexpected token|not found on disk|unknown constant|timed out|timeout at|deep recursion",result,re.I):
            raise RuntimeError(label + " not rejected as a proof failure\n" + result[:1200])
        error = next(line for line in result.splitlines() if "error:" in line)
        return label, error.split("/", 1)[-1]

    # Each mutation has a distinct filename, including repeated modules.
    workers = max(1, int(os.environ.get("SCP_MUTATION_JOBS", "2")))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for label, error in pool.map(reject, enumerate(changes, 1)):
            print("REJECTED", label, "-", error, flush=True)
print(f"Rejected all {len(changes)} boundary source mutations.")

