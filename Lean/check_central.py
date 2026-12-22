"""Negative checks for the central-exchange result. Run inside lake env."""
from concurrent.futures import ThreadPoolExecutor
import os
import pathlib
import re
import subprocess
import tempfile

changes = [
    ("SelectionScan", "attach (scan I B cutB true blocksB) picksB", "attach [] picksB", "drop B from four-point scan"),
    ("SelectionScan", "attach (scan I D cutD true blocksD) picksD", "attach blocksD picksD", "include hard D unconditionally"),
    ("SelectionScan", "def fourth : Labels := [3]", "def fourth : Labels := [2]", "wrong external soft leg"),
    ("SelectionScan", "attach (scan I U cutE true triU) picksU", "attach [] picksU", "omit squeezed mixing"),
    ("SelectionScan", "attach (scan I C cutC both ps) (choicesC both)", "attach (scan I C cutC both ps) (choicesC false)", "discard second C contraction"),
    ("SelectionOrbit", "⟨exchange p,!q,.c y x false⟩", "⟨exchange p,true,.c y x false⟩", "duplicate C charge"),
    ("SelectionRead", "cycleC (p : Labels) := match p.getD 1 1", "cycleC (p : Labels) := match p.getD 2 2", "wrong hard mixing leg in C"),
    ("SelectionRead", "(squeezedPlaces Kind.u).map fun l =>", "((squeezedPlaces Kind.u).take 1).map fun l =>", "drop a squeezed placement after selection"),
    ("Wedge", "A.bulk t - B.raw t * A.edge t", "A.bulk t + B.raw t * A.edge t", "coincident flux sign"),
    ("Contact", "(↑(-t):ℂ)^3 * (fluxAt", "(↑(-t):ℂ)^4 * (fluxAt", "equal-time power"),
    ("Joint", "fixed E E (left p u) (right p u)", "fixed E E (right p u) (left p u)", "SK weight exchange"),
    ("Joint", "factor h * jump p h u e x y - removed", "factor h * jump p h u e x y + removed", "integer jet sign"),
    ("Joint", "(cis (p.l*L)*conj z)*crossSK", "(cis (p.l*L)*z)*crossSK", "nonlocal conjugation"),
    ("Read", "SK.abel (joint p n K s) - pack", "SK.abel (joint p n K s) + pack", "series readout sign"),
    ("Signals", "D.k D.k s)\n\ndef EqA", "D.k D.k (2*s))\n\ndef EqA", "squeezed momentum"),
    ("ExchangeWeight", "right t := max ‖t 1‖ ‖t 3‖", "right t := max ‖t 1‖ ‖t 2‖", "omit a hard mixing time in the shared cutoff"),
    ("ExchangeAll", "switched triple e (weightB p k q x y)", "switched triple e (weightB p k (!q) x y)", "incorrect charge in the regulated arm"),
    ("ExchangePast", "six w p k r 0 0 θ s u", "six w p k r 0 0 θ s (!u)", "exchange BD phase sectors"),
    ("ExchangeArmWick", "rawU p B i j (ray q) true z ![a,b]", "-rawU p B i j (ray q) true z ![a,b]", "reverse sign of the squeezed Wick kernel"),
    ("ExchangeBoxWick", "cPath p B K d ![a,b,c] t q", "-cPath p B K d ![a,b,c] t q", "reverse sign of the four-point Wick kernel"),
    ("ExchangeReference", "centered p true t k - centered p false t k", "centered p true t k + centered p false t k", "wrong SK subtraction of the constant hard test"),
    ("ExchangeDirectBase", "V t*T t) - N)/(t:ℂ)^4", "V t*T t) + N)/(t:ℂ)^4", "reverse Taylor subtraction at the late boundary"),
    ("ExchangeFP", "ref p k t) - factor p k * residue", "ref p k t) + factor p k * residue", "wrong sign of endpoint logarithm"),
    ("ExchangeUnit", "*χ₃ p.l p.m - (1-(p.c:ℂ))", "*χ₃ p.l p.m + (1-(p.c:ℂ))", "wrong contact residue"),
    ("ExchangeArmFP", "physicalT p B i j s none false ![x] q +", "physicalT p B i j s none false ![x] q -", "wrong direct squeezed SK sum"),
    ("ExchangeDirectWick", "Boxes.dTerm p B K ![false] ![x] q +", "Boxes.dTerm p B K ![false] ![x] q -", "wrong direct single-soft SK sum"),
    ("ExchangeDiffEnds", "six w p k r e 0 0 s b - target w", "six w p k r e 0 0 s b + target w", "reverse the reference sign at fixed soft momentum"),
    ("ExchangeOrder", "0 s b) pos0 (𝓝 (Exchange.physical", "0 s (!b)) pos0 (𝓝 (Exchange.physical", "exchange the exact SK projections before removing the switch"),
    ("ExchangeOrderSignal", "Tendsto (fun s => reading p k r n s -", "Tendsto (fun s => reading p k r n s +", "opposite sign of the restored finite signal"),
    ("ExchangeOrderRead", "Sample.read w p e 0 (Geometry.quad k r) s -", "Sample.read w p e 0 (Geometry.quad k r) s +", "add the leading separated integral twice"),
    ("ExchangeArmTerminal", "Terminal (fun q e => readC p B i j s e q) v", "Terminal (fun q e => readC p B i j s e q) (-v)", "wrong soft frequency in squeezed post-Abel projection"),
    ("ExchangeDirectAbel", "released p B Y e q) v V", "released p B Y e q) v (-V)", "change single-soft contact coefficient after removal of the switch"),
    ("ExchangeBoxInnerWick", "bridge p K a b x y (K 0 + ray q) * centered", "bridge p K a b x y (K 0 - ray q) * centered", "reverse soft momentum routing under the mixed leg"),
    ("ExchangeAbelFlux", "2*w*((n:ℂ)+z-1)", "2*w*((n:ℂ)+z+1)", "wrong coefficient in the Green identity"),
    ("ExchangeAbelRoot", "tone v q * (Triad.factor p v * Bulk.power (Δ v) t)", "-tone v q * (Triad.factor p v * Bulk.power (Δ v) t)", "wrong sign in the harmonic source"),
    ("ExchangeAbelDE", "harmonic p p.m q t - harmonic p (-p.m) q t", "harmonic p p.m q t + harmonic p (-p.m) q t", "reverse one free soft power in the physical equation"),
    ("Large", "D.r (D.x/T) (D.y/T) (D.z/T)", "D.r (D.x/T) (D.y/T) (D.y/T)", "single-soft hard triangle"),
    ('ExchangeOrderedEnds', 'fun s => restoredTree p k r n s -', 'fun s => restoredTree p k r n s +', 'opposite sign in the time-first collapsed waveform'),
    ('ExchangeOrderedEnds', 'residue p k r s = endValue p k r s', 'residue p k r s = -endValue p k r s', 'opposite residual when comparing switch and endpoint orders'),
    ('ExchangeGradientSum', 'readC p B i j s e q + released p B i j s q e + U q e', 'readC p B i j s e q + released p B i j s q e - U q e', 'subtract the squeezed mixed diagram'),
    ('ExchangeGradientSum', 'directValue p R v + result p R v + mixed p R v', 'directValue p R v - result p R v + mixed p R v', 'reverse the squeezed gradient coefficient'),
    ("ExchangeGradientSum", "sumC p B i j s U q -", "sumC p B i j s U q +", "wrong sign of the restored squeezed waveform"),
    ('ExchangeSingleSum', 'currentB p (cycle ∘ cycle ∘ X) q e) +', 'currentB p (cycle ∘ X) q e) +', 'repeat a hard placement of diagram b'),
    ('ExchangeSingleSum', 'currentC p X q e)', '(-currentC p X q e))', 'reverse one placement of diagram c'),
    ('ExchangeSingleWave', 'observable D p B X q - target D p q', 'observable D p B X q + target D p q', 'wrong sign of the restored single-soft waveform'),
    ('ExchangeChargedResolve', 'damping b |y| * (raw p B K q s a x y', 'damping b |y| * (-raw p B K q s a x y', 'incorrect inner charged integral'),
    ('ExchangeChargedWick', '∑ b : Bool, Attach.three fun z => Boxes.bTerm p B K z ![b,a] ![y,x] q', '∑ b : Bool, Attach.three fun z => Boxes.bTerm p B K z ![a,b] ![y,x] q', 'wrong SK assignment in diagram b'),
    ('ExchangeCarrierVertex', 'else bridge p K a b x y (K 0 + ray q)', 'else bridge p K a b x y (K 0 - ray q)', 'wrong diagonal in the second contraction of diagram c'),
    ('ExchangePinchDefect', '-2*Δ v*(∫ t in Iio (0:ℝ), D e t*L p F R v t)', '2*Δ v*(∫ t in Iio (0:ℝ), D e t*L p F R v t)', 'reverse the charged Green identity'),
    ('ExchangeSurfaceECombine', 'readE p B X true q e + Attach.norm p', 'readE p B X true q e - Attach.norm p', 'incorrect signed sum of the two branches of diagram e'),
    ("GeneralExample", "scalar (transverse (X s 0)) (transverse (X s 2)) = 9/35", "scalar (transverse (X s 0)) (transverse (X s 2)) = 0", "force the asymmetric transverse directions to be orthogonal"),
    ("GeneralPath", "Tendsto (fun s => mag (X s 2)) pos0 (𝓝 l)", "Tendsto (fun s => mag (X s 2)) pos0 (𝓝 k)", "force the third hard magnitude to the first pair's energy scale"),
    ("GeneralDiffEnds", "Tendsto (fun s => value p (X s) s) pos0 (𝓝 0)", "Tendsto (fun s => value p (X s) s) pos0 (𝓝 1)", "leave a finite residual after removal of all cutoffs"),
    ("GeneralDyson", "Real.exp (-(e * ‖t‖))", "Real.exp (e * ‖t‖)", "reverse the sign of the individual Dyson vertex switches"),
    ("GeneralSew", "(k₁ s) (k₂ s) (k₃ s) (k₄ s) s : ℂ", "(k₁ s) (k₂ s) (k₃ s) (k₄ s) (2*s) : ℂ", "double the diagonal in the finite collapsed waveform"),
    ("GeneralMixLimits", "conj (mixedIntegral p u w true (!a) (-v) e)", "conj (mixedIntegral p u w true (!a) v e)", "omit the frequency conjugation of the opposite charge"),
    ("GeneralEnd", "response p (i k) (j k) q a (index p.m u)", "response p (i k) (j k) q a (index p.m (!u))", "swap the two soft powers at a moving hard end"),
    ("GeneralDirect", "kernel p (mag i) (mag j) (scalar i j) q a v (-t)", "kernel p (mag i) (mag j) (-(scalar i j)) q a v (-t)", "reverse the spatial gradient contraction in the direct density"),
    ("GeneralProjection", "Sample.error p K s 0 0 w + cut w p K s + ordered w p K", "Sample.error p K s 0 0 w + cut w p K s - ordered w p K", "reverse the ordering correction at the conserved quartet"),
    ('GeneralRecovery', '(reference w p K s e - reference w p K s 0)', '(reference w p K s e + reference w p K s 0)', 'add back the collapsed reference with the wrong sign'),
    ('GeneralReading', 'GeneralDiff.value p K s + rect p K s', 'GeneralDiff.value p K s - rect p K s', 'reverse both projected hard arms after the time limits'),
    ('GeneralComponents', 'varying : Tendsto (fun s => read p (X s) s - actual p (X s) s)', 'varying : Tendsto (fun s => read p (X s) s + actual p (X s) s)', 'opposite sign against the four actual hard magnitudes'),
    ('GeneralScale', '/ External.pref p = 1 := by', '/ External.pref p = 2 := by', 'double the normalization of the squeezed mixed integral'),
    ('GeneralCActual', '(mag (i q)) (mag (j q)) q))', '(mag (i q)) (mag (j q)) (2*q)))', 'double the physical momentum in the moving squeezed formula'),
    ('GeneralPhysical', '(r/total D)^(3/2:ℝ)', '(r/total D)^(5/2:ℝ)', 'change the absolute soft prefactor after conversion of units'),
    ('GeneralUniform', '‖read p K s - actual p K s‖ < ε', '‖read p K s - actual p K s‖ < -ε', 'claim a negative uniform error tolerance'),
    ('GeneralScale', '2 / (ExchangeSingle.total D:ℂ)^9', '1 / (ExchangeSingle.total D:ℂ)^9', 'lose one charge orientation of the physical single-soft waveform'),
    ('GeneralCyclic', 'attach [[2,0,1,3]] (bits.map .d)', 'attach [[2,0,1,3]] (bits.map .d) ++ attach [[2,0,1,3]] (bits.map .d)', 'duplicate the cyclic representative of d'),
    ("GeneralPrescription","General.reference w p K s e + two (switched e r) p K s","General.reference w p K s e - two (switched e r) p K s","subtract instead of restoring the common hard kernels"),
    ("GeneralPrescription","F t ∂window w) + ct (-w.b)","F t ∂window w) - ct (-w.b)","change the sign of the contact subtraction in the finite kernel list"),
]
root = pathlib.Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix="central-tests-",dir=root) as d:
    def reject(job):
        index, (name, old, new, label) = job
        src = (root / "MWZ" / ((name if name.startswith(("Selection", "Exchange", "General")) else "Central" + name) + ".lean")).read_text()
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
print(f"Rejected all {len(changes)} source mutations.")

