"""Verify the clock signals from the paper, including the common past and final time."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
source = root / "Lean"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--negative", action="store_true", help="also run all 138 negative checks")
parser.add_argument("--central", action="store_true", help="accepted for compatibility, now the default")
args = parser.parse_args()
base = Path.home() / "Library/Caches/ScalarChemicalPotential"
default = base / "v3-central-common-past-integrated-4.36.0" if sys.platform == "darwin" else Path.home() / ".cache/scp-central-common-past-integrated-4.36.0"
cache = Path(os.environ.get("SCP_LEAN_CACHE_DIR", default)).expanduser().resolve()
cache = cache / "review"
cache.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env.setdefault("LEAN_NUM_THREADS", "4")
env["PYTHONDONTWRITEBYTECODE"] = "1"
with tempfile.TemporaryDirectory(dir=cache, prefix="run-") as temp:
    project = Path(temp)
    work = project / "Lean"
    work.mkdir()
    for name in ("main.tex", "AssumptionAudit.lean", "ProofDependencies.lean", "check-orders.py"):
        shutil.copy2(root / name, project)
    dirs = ["Clock", "PhyslibAlpha", "MWZ"]
    for name in dirs:
        shutil.copytree(source / name, work / name, ignore=shutil.ignore_patterns(".DS_Store", "Reject*.lean"))
    for path in source.iterdir():
        if path.is_file() and (path.suffix in (".lean", ".py", ".toml", ".json") or path.name == "lean-toolchain"):
            shutil.copy2(path, work / path.name)
    def run(*cmd):
        print("+", *cmd, flush=True)
        subprocess.run(list(cmd), cwd=work, check=True, env=env)

    local = cache / ".lake"
    local.mkdir(exist_ok=True)
    try:
        (work / ".lake").symlink_to(local, target_is_directory=True)
    except OSError:
        # Allow local verification on systems without symlink permissions.
        local = work / ".lake"
        local.mkdir(exist_ok=True)
    packages = local / "packages"
    run(sys.executable, "-B", "sync.py")
    if not (packages / "mathlib/.lake/build/lib/lean").is_dir():
        run("lake", "exe", "cache", "get")
    run("lake", "env", "lean", "--version")
    run("lake", "build", "MWZ.GeneralRegression", "MWZ.CommonOrderReadings", "MWZ.SyncedPastBridge", "MWZ")
    run("lake", "env", "lean", "-DwarningAsError=true", "CentralAudit.lean")
    run("lake", "env", "lean", "-DwarningAsError=true", "BoundaryAudit.lean")
    run("lake", "env", "lean", "-DwarningAsError=true", "SyncedPastAudit.lean")
    run("lake", "env", "lean", "-DwarningAsError=true", "ConsumeSynced.lean")
    for prefix, module in (("general", "GeneralInputs.lean"), ("boundary", "BoundaryInputs.lean"), ("synced", "SyncedPastInputs.lean")):
        print("+ lake env lean -DwarningAsError=true", module, flush=True)
        report = work / f"{prefix}-inputs.log"
        with report.open("w") as out:
            result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", module],
                cwd=work, env=env, stdout=out, stderr=subprocess.STDOUT)
        lines = report.read_text().splitlines()
        if result.returncode:
            sys.exit("\n".join(lines))
        print(lines[0], flush=True)
        if os.environ.get("SCP_AUDIT_DIR"):
            destination = Path(os.environ["SCP_AUDIT_DIR"]).expanduser().resolve()
            destination.mkdir(exist_ok=True, parents=True)
            for audit_file in (report.name, f"{prefix}-deps.tsv"):
                shutil.copyfile(work / audit_file, destination / audit_file)
    if args.negative:
        run("lake", "env", sys.executable, "-B", "../check-orders.py")
        run("lake", "env", sys.executable, "-B", "check_boundaries.py")
        run("lake", "env", sys.executable, "-B", "check_central.py")
        run("lake", "env", sys.executable, "-B", "check_synced.py")
    print("Central common-past, common-surface and contour verification passed.", flush=True)
