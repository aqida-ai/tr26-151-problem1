"""Verify the release in a clean output directory. Python 3.10+; no Python packages."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = (
    "TheoremL", "StarIncidence", "StarOverlap", "Theorem1_StarKernel",
    "NinePoint", "ProjectiveAverage", "BlockPacking", "ProjectiveLimit",
    "ComplexCost", "Sphere", "SphereVieta", "SphereRoots", "SphereQuadratic",
    "SphereSlice", "Formalization",
)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = tuple(re.findall(r"^#print axioms (\S+)", (ROOT / "Formalization.lean").read_text(encoding="utf-8"), re.M))

def command(args, env=None):
    p = subprocess.run(args, cwd=ROOT, env=env, text=True, encoding="utf-8",
                       errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout)
    return p.stdout

def audit(output):
    seen = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        seen[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    missing = set(TARGETS) - set(seen)
    extra = {name: sorted(seen[name]-STANDARD) for name in seen if seen[name]-STANDARD}
    if missing or extra:
        raise SystemExit(f"Incomplete axiom audit. Missing {missing}, extra {extra}")
    for name in TARGETS:
        print(name, sorted(seen[name]))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, help="An existing set of built Lake package checkouts")
    parser.add_argument("--lean", default="lean", help="Lean binary for the pinned toolchain")
    args = parser.parse_args()
    if len(TARGETS) != 14 or len(set(TARGETS)) != 14:
        raise SystemExit("Formalization.lean must audit all 14 distinct release declarations")
    if not args.packages:
        build = command(["lake", "build", *MODULES])
        if "declaration uses 'sorry'" in build or "declaration uses `sorry`" in build:
            raise SystemExit(build)
        print(f"Built all {len(MODULES)} release modules.")
        audit(command(["lake", "env", "lean", "Formalization.lean"]))
        return
    packages = args.packages.resolve()
    manifest = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf-8"))
    libs = []
    for pkg in manifest["packages"]:
        checkout = packages/pkg["name"]
        head = command(["git", "--no-optional-locks", "-C", str(checkout), "rev-parse", "HEAD"]).strip()
        if head != pkg["rev"]:
            raise SystemExit(f"{pkg['name']} revision mismatch")
        lib = checkout/".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(str(lib))
    version = command([args.lean, "--version"]).strip()
    if "4.30.0-rc2" not in version:
        raise SystemExit(f"Unexpected toolchain {version}")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="tr26_151_lean_") as stage:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([stage, *libs]))
        for name in MODULES:
            source = ROOT/(name+".lean")
            output = command([args.lean, "--root="+str(ROOT), "-o", str(Path(stage)/(name+".olean")), str(source)], env)
            if "sorryAx" in output or "declaration uses 'sorry'" in output:
                raise SystemExit(output)
            print(name, hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
        audit(output)

if __name__ == "__main__":
    main()
