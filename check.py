"""Read-only reproduction checks. Run with CPython 3.13 and the standard library."""
import argparse
import hashlib
import subprocess
import sys
from pathlib import Path
from time import monotonic

ROOT = Path(__file__).resolve().parent
QUICK = [
    "check_exact.py", "fractional.py", "probes.py", "experiment/checks.py",
    "experiment/run.py --smoke",
]
FULL = [
    "construct_check.py", "construct_singleton_check.py",
    "construct_fractional_check.py", "construct_support_check.py",
    "construct_review_check.py", "lower_check.py", "lower_blind_check.py",
    "lower_paper_check.py", "unequal_check.py", "endpoint.py", "blind.py", "blind.py --review",
    "experiment/run.py", "experiment/audit.py", "experiment/gaps.py",
    "experiment/extension.py", "experiment/extension_check.py", "experiment/costs.py",
]


def verify():
    lines = (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    for line in lines:
        checksum, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        if ROOT not in path.parents or hashlib.sha256(path.read_bytes()).hexdigest() != checksum:
            raise SystemExit(f"File mismatch: {name}")
    print("Reference files verified:", len(lines), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="finite checks and parser smoke test")
    parser.add_argument("--verify", action="store_true", help="verify SHA256SUMS before testing")
    args = parser.parse_args()
    print(sys.version, flush=True)
    if args.verify:
        verify()
    start = monotonic()
    tests = QUICK if args.quick else QUICK + FULL
    for command in tests:
        name, *flags = command.split()
        path = ROOT / name
        print(f"\n--- {command}", flush=True)
        subprocess.run([sys.executable, "-B", "-X", "utf8", path.name, *flags],
                       cwd=path.parent, check=True)
    print(f"\nPassed {len(tests)} Python checks in {monotonic()-start:.1f} s.")


if __name__ == "__main__":
    main()

