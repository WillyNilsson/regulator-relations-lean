"""certXiv-compatible finite replay; this is computational evidence, not Lean."""
from pathlib import Path
import os
import runpy
import sys

ROOT = Path(__file__).resolve().parent
sys.dont_write_bytecode = True

def main():
    # No network, external executable, dependency download, or output-file write.
    os.chdir(ROOT / "Proof")
    runpy.run_path("check.py", run_name="__main__")
    os.chdir(ROOT)
    runpy.run_path(str(ROOT / "Checks" / "check.py"), run_name="__main__")
    runpy.run_path(str(ROOT / "Checks" / "check_polynomial_identities.py"), run_name="__main__")
    print("Finite replay passed. Lean kernel verification requires the separate Lean build.")

if __name__ == "__main__":
    main()
