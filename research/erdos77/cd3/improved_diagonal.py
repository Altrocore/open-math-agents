"""Replay the tightened global diagonal bound using the pinned CD3 checker.

Usage: python3 -I improved_diagonal.py A /path/to/quant /path/to/zbs.json
Use the python-flint environment for checker B.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", choices=("A", "B"))
    parser.add_argument("repository", type=Path)
    parser.add_argument("zbs", type=Path)
    parser.add_argument("--write-delta", type=Path, help="save or compare the native checker input")
    args = parser.parse_args()

    here = Path(__file__).resolve().parent

    def load(name):
        return json.loads((here / name).read_text())

    root = load("certificate.json")
    nested = load("nested.json")
    refined = load("refined.json")
    improvement = load("improved_diagonal.json")
    diagonal = improvement["diagonal"]
    for quantity in ("exponent", "upper_base"):
        if Fraction(diagonal[quantity]) >= Fraction(refined["diagonal"][quantity]):
            raise ValueError(f"The candidate must improve {quantity}.")
    root.update(diagonal)
    root["auxiliary_profiles"].extend(nested["profiles"])
    root["auxiliary_profiles"].extend(refined["profiles_append"])
    root["auxiliary_profiles"].extend(improvement["profiles_append"])
    root["additional_controls"].extend(nested["controls"])
    with tempfile.TemporaryDirectory() as directory:
        candidate = Path(directory) / "diagonal.json"
        candidate.write_text(json.dumps(root, separators=(",", ":")) + "\n")
        command = [sys.executable, "-I", str(here / "verify.py"), args.checker,
                   str(args.repository), str(args.zbs), str(candidate)]
        if args.write_delta is not None:
            command.extend(["--write-delta", str(args.write_delta)])
        subprocess.run(command, check=True)


if __name__ == "__main__":
    main()
