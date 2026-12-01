"""Replay the tightened global diagonal bound using the pinned CD3 checker.

Usage: python3 -I improved_diagonal.py A /path/to/quant /path/to/zbs.json
Use the python-flint environment for checker B. Pass --tightened-root for
the smaller diagonal exponent on the same bank. Pass --window1000, alone or
with --tightened-root, to check the extra profiles and extraction schedule.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
import verify_nested


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the rational inequalities are checked.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", choices=("A", "B"))
    parser.add_argument("repository", type=Path)
    parser.add_argument("zbs", type=Path)
    parser.add_argument("--write-delta", type=Path, help="save or compare the native checker input")
    parser.add_argument("--tightened-root", action="store_true",
                        help="validate the reoptimized diagonal route on the same profiles")
    parser.add_argument("--window1000", action="store_true",
                        help="also validate the 1000-fold cross-scale extraction")
    args = parser.parse_args()


    def load(name):
        return json.loads((HERE / name).read_text())

    root = load("certificate.json")
    nested = load("nested.json")
    refined = load("refined.json")
    improvement = load("improved_diagonal.json")
    diagonal = improvement["diagonal"]
    for quantity in ("exponent", "upper_base"):
        if Fraction(diagonal[quantity]) >= Fraction(refined["diagonal"][quantity]):
            raise ValueError(f"The candidate must improve {quantity}.")
    root["auxiliary_profiles"].extend(nested["profiles"])
    root["auxiliary_profiles"].extend(refined["profiles_append"])
    root["auxiliary_profiles"].extend(improvement["profiles_append"])
    root["additional_controls"].extend(nested["controls"])
    if args.tightened_root:
        tightened = load("tightened_root.json")
        if tightened["profiles_append"]:
            raise ValueError("The tightened root must use the existing profile bank.")
        candidate = tightened["diagonal"]
        for quantity in ("exponent", "upper_base"):
            if Fraction(candidate[quantity]) >= Fraction(diagonal[quantity]):
                raise ValueError(f"The tightened root must improve the previous {quantity}.")
        profile_count = len(root["auxiliary_profiles"])
        if any(not 0 <= cell["auxiliary"] < profile_count for cell in candidate["segments"]
               if "auxiliary" in cell):
            raise ValueError("The tightened root references an unavailable auxiliary profile.")
        diagonal = candidate
    root.update(diagonal)
    if args.window1000:
        window = load("window1000.json")
        root["auxiliary_profiles"].extend(window["profiles_append"])
    with tempfile.TemporaryDirectory() as directory:
        candidate = Path(directory) / "diagonal.json"
        candidate.write_text(json.dumps(root, separators=(",", ":")) + "\n")
        command = [sys.executable, "-I", str(HERE / "verify.py"), args.checker,
                   str(args.repository), str(args.zbs), str(candidate)]
        if args.write_delta is not None:
            command.extend(["--write-delta", str(args.write_delta)])
        subprocess.run(command, check=True)
    if args.window1000:
        scenario = window["scenario"]
        assert scenario["factor"] == 1000
        assert Fraction(scenario["a"]) < Fraction(root["exponent"])
        bank = verify_nested.read_bank_inputs(
            args.repository / "certs/certCD3-full.json.gz", verify_nested.BANK_GZIP_SHA, root)
        bank["sources"].extend(root["additional_sources"])
        bank["added"] = [entry["profile"] for entry in root["auxiliary_profiles"]]
        verify_nested.bank = bank
        verify_nested.verify_schedule(scenario)


if __name__ == "__main__":
    main()
