"""Check Lean's axiom reports for the replayed endpoints."""
import re
import sys
from pathlib import Path

expected = {
    "Erdos77.Multiplicity.dyadic_quadratic_transfer",
    "Erdos77.MixedRamsey.consecutive_density_bound",
    "Erdos77.ramseyRoot_iff_dyadic_tripling",
    "Erdos77.BradacBalance.liminf_of_diagonal_conjecture",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
log = Path(sys.argv[1]).read_text()
for name in sorted(expected):
    report = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
    if report is None:
        raise SystemExit(f"Missing axiom report for {name}")
    used = {item.strip() for item in report[1].split(",") if item.strip()}
    if used - allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(used - allowed)}")
    print(f"{name}: {', '.join(sorted(used))}")
