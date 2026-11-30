"""Kernel-check the finite extension results with the preinstalled prize Lean toolchain."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


SOURCE = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.33.1"
MODULES = ("ExactSignature", "RobustSignature", "MaximalSignature", "TwinGrowth", "CliqueIncidence",
           "ConsecutiveClasses", "ExtensionCertificate", "CliqueDeletion")
THEOREMS = (
    "ExactSignature.exactSignatureFin_lt",
    "ExactSignature.templateSignature_lt",
    "RobustSignature.matching_after_deletion",
    "RobustSignature.robustBall_lt",
    "MaximalSignature.maximalBall_le",
    "TwinGrowth.allSafeTwins_avoid",
    "TwinGrowth.vertices_length",
    "TwinGrowth.vertices_nodup",
    "TwinGrowth.mem_vertices",
    "CliqueIncidence.atLeast_mul_le_atMost",
    "CliqueIncidence.cliqueExterior_incidence",
    "CliqueIncidence.regularCliqueExterior",
    "CliqueIncidence.telescoping_prefix_bound",
    "ConsecutiveClasses.signatureClass_clique",
    "ConsecutiveClasses.signatureClass_size",
    "ConsecutiveClasses.exterior_le_classes",
    "ExtensionCertificate.exists_untouched",
    "ExtensionCertificate.Clause.forces_extension",
    "ExtensionCertificate.certificate_sound",
    "CliqueDeletion.edits_per_clique",
    "CliqueDeletion.weighted_clique_deletion_bound",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    installed = subprocess.check_output(["elan", "toolchain", "list"], text=True)
    if TOOLCHAIN not in {line.split()[0] for line in installed.splitlines() if line.strip()}:
        raise SystemExit(f"The replay requires the installed {TOOLCHAIN} toolchain.")
    lean = ["nice", "-n", "10", "elan", "run", TOOLCHAIN, "lean", "-j", "1"]
    with TemporaryDirectory(prefix="ramsey-signatures-") as directory:
        objects = Path(directory)
        env = {**os.environ, "LEAN_PATH": directory}
        for module in MODULES:
            subprocess.run(
                [*lean, "--root=.", "-o", str(objects / f"{module}.olean"), f"{module}.lean"],
                cwd=SOURCE, env=env, check=True,
            )
        audit = objects / "Audit.lean"
        audit.write_text("".join(f"import {module}\n" for module in MODULES) +
                         "".join(f"#print axioms Erdos77.{name}\n" for name in THEOREMS))
        report = subprocess.check_output([*lean, str(audit)], env=env, text=True)
        for name in THEOREMS:
            prefix = f"'Erdos77.{name}' "
            entries = [line[len(prefix):] for line in report.splitlines() if line.startswith(prefix)]
            if entries == ["does not depend on any axioms"]:
                continue
            if len(entries) != 1 or not entries[0].startswith("depends on axioms: [") or not entries[0].endswith("]"):
                raise SystemExit(f"Missing or unexpected axiom report for {name}: {entries}")
            axioms = entries[0].removeprefix("depends on axioms: [")[:-1].split(", ")
            if set(axioms) - STANDARD_AXIOMS:
                raise SystemExit(f"Unexpected axioms for {name}: {axioms}")
        print(report.rstrip())


if __name__ == "__main__":
    main()
