"""Check proof sources, catalog integrity, probe replays, Lean kernel dependencies and build isolation."""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from pathlib import Path

import catalog
import check_issue_mirror

ROOT = catalog.ROOT
BANNED = {"sorry", "admit", "axiom", "unsafe", "native_decide", "implemented_by", "native"}
# "native" also blocks `decide +native` and `{ native := true }` escape hatches.
# bv_decide is permitted: simple goals need no extra axioms; LRAT goals add a
# certificate axiom whitelisted below (empirically verified on leanprover/lean4:v4.35.0).
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
# bv_decide's trusted LRAT certificate axiom, named <decl>._native.bv_decide.ax_*
# (asserts `verifyBVExpr expr cert = true`). Permitted by project policy; the
# official emulator remains the ground truth for cross-checking.
BV_DECIDE_AXIOM = re.compile(r"[^\s,\[\]]+\._native\.bv_decide\.ax_\d+(?:_\d+)*")


def code_only(text: str) -> str:
    """Remove Lean strings and nested comments before checking executable tokens."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append(" ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = end if end >= 0 else len(text)
        elif text[i] == '"':
            out.append(" ")
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("unterminated Lean comment")
    return "".join(out)


def validate_source(text: str, filename: str) -> None:
    code = code_only(text)
    forbidden = set(re.findall(r"[A-Za-z_][A-Za-z_0-9]*", code)) & BANNED
    if forbidden:
        raise ValueError(f"{filename}: untrusted proof escape: {sorted(forbidden)}")
    if "skipKernelTC" in code or "optimalProven" in code:
        raise ValueError(f"{filename}: kernel bypass or evidence-free promotion")
    for imports in re.findall(r"^import\s+([^\n]+)", code, re.M):
        for module in imports.split():
            # The development depends on the Lean core only (Mathlib was dropped;
            # ProofsLean/MathlibFragment.lean restates the few facts it used).
            if (module == "Std" or module.startswith("Std.")
                    or (module == "Lean" and filename == "Check.lean")):
                continue
            if module == "ProofsLean" or module.startswith("ProofsLean."):
                if (ROOT / (module.replace(".", "/") + ".lean")).exists():
                    continue
            raise ValueError(f"{filename}: unreviewed/stale import {module}")


def expected_axiom_reports(check_source: str) -> int:
    count = len(re.findall(r"^#print axioms\s+\S+", code_only(check_source), re.M))
    if not count:
        raise ValueError("Check.lean requests no kernel dependency reports")
    return count


def validate_axioms(output: str, expected: int) -> None:
    records = re.findall(r"depends on axioms:\s*\[([^]]*)\]", output)
    no_axioms = re.findall(r"does not depend on any axioms", output)
    if len(records) + len(no_axioms) != expected:
        raise ValueError(f"expected {expected} kernel dependency reports, got "
                         f"{len(records) + len(no_axioms)}: {output}")
    for record in records:
        names = {x.strip() for x in record.split(",") if x.strip()}
        untrusted = {n for n in names - ALLOWED_AXIOMS if not BV_DECIDE_AXIOM.fullmatch(n)}
        if untrusted:
            raise ValueError(f"untrusted kernel dependencies: {untrusted}")


def validate_import_closure() -> None:
    reachable, pending = set(), ["ProofsLean"]
    while pending:
        module = pending.pop()
        if module in reachable:
            continue
        reachable.add(module)
        path = ROOT / (module.replace(".", "/") + ".lean")
        for imports in re.findall(r"^import\s+([^\n]+)", code_only(path.read_text()), re.M):
            pending.extend(m for m in imports.split() if m.startswith("ProofsLean."))
    actual = {"ProofsLean"} | {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".")
                              for p in (ROOT / "ProofsLean").rglob("*.lean")}
    if actual != reachable:
        raise ValueError(f"unbuilt or missing proof sources: {actual ^ reachable}")


# Probe executables and the evidence whose vectors.tsv is exactly their output.
# The official tools compared those vectors when the evidence was recorded, so
# an unchanged replay shows the current Lean model still produces the outputs
# that were checked against assemble3/gpfn3 (and the Rust simulator tests).
PROBE_REPLAYS = {
    "alu_probe": "integer-alu",
    "untyped_probe": "untyped-alu",
    "memory_probe": "pe-memory",
    "dynamic_address_probe": "dynamic-address",
    "mask_probe": "masks",
    "forwarding_probe": "forwarding",
    "lbf_encoded_probe": "lbf-encoded",
}
TARGETS = ["proofs_lean", *PROBE_REPLAYS, "matrix_bf_probe"]


def replay_probes() -> None:
    """Every row the official tools confirmed must be reproduced exactly.

    Rows a record marks `unresolved` (the official tools could not decide them,
    e.g. the assembler rejected the whole VSM) are not confirmations, so the
    model may have resolved them since from other evidence."""
    for executable, evidence in PROBE_REPLAYS.items():
        result = subprocess.run([str(ROOT / ".lake/build/bin" / executable)], cwd=ROOT,
                                capture_output=True, text=True, timeout=300)
        if result.returncode:
            raise SystemExit(result.stdout + result.stderr)
        directory = ROOT / "evidence" / evidence
        recorded = (directory / "vectors.tsv").read_text().splitlines()
        replayed = result.stdout.splitlines()
        records = json.loads((directory / "reference.json").read_text()).get("records", [])
        unresolved = {index for index, row in enumerate(records) if row.get("unresolved")}
        if len(replayed) != len(recorded) or any(
                old != new for index, (old, new) in enumerate(zip(recorded, replayed))
                if index not in unresolved):
            raise SystemExit(f"{executable}: the Lean model no longer reproduces "
                             f"evidence/{evidence}/vectors.tsv; rerun its reference script")
        print(f"replayed {executable}: evidence/{evidence}/vectors.tsv "
              f"({len(recorded) - len(unresolved)} confirmed rows, {len(unresolved)} unresolved)")


def main() -> None:
    check_issue_mirror.validate()
    if (ROOT / "coverage.json").read_text() != catalog.render(catalog.coverage_catalog()):
        raise SystemExit("coverage.json is stale or contains unsupported claims; "
                         "run proofs_lean/scripts/catalog.py")
    sources = [*sorted(ROOT.glob("*.lean")), *sorted((ROOT / "ProofsLean").rglob("*.lean"))]
    for path in sources:
        validate_source(path.read_text(), str(path.relative_to(ROOT)))
    validate_import_closure()
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    # Keep the local package build cache. CI starts from a clean checkout, while
    # developers should not pay for a full parallel rebuild on every audit run.
    build = subprocess.run([lake, "build", *TARGETS], cwd=ROOT, capture_output=True, text=True,
                           timeout=3600)
    if build.returncode:
        raise SystemExit(build.stdout + build.stderr)
    replay_probes()
    result = subprocess.run([lake, "env", "lean", "Check.lean"], cwd=ROOT, capture_output=True,
                            text=True, timeout=1800)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    validate_axioms(result.stdout + result.stderr,
                    expected_axiom_reports((ROOT / "Check.lean").read_text()))
    if not re.search(r"AUDIT_DECLARATIONS: [1-9][0-9]*", result.stdout + result.stderr):
        raise SystemExit("missing audit of all project declarations")
    print(result.stdout.strip())
    print("PASS: MN-Core semantic model builds without escapes, depends only on trusted "
          "axioms, and reproduces the recorded reference evidence.")


if __name__ == "__main__":
    main()
