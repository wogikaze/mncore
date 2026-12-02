"""Inventory the Lean model's coverage and the finite evidence that compares it
with the official tools and the Rust simulator. No promotion heuristics."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parent
# Official binaries are pinned when present; they are not distributed in CI.
OFFICIAL_TOOLS = (
    "judge/judge-py/mncore2_emuenv/assemble3",
    "judge/judge-py/mncore2_emuenv/gpfn3_package_main",
)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_recorded_hashes(items: list[dict], label: str, snapshot: Path | None = None) -> None:
    """Check the input hashes an evidence record was produced from.

    Only the evidence itself is pinned: frozen snapshot copies stored next to
    a record and the official binaries when they are installed.  Every other
    recorded path (Lean model sources, probe programs, scripts, Rust simulator
    sources, manual chapters, judge.py, problem answers, sibling evidence
    records) changes legitimately and is kept as provenance only.  The
    evidence's own data files (vectors, programs, artifacts) are pinned by the
    record's own digests, links between records are checked by content, and
    drift of the Lean model is caught by replaying the probe executables
    against the stored vectors (scripts/check.py).
    """
    for item in items:
        path = item["path"]
        if snapshot is not None and (snapshot / Path(path).name).exists():
            source = snapshot / Path(path).name
        elif path in OFFICIAL_TOOLS:
            source = REPO / path
            if not source.exists():
                continue
        else:
            continue
        if digest(source) != item["sha256"]:
            raise ValueError(f"{label}: recorded input changed: {path}")


def datapath_experiment(directory: str, spelling_column: int, allow_unknown: bool = False) -> dict | None:
    reference = ROOT / "evidence" / directory / "reference.json"
    experiment = None
    if reference.exists():
        record = json.loads(reference.read_text())
        vectors = reference.with_name("vectors.tsv")
        if digest(vectors) != record["vectors_sha256"]:
            raise ValueError("datapath reference vectors changed")
        if record["cases"] != len(vectors.read_text().splitlines()):
            raise ValueError("datapath reference case count mismatch")
        counts = dict(Counter(row.split("\t")[spelling_column] for row in vectors.read_text().splitlines()))
        if counts != record["cases_per_spelling"]:
            raise ValueError("datapath spelling coverage mismatch")
        unresolved = sum(bool(row.get("unresolved")) for row in record.get("records", [])) if allow_unknown else 0
        differences = record.get("differences", [row for row in record.get("records", [])
                                                  if not row["matched"] and not (allow_unknown and row.get("unresolved"))])
        if record["matched"] + unresolved != record["cases"] or differences:
            raise ValueError("datapath reference comparison has unresolved differences")
        if "records" in record:
            if len(record["records"]) != record["cases"]:
                raise ValueError("reference execution record count mismatch")
            if record["matched"] != sum(bool(row["matched"]) for row in record["records"]):
                raise ValueError("reference match count mismatch")
            if allow_unknown and record.get("unresolved") != unresolved:
                raise ValueError("reference unresolved count mismatch")
            for vector, row in zip(vectors.read_text().splitlines(), record["records"]):
                if vector.split("\t")[:3] != [row["unit"], row["scenario"], row["expected"]]:
                    raise ValueError("forwarding record is detached from its expected vector")
                if digest(reference.parent / row["program"]) != row["program_sha256"]:
                    raise ValueError("forwarding reference program changed")
                if allow_unknown and row.get("unresolved"):
                    if row["expected"] != "unknown" or row["matched"]:
                        raise ValueError("unknown semantics cannot be promoted to a passing comparison")
                    continue
                if not row["assembler_accepted"] or row["expected"] != row["observed"] or not row["values_match"]:
                    raise ValueError("unknown/assembly failure cannot be a passing forwarding comparison")
                if row["observed"] == "failure":
                    if row["returncode"] in (0, None) or "forwarding register failed" not in row["diagnostic"]:
                        raise ValueError("unrecognized failure cannot establish a forwarding counterexample")
                elif row["observed"] != "ok" or row["returncode"] != 0:
                    raise ValueError("unclassified forwarding outcome")
        verify_recorded_hashes(record["sources"], f"datapath comparison {directory}")
        if any(record[key] for key in ("proves_universal_conformance", "proves_isa_completeness", "proves_optimality")):
            raise ValueError("finite comparison cannot promote a universal claim")
        experiment = {"path": reference.relative_to(REPO).as_posix(),
                      "sha256": digest(reference), "cases": record["cases"],
                      "matched_cases": record["matched"], "unresolved_cases": unresolved,
                      "scope": record["scope"], "formal_conformance_proof": False}
    return experiment


def rotation_discrepancy() -> dict:
    directory = ROOT / "evidence/untyped-alu/initial-manual-assumption"
    for name, expected in json.loads((directory / "sha256.json").read_text()).items():
        if digest(directory / name) != expected:
            raise ValueError(f"changed rotation discrepancy snapshot: {name}")
    record = json.loads((directory / "reference.json").read_text())
    vectors = (directory / "vectors.tsv").read_text().splitlines()
    if digest(directory / "vectors.tsv") != record["vectors_sha256"]:
        raise ValueError("rotation discrepancy vectors changed")
    snapshots = ("proofs_lean/ProofsLean/IntegerALU.lean", "proofs_lean/ProofsLean/UntypedALU.lean",
                 "proofs_lean/UntypedProbe.lean", "proofs_lean/scripts/check_untyped_reference.py")
    if not set(snapshots) <= {item["path"] for item in record["sources"]}:
        raise ValueError("rotation discrepancy snapshot is detached from its record")
    verify_recorded_hashes(record["sources"], "rotation discrepancy", snapshot=directory)
    if (record["cases"], record["matched"], len(record["differences"])) != (384, 256, 128):
        raise ValueError("unexpected discrepancy counts")
    for row in record["differences"]:
        if row["oracle"] != vectors[row["index"]]:
            raise ValueError("discrepancy row is detached from its vector")
        fields = row["oracle"].split("\t")
        if fields[1] not in ("msl", "msr") or int(fields[7]) == 0:
            raise ValueError("rotation discrepancy must exercise a nonzero input LSB")
        if row["observed"] != [int(fields[6]), 0, int(fields[8])]:
            raise ValueError("unexpected rotation discrepancy shape")
    return {
        "operations": ["msl", "msr"], "status": "open",
        "manual_reading": "General one-long-word ALU rule says local first-input LSB passes through",
        "reference_observation": "MSB rotates; LSB is zero even for nonzero llr input",
        "canonical_partial_step": "unknown",
        "evidence": (directory / "reference.json").relative_to(REPO).as_posix(),
        "snapshot_manifest_sha256": digest(directory / "sha256.json"),
    }


def mask_model_correction() -> dict:
    directory = ROOT / "evidence/masks/initial-simulator-assumption"
    for name, expected in json.loads((directory / "sha256.json").read_text()).items():
        if digest(directory / name) != expected:
            raise ValueError(f"changed mask-error snapshot: {name}")
    record = json.loads((directory / "reference.json").read_text())
    vectors = (directory / "vectors.tsv").read_text().splitlines()
    if digest(directory / "vectors.tsv") != record["vectors_sha256"]:
        raise ValueError("mask-error vectors changed")
    verify_recorded_hashes(record["sources"], "mask-error snapshot", snapshot=directory)
    if (record["cases"], record["matched"], len(record["differences"])) != (768, 756, 12):
        raise ValueError("unexpected mask-error counts")
    if record["manual_profile_disagreements"]:
        raise ValueError("this correction is not a manual/reference discrepancy")
    for row in record["differences"]:
        if row["oracle"] != vectors[row["index"]]:
            raise ValueError("mask error is detached from its vector")
        fields = row["oracle"].split("\t")
        if fields[1] != "l" or fields[2] not in ("write", "both", "directive") or int(fields[5]) != 0:
            raise ValueError("unexpected mask error shape")
        if row["observed"] != [int(fields[13]), int(fields[14]), int(fields[12])]:
            raise ValueError("mask correction does not match observed manual behavior")
    return {
        "operations": ["long write mask"], "status": "corrected_local_simulator_and_lean_model",
        "error": "Legacy local simulator suppressed LSB write for all-zero long mask; official binary writes it",
        "evidence": (directory / "reference.json").relative_to(REPO).as_posix(),
        "snapshot_manifest_sha256": digest(directory / "sha256.json"),
        "corrected_simulator_source": "simulator/core/src/machine.rs",
    }


def forwarding_findings() -> dict:
    directory = ROOT / "evidence/forwarding/initial-uniform-assumption"
    for name, expected in json.loads((directory / "sha256.json").read_text()).items():
        if digest(directory / name) != expected:
            raise ValueError(f"changed forwarding-error snapshot: {name}")
    record = json.loads((directory / "reference.json").read_text())
    if (record["cases"], record["matched"]) != (39, 31):
        raise ValueError("unexpected initial forwarding comparison")
    vectors = (directory / "vectors.tsv").read_text().splitlines()
    if digest(directory / "vectors.tsv") != record["vectors_sha256"] or len(record["records"]) != len(vectors):
        raise ValueError("changed forwarding vectors")
    for vector, row in zip(vectors, record["records"]):
        if vector.split("\t")[:3] != [row["unit"], row["scenario"], row["expected"]]:
            raise ValueError("detached initial forwarding record")
        if digest(directory / row["program"]) != row["program_sha256"]:
            raise ValueError("changed initial forwarding program")
    verify_recorded_hashes(record["sources"], "initial forwarding snapshot", snapshot=directory)
    bad = [row for row in record["records"] if not row["matched"]]
    if Counter(row["unit"] for row in bad) != {"alu": 1, "mread": 2, "lbf": 5}:
        raise ValueError("unexpected initial forwarding mismatches")
    second = ROOT / "evidence/forwarding/matrix-retention-assumption"
    for name, expected in json.loads((second / "sha256.json").read_text()).items():
        if digest(second / name) != expected:
            raise ValueError("changed matrix-retention hypothesis snapshot")
    second_record = json.loads((second / "reference.json").read_text())
    if (second_record["cases"], second_record["matched"], second_record["unresolved"]) != (40, 33, 5):
        raise ValueError("unexpected matrix-retention hypothesis counts")
    return {"evidence": (directory / "reference.json").relative_to(REPO).as_posix(),
            "snapshot_manifest_sha256": digest(directory / "sha256.json"),
            "withdrawn_retention_hypothesis_manifest_sha256": digest(second / "sha256.json"),
            "corrected_simulator_source": "simulator/core/src/machine.rs",
            "corrected_model_error": "Flags-only mask-register writes do not force invalid forwarding data",
            "open_manual_reference_difference": "Absent matrix-read output observed as zero, not a disabled-producer error",
            "unresolved_encoding_cases": "Five whole VSM cases rejected by type inference; encoded-fragment behavior observed separately, but whole-program legality/decoding correspondence remains unproven"}


def encoded_lbf_experiment() -> dict | None:
    reference = ROOT / "evidence/lbf-encoded/reference.json"
    if not reference.exists():
        return None
    record = json.loads(reference.read_text())
    vectors = reference.with_name("vectors.tsv")
    if digest(vectors) != record["vectors_sha256"] or len(vectors.read_text().splitlines()) != record["cases"]:
        raise ValueError("encoded LBF vectors changed")
    if record["matched"] != record["cases"] or len(record["records"]) != record["cases"]:
        raise ValueError("unresolved encoded LBF comparisons")
    for vector, row in zip(vectors.read_text().splitlines(), record["records"]):
        if vector.split("\t")[:3] != [row["unit"], row["scenario"], row["expected"]]:
            raise ValueError("encoded LBF record detached from vector")
        directory = reference.parent / row["directory"]
        for name, expected in row["artifacts"].items():
            if digest(directory / name) != expected:
                raise ValueError(f"encoded LBF artifact changed: {name}")
        template = (directory / "template.asm").read_text().splitlines()
        driver = (directory / "driver.asm").read_text().splitlines()
        positions = [i for i, line in enumerate(template) if line.startswith("j ")]
        if len(positions) < 2:
            raise ValueError("encoded template lacks producer/consumer")
        insert = positions[0] + 1
        if (directory / "encoded.asm").read_text() != "\n".join(template[:insert] + driver + template[insert:]) + "\n":
            raise ValueError("encoded stream is not an unchanged word splice")
        template_source = (directory / "template.vsm").read_text().splitlines()
        at = template_source.index("l1bmm $lb0 $nowrite") + 1
        driver_source = (directory / "driver.vsm").read_text().splitlines()
        if (directory / "intended.vsm").read_text() != "\n".join(template_source[:at] + driver_source + template_source[at:]) + "\n":
            raise ValueError("intended VSM does not match source fragments")
        def words(name):
            lines = (directory / name).read_text().splitlines()
            if any(line.startswith("m ") for line in lines):
                raise ValueError("unexpected MV instruction")
            result = [line for line in lines if line.startswith("j ")]
            if any(not re.fullmatch(r"j [01]{426}", line) for line in result):
                raise ValueError("unexpected PE word width")
            return result
        encoded, full = words("encoded.asm"), words("full.asm")
        if not full or encoded[:len(full)] != full or not row["full_prefix_words_identical"]:
            raise ValueError("whole assembler output prefix differs from fragments")
        if row["full_vsm_accepted"]:
            if row["full_assembler_returncode"] != 0 or full != encoded:
                raise ValueError("accepted whole VSM differs from encoded stream")
        elif row["full_assembler_returncode"] == 0 or "ValueTypeFromUOpNode" not in (directory / "full.stderr.txt").read_text():
            raise ValueError("unclassified whole VSM rejection")
        if not row["matched"] or not row["fragment_assembly_accepted"] or row["returncode"] != 0 or not row["values_match"]:
            raise ValueError("encoded observation not verified")
    verify_recorded_hashes(record["sources"], "encoded LBF experiment")
    for key in ("whole_vsm_legality_proven", "decoder_correspondence_proven", "proves_universal_conformance", "proves_isa_completeness", "proves_optimality"):
        if record[key]:
            raise ValueError("fragment execution cannot prove whole VSM legality or optimality")
    return {"path": reference.relative_to(REPO).as_posix(), "sha256": digest(reference),
            "cases": record["cases"], "matched_cases": record["matched"],
            "whole_vsm_rejections": sum(not row["full_vsm_accepted"] for row in record["records"]),
            "scope": record["scope"], "whole_vsm_legality_proven": False,
            "decoder_correspondence_proven": False, "formal_conformance_proof": False}


def isa_bounds_experiment() -> dict:
    directory = ROOT / "evidence/isa-bounds"
    script = ROOT / "scripts/check_isa_parser_bounds.py"
    reference = directory / "reference.json"
    record = json.loads(reference.read_text())
    verify_recorded_hashes(record["tool_hashes"], "ISA boundary experiment")
    if not all(row["matches_expected"] for row in record["observations"]):
        raise ValueError("ISA boundary experiment contains an unexpected assembler result")
    if len(record["observations"]) != 3410:
        raise ValueError("ISA boundary experiment case count changed")
    observations = {row["case"]: row for row in record["observations"]}
    for entry in range(256):
        row = observations.get(f"omr_{entry}")
        expected = 1 <= entry <= 15
        if row is None or row["accepted"] != expected or not row["matches_expected"]:
            raise ValueError(f"exhaustive OMR selector evidence is incomplete at {entry}")
        row = observations.get(f"imr_selector_{entry}")
        expected = entry < 32
        if row is None or row["accepted"] != expected or not row["matches_expected"]:
            raise ValueError(f"exhaustive IMR selector evidence is incomplete at {entry}")
        for width in ("n", "l", "ll"):
            row = observations.get(f"mask_directive_{width}_{entry}")
            if row is None or row["accepted"] != expected or not row["matches_expected"]:
                raise ValueError(
                    f"exhaustive mask directive selector evidence is incomplete: {width}/{entry}"
                )
        expected_argument = 6 <= entry <= 9
        for opcode in ("hbfe", "hbfn"):
            row = observations.get(f"{opcode}_{entry}")
            if (row is None or row["accepted"] != expected_argument
                    or not row["matches_expected"]):
                raise ValueError(
                    f"exhaustive {opcode} argument evidence is incomplete at {entry}"
                )
    for row in record["observations"]:
        encoded = row.get("encoded_words", [])
        auxiliary = row.get("auxiliary_output_kinds", [])
        if len(encoded) + len(auxiliary) != (row["assembler_output_lines"] or 0):
            raise ValueError(f"missing encoded-word shape: {row['case']}")
        if any(kind not in {"d", "r"} for kind in auxiliary):
            raise ValueError(f"unexpected auxiliary assembler output: {row['case']}")
        for word in encoded:
            if (not word["binary"] or
                    word["bit_width"] != {"j": 426, "m": 82}.get(word["kind"])):
                raise ValueError(f"unexpected assembler word encoding: {row['case']}")
    return {
        "source": reference.relative_to(REPO).as_posix(),
        "sha256": digest(reference),
        "generator": script.relative_to(REPO).as_posix(),
        "generator_sha256": digest(script),
        "probes": len(record["observations"]),
        "accepted": sum(row["accepted"] for row in record["observations"]),
        "rejected": sum(not row["accepted"] for row in record["observations"]),
        "observed_encoded_word_kinds": sorted({
            (word["kind"], word["bit_width"])
            for row in record["observations"] for word in row.get("encoded_words", [])
        }),
        "findings": record["findings"],
        "scope": record["scope"],
        "formal_isa_completeness_proof": False,
    }


def opcode_arity_experiment() -> dict:
    reference = ROOT / "evidence/opcode-arity/reference.json"
    script = ROOT / "scripts/check_opcode_arity_reference.py"
    record = json.loads(reference.read_text())
    verify_recorded_hashes(record["tool_hashes"], "opcode arity experiment")
    candidates = json.loads((ROOT / "evidence/parser-gap-audit/answers.json").read_text())
    if (sorted(row["spelling"] for row in record["observations"])
            != sorted(row["spelling"] for row in candidates["opcode_candidate_results"])):
        raise ValueError("opcode arity experiment is detached from the parser candidate list")
    if record["candidate_count"] != 184 or len(record["observations"]) != 184:
        raise ValueError("opcode arity experiment must cover all 184 compiler candidates")
    if record["accepted_maximal_candidates"] != 184 or record["rejected_duplicate_overflows"] != 184:
        raise ValueError("opcode arity experiment contains unexpected assembler results")
    return {
        "source": reference.relative_to(REPO).as_posix(),
        "sha256": digest(reference),
        "generator": script.relative_to(REPO).as_posix(),
        "generator_sha256": digest(script),
        "candidates": record["candidate_count"],
        "accepted_maximal_templates": record["accepted_maximal_candidates"],
        "rejected_duplicate_overflows": record["rejected_duplicate_overflows"],
        "scope": record["scope"],
        "full_isa_completeness_proof": False,
        "limitations": record["limitations"],
    }


def answer_parser_gap_audit() -> dict:
    reference = ROOT / "evidence/parser-gap-audit/answers.json"
    record = json.loads(reference.read_text())
    if record["answer_files"] != 73:
        raise ValueError("parser-gap audit must cover all 73 checked-in answers")
    if record["opcode_candidate_source"]["candidate_count"] != 184:
        raise ValueError("parser-gap audit must cover all 184 syntax candidates")
    if any(
        not expression.get("source_count", 0) <= 3
        for row in record["opcode_candidate_results"]
        for expression in row["result"].get("expressions", [])
    ):
        raise ValueError("a parser candidate exceeds the three-source envelope")
    answer_shapes = record.get("answer_expression_shapes", [])
    if not answer_shapes or any(row["source_count"] > 3 for row in answer_shapes):
        raise ValueError("a parsed answer expression exceeds the Lean three-source envelope")
    if any(not row["destinations_nodup"] for row in answer_shapes):
        raise ValueError("a checked-in answer expression has repeated parsed destinations")
    if record["parse_errors"] or record["raw_operand_occurrences"] or record["other_opcode_occurrences"]:
        raise ValueError("checked-in answers contain parser errors or structural fallbacks")
    raw_fallbacks = record.get("raw_operand_fallback_probes", [])
    if len(raw_fallbacks) != 5:
        raise ValueError("Rust Raw operand fallback probes are missing")
    candidate_raw_probes = record.get("opcode_candidate_raw_operand_probes", [])
    expected_candidate_raw_slots = sum(
        expression["source_count"] + expression["destination_count"]
        for row in record["opcode_candidate_results"]
        for expression in row["result"].get("expressions", [])
    )
    if len(candidate_raw_probes) != expected_candidate_raw_slots:
        raise ValueError("compiler-candidate Raw operand slot audit is incomplete")
    if any(
        not probe["result"].get("parsed")
        or len(probe["result"].get("raw_operands", [])) != 1
        or probe["result"]["raw_operands"][0].get("operand") != "$qraw"
        for probe in candidate_raw_probes
    ):
        raise ValueError("compiler-candidate operand slot did not produce exactly one Raw")
    assembler_reference = json.loads(
        (ROOT / "evidence/isa-bounds/reference.json").read_text()
    )
    assembler_raw = {
        row["case"].removeprefix("raw_operand_"): row
        for row in assembler_reference["observations"]
        if row["case"].startswith("raw_operand_")
    }


    for probe in raw_fallbacks:
        assembler_case = {
            "alu_source": "alu_source",
            "alu_destination": "alu_destination",
            "zero_destination": "zero_destination",
            "matrix_read_source": "matrix_source",
            "l1bm_source": "l1bm_source",
        }[probe["case"]]
        observation = assembler_raw.get(assembler_case)
        if (observation is None or observation["source"] != probe["source"] or
                observation["accepted"] or observation["assembler_output_lines"] is not None):
            raise ValueError(f"Rust/assembler Raw fallback evidence mismatch: {probe['case']}")
    verify_recorded_hashes([*record["input_hashes"], record["scanner"], record["opcode_candidate_source"]],
                           "parser-gap audit")
    return {
        "source": reference.relative_to(REPO).as_posix(),
        "sha256": digest(reference),
        "generator": "proofs_lean/scripts/check_parser_gap_reference.py",
        "generator_sha256": digest(ROOT / "scripts/check_parser_gap_reference.py"),
        "answers": record["answer_files"],
        "syntax_candidates": len(record["opcode_candidate_results"]),
        "parsed_syntax_candidates": sum(
            row["result"]["parsed"] for row in record["opcode_candidate_results"]
        ),
        "unparsed_syntax_candidates": [
            row["spelling"] for row in record["opcode_candidate_results"]
            if not row["result"]["parsed"]
        ],
        "raw_operands_in_syntax_candidates": sum(
            len(expression["raw_operands"])
            for row in record["opcode_candidate_results"]
            for expression in row["result"].get("expressions", [])
        ),
        "raw_operand_fallback_probes": len(raw_fallbacks),
        "syntax_candidate_raw_operand_slot_probes": len(candidate_raw_probes),
        "syntax_candidate_raw_operand_slots_parsed": True,
        "syntax_candidate_raw_operand_assembler_acceptance_tested": True,
        "unique_opcode_spellings": len(record["parsed_operator_spellings"]),
        "parser_source_destination_arity": dict(sorted(Counter(
            f"{expression['class']}:src{expression['source_count']}:dst{expression['destination_count']}"
            for row in record["opcode_candidate_results"]
            for expression in row["result"].get("expressions", [])
        ).items())),
        "answer_expression_count": sum(row["occurrences"] for row in answer_shapes),
        "answer_max_source_count": max(row["source_count"] for row in answer_shapes),
        "answer_destination_lists_nodup": True,
        "answer_parser_source_arity": dict(sorted(Counter(
            f"{row['class']}:src{row['source_count']}"
            for row in answer_shapes
            for _ in range(row["occurrences"])
        ).items())),
        "raw_operand_occurrences": len(record["raw_operand_occurrences"]),
        "other_opcode_occurrences": len(record["other_opcode_occurrences"]),
        "parse_errors": len(record["parse_errors"]),
        "scope": record["scope"],
    }

def parallel_issue_boundary_experiment() -> dict:
    reference = ROOT / "evidence/isa-bounds/reference.json"
    record = json.loads(reference.read_text())
    observations = {row["case"]: row for row in record["observations"]}
    expected = {
        "mask_application_same_width": (True, 1),
        "mask_application_conflicting_width": (False, None),
        "mask_application_conflicting_entry": (False, None),
        "mask_flush_conflicting_entry": (False, None),
        "omr_cross_group_same_entry": (False, None),
        "omr_cross_group_different_entries": (False, None),
        "l1bm_forward_source": (True, 1),
        "l1bm_turnaround_forward_source": (True, 2),
        "l1bm_duplicate_lbf_write": (False, None),
        "zero_duplicate_lm0_output": (False, None),
        "zero_duplicate_nowrite_outputs": (False, None),
        "zero_nowrite_with_other_output": (False, None),
        "bar_write_lm0": (True, 1),
        "bar_write_lm1": (True, 1),
        "bar_write_and_read_other_bank": (True, 1),
        "bar_write_and_read_same_bank": (False, None),
        "bar_write_and_data_write_same_bank": (False, None),
        "l2bmdars_parallel_l2bm_exception": (False, None),
    }
    companions = ("bcast", "bcast2", "distrib", "froml1b", "reduce",
                  "reduce2", "gather", "imcast")
    for selector in range(2):
        for opcode in companions:
            expected[f"l2bmdars_{opcode}_selector{selector}"] = (False, None)
    for case, (accepted, words) in expected.items():
        row = observations.get(case)
        if row is None or (row["accepted"], row["assembler_output_lines"]) != (accepted, words):
            raise ValueError(f"unexpected assemble3 mask-issue boundary: {case}")
    return {
        "source": reference.relative_to(REPO).as_posix(),
        "sha256": digest(reference),
        "manual_sections": ["SDM 3.6.1.7", "SDM 3.6.1.9", "SDM 3.6.1.15", "SDM 3.6.1.17", "SDM 3.6.1.19", "SDM 3.6.2.1", "SDM 3.6.4", "SDM 3.6.7.10"],
        "observations": [
            {"case": case, "accepted": observations[case]["accepted"],
             "assembler_output_lines": observations[case]["assembler_output_lines"]}
            for case in expected
        ],
        "formal_rules": [
            "ProofsLean.MNCore.Issue.maskWidthsAgree",
            "ProofsLean.MNCore.Issue.maskEntriesAgree",
            "ProofsLean.MNCore.Issue.projected_mask_applications_are_parser_masks",
            "ProofsLean.MNCore.Issue.conflicting_mask_widths_rejected",
            "ProofsLean.MNCore.Issue.conflicting_mask_entries_rejected",
            "ProofsLean.MNCore.Issue.duplicate_mask_register_writes_rejected",
            "ProofsLean.MNCore.Issue.lbfWritesUnique",
            "ProofsLean.MNCore.Issue.projected_lbf_writes_match_transfer_sources",
            "ProofsLean.MNCore.Issue.duplicate_lbf_writes_rejected",
            "ProofsLean.MNCore.Issue.duplicate_memory_destination_bank_is_illegal",
            "ProofsLean.MNCore.Issue.base_address_write_conflicts_with_same_bank_read",
            "ProofsLean.MNCore.Issue.projected_bar_writes_are_bar_destinations",
            "ProofsLean.MNCore.Issue.nowrite_with_other_destination_is_illegal",
            "ProofsLean.MNCore.Issue.projected_nowrite_output_validity",
            "ProofsLean.MNCore.Issue.parsed_duplicate_nowrite_output_rejected",
        ],
        "limitations": "These probes cover mask agreement, OMR, LBF and BAR writes, duplicate PE-memory destinations, and `$nowrite` exclusivity; they do not establish complete parser, assembler, or hazard legality correspondence.",
    }


def raw_candidate_assembler_experiment() -> dict:
    reference = ROOT / "evidence/raw-candidate-assembler/reference.json"
    record = json.loads(reference.read_text())
    parser_audit = ROOT / "evidence/parser-gap-audit/answers.json"
    parser_record = json.loads(parser_audit.read_text())
    expected = {
        (probe["spelling"], probe["operand_token_index"])
        for probe in parser_record["opcode_candidate_raw_operand_probes"]
    }
    observed = {
        (row["spelling"], row["operand_token_index"])
        for row in record["observations"]
    }
    if len(expected) != 1470 or len(observed) != len(record["observations"]) or observed != expected:
        raise ValueError("Raw-candidate assembler experiment does not cover parser probe slots")
    verify_recorded_hashes(record["tool_hashes"], "Raw-candidate assembler experiment")
    if record["accepted_count"] + record["rejected_count"] != len(expected):
        raise ValueError("Raw-candidate assembler outcome counts are inconsistent")
    if (
        record["accepted_count"] != sum(row["accepted"] for row in record["observations"])
        or record["rejected_count"] != sum(not row["accepted"] for row in record["observations"])
        or record["probe_count"] != len(expected)
    ):
        raise ValueError("Raw-candidate assembler outcome totals do not match observations")
    return {
        "source": reference.relative_to(REPO).as_posix(),
        "sha256": digest(reference),
        "generator": "proofs_lean/scripts/check_raw_candidate_assembler_reference.py",
        "generator_sha256": digest(ROOT / "scripts/check_raw_candidate_assembler_reference.py"),
        "probes": len(expected),
        "accepted": record["accepted_count"],
        "rejected": record["rejected_count"],
        "scope": record["scope"],
        "limitations": record["limitations"],
    }


def coverage_catalog() -> dict:
    # The compiler-generated spelling candidates are taken from the stored
    # parser-gap evidence (scanned by scripts/check_parser_gap_reference.py),
    # so the catalog does not read files outside proofs_lean.
    candidates = json.loads((ROOT / "evidence/parser-gap-audit/answers.json").read_text())
    spellings = sorted({row["spelling"] for row in candidates["opcode_candidate_results"]})
    areas = [
        "instruction_encoding_and_all_legal_operands", "parallel_issue_and_memory_port_legality",
        "integer_16_32_64_and_signedness", "floating_16_32_64_rounding_and_special_values",
        "block_floating_conversion_and_mantissa_width", "wide_access_and_lsb_passthrough",
        "immediates_fixed_operands_and_zero", "masks_flush_and_mask_directives",
        "forwarding_lifetime_and_latency", "t_indirect_madpe_and_address_mapping",
        "matrix_registers_and_matrix_operations", "pe_rotations_and_coordinate_operands",
        "l1bm_transfers_turnaround_and_reductions", "l2bm_transfers_and_reductions",
        "mv_dram_pdm_all_transfer_and_reduction_modes", "dar_tags_wait_and_completion",
        "initial_state_and_zero_memory", "scoring_and_zero_cost_directive_normalization",
        "reference_binary_conformance",
    ]
    fragment_source = ROOT / "ProofsLean/IntegerALU.lean"
    untyped_source = ROOT / "ProofsLean/UntypedALU.lean"
    memory_source = ROOT / "ProofsLean/PEMemory.lean"
    masked_memory_source = ROOT / "ProofsLean/MaskedPEMemory.lean"
    address_properties = ROOT / "ProofsLean/AddressProperties.lean"
    mask_source = ROOT / "ProofsLean/Masks.lean"
    forwarding_source = ROOT / "ProofsLean/Forwarding.lean"
    encoded_forwarding = ROOT / "ProofsLean/EncodedForwarding.lean"
    issue_source = ROOT / "ProofsLean/Issue.lean"
    parsed_integer_source = ROOT / "ProofsLean/ParsedIntegerStep.lean"
    return {
        "schema_version": 1,
        "isa_exhaustiveness_proven": False,
        "full_semantics_implemented": False,
        "compiler_syntax_source": "proofs_lean/evidence/parser-gap-audit/answers.json",
        "inventory_scope": "Compiler-generated ALU/MAU spelling candidates plus separately scoped source-derived records; not an authoritative complete ISA or legality model.",
        "selected_parser_boundary_experiment": isa_bounds_experiment(),
        "phase_2_resolution": {
            "legal_policy": "Successful source normalization defines the candidate domain; operational issue/hazard/disabled-unit errors are step failures.",
            "normalized_candidate_theorem": "ProofsLean.MNCore.normalizedExecutableLine_legal",
            "step_issue_failure": {
                "checker": "ProofsLean.MNCore.Issue.checkParsedTopLine",
                "failure_theorem": "ProofsLean.MNCore.partialMachine_issue_failure",
                "accepted_transition": "unknown pending integrated value semantics",
            },
            "remaining": [
                "Implement PE/block hazard and disabled-forwarding failures in step.",
                "Prove universal source-parser/assembler correspondence into fixed-width encoded words.",
                "Connect encoded words to transition semantics and seal MNCore.machine.",
            ],
        },
        "phase_3_state_footprint": {
            "state_source": "ProofsLean/MachineState.lean",
            "state_type": "ProofsLean.MNCore.State",
            "footprint_source": "ProofsLean/Footprint.lean",
            "footprint_function": "ProofsLean.MNCore.instructionLineFootprint",
            "coverage": "All executable normalized line constructors and all parsed PE opcodes, plus MV and nop rows.",
            "proved": [
                "ProofsLean.MNCore.ParsedExpr.source_in_footprint",
                "ProofsLean.MNCore.ParsedExpr.destination_in_read_footprint",
                "ProofsLean.MNCore.ParsedExpr.destination_in_write_footprint",
                "ProofsLean.MNCore.InstructionLine.has_hazard_clock_write",
                "ProofsLean.MNCore.commitOperandWrites_frame",
            ],
            "initialization_policy": "unspecified_pending_judge_evidence",
            "connected_to_machine_step": False,
            "partial_pe_step": {
                "source": "ProofsLean/PEMachine.lean",
                "scope": "one PE, four integer-register cycles; MV, forwarding, and hazards remain unknown",
                "issue_failure_theorem": "ProofsLean.MNCore.PEMemory.executeParsedPEInstructionLine_issue_failure",
            },
            "limitation": "Footprints are syntactic read/write candidates. The generic store frame lemma is not yet a frame theorem for an integrated instruction transition.",
        },
        "opcode_destination_arity_experiment": opcode_arity_experiment(),
        "answer_parser_gap_audit": answer_parser_gap_audit(),
        "raw_candidate_assembler_experiment": raw_candidate_assembler_experiment(),
        "parallel_issue_boundary_experiment": parallel_issue_boundary_experiment(),
        "datapath_fragments": [{
            "source": fragment_source.relative_to(REPO).as_posix(), "sha256": digest(fragment_source),
            "implemented": "16/32/64-bit inc/dec/add/sub/not/lnot/and/or/xor/integer max/min/passa/lsl/lsr/bsl/bsr/packbit; lane packing, replicated flags and LSB bypass",
            "scope": "Already-read and already-reduced buses only; not VSM instruction execution or legality",
            "missing": "Operand decoding/access/reduction, masks, timing/forwarding, parallel issue, all other ISA operations",
            "reference_experiment": datapath_experiment("integer-alu", 0),
        }, {
            "source": untyped_source.relative_to(REPO).as_posix(), "sha256": digest(untyped_source),
            "implemented": "zero and 32-bit imm/immu; explicit manualReading/referenceBinary profiles for msl/msr",
            "scope": "Already-read buses of four PEs in one MAB; unqualified rotation semantics remain unknown",
            "missing": "Operand access, masks, timing, parallel issue, resolution of rotation LSB discrepancy",
            "reference_experiment": datapath_experiment("untyped-alu", 1),
        }, {
            "source": memory_source.relative_to(REPO).as_posix(), "sha256": digest(memory_source),
            "properties_source": address_properties.relative_to(REPO).as_posix(), "properties_sha256": digest(address_properties),
            "implemented": "LM0/LM1/GRF0/GRF1/T capacities, address schedules, BAR/T/madpe offset arithmetic, alignment/wrap, raw reads and unmasked writes",
            "scope": "Combinational memory primitives; writes are instantaneous and cannot establish instruction scheduling correctness",
            "missing": "Complete operand decoding/legality, masks, precision conversion, read/write timing, forwarding, parallel-port checks and universal reference conformance",
            "reference_experiment": datapath_experiment("pe-memory", 1),
            "additional_reference_experiments": [datapath_experiment("dynamic-address", 1)],
        }, {
            "source": masked_memory_source.relative_to(REPO).as_posix(),
            "sha256": digest(masked_memory_source),
            "implemented": "Per-word PE-memory mask application for ll and half-word modes; all-ones equivalence and masked write readback proofs",
            "scope": "Immediate memory primitive with caller-supplied flags and selector width; not connected to a complete instruction step",
            "missing": "Directive resolution for memory targets, mask-state timing, hazards, parallel ports and universal reference conformance",
            "source_basis": [{"source": "simulator/core/src/machine.rs"}],
        }, {
            "source": mask_source.relative_to(REPO).as_posix(), "sha256": digest(mask_source),
            "implemented": "Fixed/variable mask entries, per-half/word write merging, zero flush, flag preservation, mask-register AND writes, single-line cancellation of multiline selection",
            "scope": "Pure mask and register primitives; full-width GRF reference experiments only; no full instruction model",
            "missing": "All masked destinations and width combinations, complete syntax/legality, poisoned values, timing and parallel-issue integration",
            "reference_experiment": datapath_experiment("masks", 1),
        }, {
            "source": forwarding_source.relative_to(REPO).as_posix(), "sha256": digest(forwarding_source),
            "implemented": "Four forwarding slots per cycle, nop/noforward preservation, absent producer poison, deferred consumption, unknown distinct from known invalid values",
            "scope": "Known whole-step producer summaries and whole-value poison only; not a VSM interpreter or complete numeric-error model",
            "missing": "All initial state/encoding rules, exact memory timing, per-lane numerical poison and full instruction integration",
            "reference_experiment": datapath_experiment("forwarding", 0, allow_unknown=True),
        }, {
            "source": encoded_forwarding.relative_to(REPO).as_posix(), "sha256": digest(encoded_forwarding),
            "implemented": "Explicit encoded-stream LBF retention/replacement profile; nop/noforward preservation",
            "scope": "Assembler-generated 426-bit fragments only; does not change unknown VSM cases",
            "missing": "Formal decoding/encoding correspondence and whole VSM legality",
            "reference_experiment": encoded_lbf_experiment(),
        }, {
            "source": issue_source.relative_to(REPO).as_posix(), "sha256": digest(issue_source),
            "implemented": "Full structural PE Op/Operand payload mirror, issue projection, abstract PE-line rules, and a partial parsed-op to integer-ALU bridge for supported L/I/S integer operations and packbit",
            "scope": "The Rust enum inventory is checked against Lean constructors. A separate partial executor covers supported integer ALU/zero/immediate expressions with direct PE-memory destinations, masks/flush and ordered multiple destinations; this is not full ISA semantics",
            "source_basis": [{
                "source": "simulator/core/src/vsm.rs",
            }, {
                "source": "simulator/core/src/issue.rs",
            }, {
                "source": parsed_integer_source.relative_to(REPO).as_posix(),
                "sha256": digest(parsed_integer_source),
            }],
            "missing": "VSM parser correspondence, non-PE and matrix destinations, floating/MAU/L1/L2/MV execution, all assembler legality checks outside issue.rs, hardware correspondence and integration with the total instruction transition",
            "reference_experiment": None,
        }],
        "unresolved_semantic_discrepancies": [rotation_discrepancy()],
        "corrected_model_errors": [mask_model_correction()],
        "forwarding_findings": forwarding_findings(),
        "syntax_candidates": [{"spelling": name, "formal_step_semantics": "unimplemented"} for name in spellings],
        "obligations": [{"area": area, "status": "partial_whole_machine_transition"
            if area in ("matrix_registers_and_matrix_operations",
                "mv_dram_pdm_all_transfer_and_reduction_modes",
                "dar_tags_wait_and_completion") else
            "partial_datapath_only" if area in (
            "integer_16_32_64_and_signedness", "parallel_issue_and_memory_port_legality", "wide_access_and_lsb_passthrough",
            "immediates_fixed_operands_and_zero", "pe_rotations_and_coordinate_operands",
            "t_indirect_madpe_and_address_mapping", "masks_flush_and_mask_directives",
            "floating_16_32_64_rounding_and_special_values",
            "block_floating_conversion_and_mantissa_width",
            "forwarding_lifetime_and_latency", "l1bm_transfers_turnaround_and_reductions",
            "l2bm_transfers_and_reductions",
            "initial_state_and_zero_memory", "scoring_and_zero_cost_directive_normalization") else "unimplemented"} for area in areas],
    }


def render(value: dict) -> str:
    return json.dumps(value, ensure_ascii=False, indent=2) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = ROOT / "coverage.json"
    text = render(coverage_catalog())
    if args.check:
        if not path.exists() or path.read_text() != text:
            raise SystemExit("stale or fabricated coverage.json; run proofs_lean/scripts/catalog.py")
    else:
        path.write_text(text)
    print("coverage.json: semantic model coverage and finite reference evidence are consistent.")


if __name__ == "__main__":
    main()
