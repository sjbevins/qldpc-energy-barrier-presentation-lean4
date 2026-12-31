#!/usr/bin/env python3
"""Pre-build Lean module-header, Challenge, comparator.json, and formalization.yaml checks.

The Lean module-header and line-cap scanner mirrors
PalomarRegistry/PalomarTemplate's `scripts/check-lean-sources.py`
(following PalomarSubmission/scripts/source_requirements.py).
"""

from __future__ import annotations

import json
import os
import re
import sys
from pathlib import Path

COMMENT_MARKER = re.compile(r"/-|-/")
ID_LETTER_LIKE = (
    r"\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2"
    r"\u03a4-\u03a9"
    r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
ID_FIRST = rf"A-Za-z_{ID_LETTER_LIKE}"
ID_REST = rf"{ID_FIRST}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
IDENTIFIER_CONTINUATION = re.compile(rf"[{ID_REST}]|\.[{ID_FIRST}\u00ab]")

CHALLENGE_SOFT_LINES = 300
CHALLENGE_SOFT_BYTES = 32 * 1024
CHALLENGE_HARD_LINES = 1_000
CHALLENGE_HARD_BYTES = 100 * 1024
PER_FILE_HARD_LINES = 10_000
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
ALLOWED_COMPARATOR_KEYS = {
    "challenge_module",
    "solution_module",
    "theorem_names",
    "definition_names",
    "permitted_axioms",
    "enable_nanoda",
}
ALLOWED_SOURCE_RELS = {
    "formalizes",
    "adapts",
    "independently-proves",
    "background",
    "other",
}
SUBSTANTIVE_RELS = {"formalizes", "adapts", "independently-proves"}
TEMPLATE_SENTINEL = re.compile(r"^TEMPLATE(?::|\Z)")


def has_module_header(text: str) -> bool:
    """Recognize the initial `module` marker without confusing comments for headers."""
    index = 0
    while index < len(text):
        if text[index] in " \r\n":
            index += 1
        elif text.startswith("--", index):
            end = text.find("\n", index + 2)
            index = len(text) if end < 0 else end + 1
        elif text.startswith("/-", index) and not text.startswith(("/--", "/-!"), index):
            index += 3
            depth = 1
            while depth:
                marker = COMMENT_MARKER.search(text, index)
                if marker is None:
                    break
                depth += 1 if marker.group() == "/-" else -1
                index = marker.end()
            if depth:
                return False
        else:
            return (
                text.startswith("module", index)
                and IDENTIFIER_CONTINUATION.match(text, index + 6) is None
            )
    return False


def physical_lines(text: str) -> int:
    """Count LF/CRLF physical lines; final LF adds no empty line."""
    return text.count("\n") + int(bool(text) and not text.endswith("\n"))


def lean_source_files(root: Path) -> list[Path]:
    """Collect all regular or symlink `.lean` files outside `.git` and `.lake`."""
    files: list[Path] = []
    for directory, subdirectories, names in os.walk(root, followlinks=False):
        subdirectories[:] = sorted(
            name
            for name in subdirectories
            if name not in {".git", ".lake"} and not (Path(directory) / name).is_symlink()
        )
        for name in sorted(names):
            path = Path(directory) / name
            if name.endswith(".lean") and (path.is_symlink() or path.is_file()):
                files.append(path)
    return files


def check_challenge(root: Path) -> list[str]:
    errors: list[str] = []
    chal = root / "Challenge.lean"
    if not chal.is_file() or chal.is_symlink():
        return ["Challenge.lean: missing or not a regular file"]
    raw = chal.read_bytes()
    text = raw.decode("utf-8")
    nlines = physical_lines(text)
    if nlines > CHALLENGE_HARD_LINES:
        errors.append(f"Challenge.lean: {nlines} lines exceeds hard cap {CHALLENGE_HARD_LINES}")
    elif nlines > CHALLENGE_SOFT_LINES:
        errors.append(
            f"Challenge.lean: {nlines} lines exceeds soft audit threshold {CHALLENGE_SOFT_LINES}"
        )
    if len(raw) > CHALLENGE_HARD_BYTES:
        errors.append(f"Challenge.lean: {len(raw)} bytes exceeds hard cap {CHALLENGE_HARD_BYTES}")
    elif len(raw) > CHALLENGE_SOFT_BYTES:
        errors.append(
            f"Challenge.lean: {len(raw)} bytes exceeds soft audit threshold {CHALLENGE_SOFT_BYTES}"
        )
    imports = re.findall(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.']+)\s*$", text, flags=re.M)
    bad_imports = [imp for imp in imports if not imp.startswith("Mathlib.")]
    if bad_imports:
        errors.append(f"Challenge.lean: non-Mathlib imports disallowed: {bad_imports}")
    if not imports:
        errors.append("Challenge.lean: expected Mathlib imports, found none")
    return errors


def check_comparator(root: Path) -> list[str]:
    errors: list[str] = []
    cfg_path = root / "comparator.json"
    if not cfg_path.is_file() or cfg_path.is_symlink():
        return ["comparator.json: missing or not a regular file"]
    try:
        cfg = json.loads(cfg_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        return [f"comparator.json: invalid JSON: {exc}"]
    if not isinstance(cfg, dict):
        return ["comparator.json: must contain a single JSON object"]
    if "external_kernels" in cfg:
        errors.append("comparator.json: external_kernels is disallowed in checked-in configs")
    extra = set(cfg) - ALLOWED_COMPARATOR_KEYS
    if extra:
        errors.append(f"comparator.json: unexpected keys: {sorted(extra)}")
    for req in ("challenge_module", "solution_module", "theorem_names", "permitted_axioms"):
        if req not in cfg:
            errors.append(f"comparator.json: missing required key {req!r}")
    thms = cfg.get("theorem_names")
    if not isinstance(thms, list) or not thms or not all(isinstance(t, str) and t for t in thms):
        errors.append("comparator.json: theorem_names must be a nonempty array of nonempty strings")
    defs = cfg.get("definition_names", [])
    if not isinstance(defs, list) or not all(isinstance(d, str) and d for d in defs):
        errors.append("comparator.json: definition_names must be an array of nonempty strings")
    axioms = cfg.get("permitted_axioms")
    if (
        not isinstance(axioms, list)
        or not all(isinstance(a, str) for a in axioms)
        or not set(axioms).issubset(ALLOWED_AXIOMS)
    ):
        errors.append(f"comparator.json: permitted_axioms must be a subset of {sorted(ALLOWED_AXIOMS)}")
    return errors


def find_template_values(obj: object, path: str = "$") -> list[str]:
    if isinstance(obj, dict):
        hits: list[str] = []
        for k, v in obj.items():
            hits.extend(find_template_values(v, f"{path}.{k}"))
        return hits
    if isinstance(obj, list):
        hits = []
        for i, v in enumerate(obj):
            hits.extend(find_template_values(v, f"{path}[{i}]"))
        return hits
    if isinstance(obj, str) and TEMPLATE_SENTINEL.match(obj.lstrip()):
        return [path]
    return []


def check_formalization_yaml(root: Path) -> list[str]:
    yaml_path = root / "formalization.yaml"
    if not yaml_path.is_file() or yaml_path.is_symlink():
        return ["formalization.yaml: missing or not a regular file"]
    raw = yaml_path.read_bytes()
    if len(raw) > 256 * 1024:
        return [f"formalization.yaml: {len(raw)} bytes exceeds 256 KiB cap"]
    text = raw.decode("utf-8")
    try:
        import yaml  # type: ignore
    except ImportError:
        print("INFO: PyYAML not installed; skipping structural formalization.yaml parse.")
        return []

    class UniqueKeyLoader(yaml.SafeLoader):
        pass

    def construct_mapping(loader: yaml.SafeLoader, node: yaml.MappingNode, deep: bool = False):
        loader.flatten_mapping(node)
        mapping = {}
        for key_node, value_node in node.value:
            key = loader.construct_object(key_node, deep=deep)
            if key in mapping:
                raise yaml.constructor.ConstructorError(
                    "while constructing a mapping",
                    node.start_mark,
                    f"duplicate key {key!r}",
                    key_node.start_mark,
                )
            mapping[key] = loader.construct_object(value_node, deep=deep)
        return mapping

    UniqueKeyLoader.add_constructor(
        yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, construct_mapping
    )
    errors: list[str] = []
    if re.search(r"^\s*<<\s*:", text, flags=re.M):
        errors.append("formalization.yaml: YAML merge keys (<<) are disallowed")
    try:
        doc = yaml.load(text, Loader=UniqueKeyLoader)
    except Exception as exc:  # noqa: BLE001
        return [f"formalization.yaml: YAML parse error: {exc}"]
    if not isinstance(doc, dict):
        return ["formalization.yaml: top-level value must be a mapping"]
    if doc.get("version") != "v0.4":
        errors.append(f"formalization.yaml: version must be 'v0.4', got {doc.get('version')!r}")
    tpl_hits = find_template_values(doc)
    if tpl_hits:
        errors.append(f"formalization.yaml: TEMPLATE placeholders remain: {tpl_hits}")

    proj = doc.get("project") if isinstance(doc.get("project"), dict) else {}
    if not isinstance(proj.get("name"), str) or not (1 <= len(proj["name"].strip()) <= 300):
        errors.append("formalization.yaml: project.name must be 1..300 chars")
    desc = proj.get("description")
    if not isinstance(desc, str) or not (1 <= len(desc.strip()) <= 10_000):
        errors.append("formalization.yaml: project.description must be 1..10000 chars")
    if proj.get("license") != "Apache-2.0":
        errors.append(f"formalization.yaml: project.license must be 'Apache-2.0', got {proj.get('license')!r}")
    for field in ("authors", "responsible_maintainers"):
        vals = proj.get(field)
        if not isinstance(vals, list) or not vals or not all(isinstance(x, str) and x.strip() for x in vals):
            errors.append(f"formalization.yaml: project.{field} must be a nonempty list of strings")

    cls = doc.get("classification") if isinstance(doc.get("classification"), dict) else {}
    arxiv_codes = cls.get("arxiv")
    if not isinstance(arxiv_codes, list) or not (1 <= len(arxiv_codes) <= 8):
        errors.append("formalization.yaml: classification.arxiv must have 1..8 entries")
    msc_codes = cls.get("msc2020", [])
    if not isinstance(msc_codes, list) or len(msc_codes) > 8:
        errors.append("formalization.yaml: classification.msc2020 must have 0..8 entries")

    sources = doc.get("sources")
    if not isinstance(sources, list) or not sources:
        errors.append("formalization.yaml: sources must be a nonempty list")
    else:
        orig_entries = []
        sub_entries = []
        for idx, src in enumerate(sources):
            if not isinstance(src, dict):
                errors.append(f"formalization.yaml: sources[{idx}] must be a mapping")
                continue
            rel = src.get("relationship")
            title = src.get("title")
            if not isinstance(title, str) or not title.strip():
                errors.append(f"formalization.yaml: sources[{idx}].title must be nonempty")
            if rel not in ALLOWED_SOURCE_RELS:
                errors.append(f"formalization.yaml: sources[{idx}].relationship invalid: {rel!r}")
            if src.get("type") == "original-proof":
                orig_entries.append((idx, rel))
            if rel in SUBSTANTIVE_RELS:
                sub_entries.append((idx, rel))
        if orig_entries:
            if any(rel != "other" for _, rel in orig_entries) or sub_entries:
                errors.append(
                    "formalization.yaml: original-proof mode requires relationship 'other' on "
                    "original-proof entries and only 'background'/'other' on all other sources"
                )
        elif not sub_entries:
            errors.append(
                "formalization.yaml: source-based mode requires at least one formalizes/"
                "adapts/independently-proves source"
            )

    status = doc.get("status") if isinstance(doc.get("status"), dict) else {}
    for cnt_key in ("sorry_count", "sorry_in_definitions"):
        val = status.get(cnt_key)
        if type(val) is not int or val != 0:
            errors.append(f"formalization.yaml: status.{cnt_key} must be unquoted integer 0, got {val!r}")

    auto = doc.get("automation") if isinstance(doc.get("automation"), dict) else {}
    methods = auto.get("methods")
    if not isinstance(methods, list) or not methods or not all(
        isinstance(m, dict) and isinstance(m.get("method"), str) and m["method"].strip()
        for m in methods
    ):
        errors.append("formalization.yaml: automation.methods must be nonempty with nonempty method")

    rev = doc.get("review") if isinstance(doc.get("review"), dict) else {}
    if not isinstance(rev.get("status"), str) or not rev["status"].strip():
        errors.append("formalization.yaml: review.status must be a nonempty string")
    return errors


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    errors: list[str] = []
    files = lean_source_files(root)
    for path in files:
        relative = path.relative_to(root).as_posix()
        if path.is_symlink():
            errors.append(f"{relative}: must be a regular Lean file, not a symbolic link")
            continue
        try:
            text = path.read_bytes().decode("utf-8")
        except UnicodeDecodeError:
            errors.append(f"{relative}: source is not valid UTF-8")
            continue
        if path.name != "lakefile.lean" and not has_module_header(text):
            errors.append(f"{relative}: must use the module header keyword")
        nlines = physical_lines(text)
        if nlines > PER_FILE_HARD_LINES:
            errors.append(f"{relative}: {nlines} lines exceeds {PER_FILE_HARD_LINES}")

    errors.extend(check_challenge(root))
    errors.extend(check_comparator(root))
    errors.extend(check_formalization_yaml(root))

    if errors:
        for err in errors:
            print(f"FAIL: {err}", file=sys.stderr)
        return 1

    chal_text = (root / "Challenge.lean").read_text(encoding="utf-8")
    chal_bytes = (root / "Challenge.lean").stat().st_size
    print(
        f"PASS: {len(files)} Lean files pass module-header & line-cap checks; "
        f"Challenge.lean is {physical_lines(chal_text)} lines ({chal_bytes} bytes, Mathlib-only); "
        f"comparator.json & formalization.yaml valid."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
