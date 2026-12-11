#!/usr/bin/env python3
"""Generate the declaration table for a CRIS Rocq-to-Lean sync.

The report is deliberately source based.  It compares named Rocq vernacular
declarations at two commits and joins them to Lean's ``@[rocq_alias ...]``
annotations.  It does not claim semantic equivalence: changed rows remain
pending until their Lean implementation has been audited and checked.
"""

from __future__ import annotations

import argparse
import collections
import dataclasses
import re
import subprocess
from pathlib import Path


ROCQ_ROOTS = ("itreeS", "theories", "library")

DECL_KEYWORDS = (
    r"Canonical\s+Structure|Canonical|Definition|Lemma|Theorem|Instance|Class|Record|"
    r"Structure|Inductive|CoInductive|Fixpoint|CoFixpoint|Variant|Corollary|"
    r"Proposition|Fact|Remark|Example|Let|Axiom|Conjecture"
)
DECL_RE = re.compile(
    rf"^\s*(?P<prefix>(?:(?:Global|Local|Program|Polymorphic|Monomorphic|"
    rf"#\[[^]]+\])\s+)*)"
    rf"(?P<kind>{DECL_KEYWORDS})\s+(?P<name>(?:[^\W\d]|_)[\w']*)",
)
MODULE_RE = re.compile(
    r"^\s*Module\s+(?:(?P<type>Type)\s+)?(?:(?:Import|Export)\s+)?"
    r"(?P<name>[A-Za-z_][\w']*)(?:\s*(?:<:|:)\s*[A-Za-z_][\w'.]*)?"
)
SECTION_RE = re.compile(r"^\s*Section(?:\s+(?P<name>[A-Za-z_][\w']*))?\s*\.")
END_RE = re.compile(r"^\s*End\s+(?P<name>[A-Za-z_][\w']*)\s*\.")

LEAN_ALIAS_RE = re.compile(r"\brocq_alias\s+(?P<name>«[^»]+»|[A-Za-z_][\w'.]*)")
LEAN_IGNORE_RE = re.compile(
    r'^\s*#rocq_ignore\s+(?P<name>[A-Za-z_][\w\'.]*)'
    r'(?:\s+"(?P<reason>[^"]*)")?'
)
LEAN_DECL_RE = re.compile(
    r"^\s*(?:@\[[^]]*\]\s*)*"
    r"(?:(?:protected|private|public|noncomputable|unsafe|partial|meta|local|"
    r"scoped)\s+)*(?P<kind>def|abbrev|opaque|theorem|lemma|axiom|instance|"
    r"class|structure|inductive|coinductive)\s+"
    r"(?:(?:\([^)]*\)|\[[^]]*\])\s+)*"
    r"(?P<name>«[^»]+»|(?:[^\W\d]|_)[\w'.]*)"
)
LEAN_ANON_INSTANCE_RE = re.compile(
    r"^\s*(?:@\[[^]]*\]\s*)*"
    r"(?:(?:protected|private|public|noncomputable|unsafe|partial|meta|local|"
    r"scoped)\s+)*instance\s+"
    r"(?:(?:\([^)]*\)|\[[^]]*\])\s+)*(?=[:{\[])"
)
LEAN_NAMESPACE_RE = re.compile(r"^\s*namespace\s+(?P<name>[A-Za-z_][\w'.]*)")
LEAN_SECTION_RE = re.compile(r"^\s*section(?:\s+(?P<name>[A-Za-z_][\w']*))?\s*$")
LEAN_END_RE = re.compile(r"^\s*end(?:\s+(?P<name>[A-Za-z_][\w'.]*))?\s*$")


@dataclasses.dataclass(frozen=True)
class RocqDecl:
    path: str
    name: str
    kind: str
    line: int
    prefix: str
    header: str
    block: str
    opacity: str


@dataclasses.dataclass(frozen=True)
class LeanDecl:
    path: str
    alias: str
    name: str
    kind: str
    line: int
    attrs: str


@dataclasses.dataclass
class AuditRow:
    rocq_path: str
    rocq_name: str
    kind: str
    change: str
    lean_path: str
    lean_name: str
    opacity: str
    status: str
    notes: str
    sort_line: int


def run_git(repo: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", *args], cwd=repo, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, check=False,
    )
    if proc.returncode:
        raise RuntimeError(proc.stderr.strip() or "git command failed")
    return proc.stdout


def strip_rocq_comments(text: str) -> str:
    """Remove nested comments while preserving newlines and source line numbers."""
    out: list[str] = []
    depth = 0
    i = 0
    while i < len(text):
        pair = text[i : i + 2]
        if pair == "(*":
            depth += 1
            out.extend("  ")
            i += 2
        elif pair == "*)" and depth:
            depth -= 1
            out.extend("  ")
            i += 2
        else:
            ch = text[i]
            out.append(ch if depth == 0 or ch == "\n" else " ")
            i += 1
    return "".join(out)


def normalized(text: str) -> str:
    return re.sub(r"\s+", "", text)


def declaration_header(block: str) -> str:
    lines: list[str] = []
    for line in block.splitlines():
        lines.append(line)
        if re.search(r"\.\s*$", line):
            break
    return "\n".join(lines)


def opaque_names(text: str) -> set[str]:
    clean = strip_rocq_comments(text)
    result: set[str] = set()
    for match in re.finditer(r"(?m)^\s*(?:Global\s+)?Opaque\s+([^.]*)\.", clean):
        result.update(re.findall(r"[A-Za-z_][\w']*", match.group(1)))
    return result


def declaration_opacity(kind: str, name: str, block: str, opaques: set[str]) -> str:
    if kind in {"Axiom", "Conjecture"}:
        return "axiom"
    if re.search(r"\bAdmitted\s*\.", block):
        return "admitted"
    if name.rsplit(".", 1)[-1] in opaques:
        return "opaque-definition"
    if re.search(r"\bDefined\s*\.", block):
        return "transparent"
    if re.search(r"\bQed\s*\.", block):
        return "opaque"
    if kind in {
        "Lemma", "Theorem", "Corollary", "Proposition", "Fact", "Remark", "Example"
    }:
        return "opaque"
    return "transparent"


def parse_rocq(text: str, path: str) -> list[RocqDecl]:
    clean = strip_rocq_comments(text)
    lines = clean.splitlines()
    scopes: list[tuple[str, str, bool]] = []
    starts: list[tuple[int, str, str, str]] = []

    def skipping_module_type() -> bool:
        return any(kind == "module" and skip for kind, _, skip in scopes)

    for index, line in enumerate(lines):
        # Rocq commonly puts multiple structural commands on one physical line,
        # for example ``Module ModTr. Section MID.`` and
        # ``End MID. End ModTr.``.  Process every complete sentence so the
        # declaration names below reflect the actual module nesting.
        scope_command = False
        for sentence in re.split(r"(?<=\.)\s*", line.strip()):
            if not sentence:
                continue
            if match := END_RE.fullmatch(sentence):
                scope_command = True
                end_name = match.group("name")
                for pos in range(len(scopes) - 1, -1, -1):
                    if scopes[pos][1] == end_name:
                        del scopes[pos:]
                        break
                continue

            if match := MODULE_RE.fullmatch(sentence.rstrip(".").rstrip()):
                scope_command = True
                # Module aliases have no body and therefore no matching End.
                if ":=" not in sentence:
                    scopes.append(
                        ("module", match.group("name"), bool(match.group("type")))
                    )
                continue

            if match := SECTION_RE.fullmatch(sentence):
                scope_command = True
                scopes.append(("section", match.group("name") or "<anonymous>", False))
                continue

        if scope_command:
            continue

        if skipping_module_type():
            continue

        if match := DECL_RE.match(line):
            modules = [name for kind, name, _ in scopes if kind == "module"]
            ident = match.group("name")
            name = ".".join([*modules, ident]) if modules else ident
            starts.append((index, name, match.group("kind"), match.group("prefix").strip()))

    opaques = opaque_names(text)
    declarations: list[RocqDecl] = []
    for pos, (start, name, kind, prefix) in enumerate(starts):
        end = starts[pos + 1][0] if pos + 1 < len(starts) else len(lines)
        block = "\n".join(lines[start:end]).strip()
        declarations.append(
            RocqDecl(
                path=path,
                name=name,
                kind=kind.replace("Canonical Structure", "Structure").replace(
                    "Canonical", "Definition"
                ),
                line=start + 1,
                prefix=prefix,
                header=declaration_header(block),
                block=block,
                opacity=declaration_opacity(kind, name, block, opaques),
            )
        )
    return declarations


def rocq_sources(repo: Path, revision: str) -> dict[str, str]:
    listing = run_git(repo, "ls-tree", "-r", "--name-only", revision, "--", *ROCQ_ROOTS)
    paths = [path for path in listing.splitlines() if path.endswith(".v")]
    return {path: run_git(repo, "show", f"{revision}:{path}") for path in paths}


def all_rocq_declarations(repo: Path, revision: str) -> list[RocqDecl]:
    result: list[RocqDecl] = []
    for path, text in sorted(rocq_sources(repo, revision).items()):
        result.extend(parse_rocq(text, path))
    return result


def unquote_name(name: str) -> str:
    return name[1:-1] if name.startswith("«") and name.endswith("»") else name


def parse_lean_file(
    path: Path, root: Path
) -> tuple[list[LeanDecl], list[LeanDecl], dict[str, str]]:
    text = path.read_text(errors="replace")
    aliases: list[LeanDecl] = []
    source_decls: list[LeanDecl] = []
    ignores: dict[str, str] = {}
    scopes: list[tuple[str, str]] = []
    pending: list[str] = []
    pending_attrs: list[str] = []

    for line_no, line in enumerate(text.splitlines(), 1):
        if match := LEAN_IGNORE_RE.match(line):
            ignores[match.group("name")] = match.group("reason") or "explicit #rocq_ignore"

        # CRIS namespaces aliases that also occur in upstream Iris.
        found = [
            unquote_name(match.group("name")).removeprefix("cris.")
            for match in LEAN_ALIAS_RE.finditer(line)
        ]
        if found:
            pending.extend(found)
            pending_attrs.append(line.strip())

        if match := LEAN_NAMESPACE_RE.match(line):
            scopes.append(("namespace", match.group("name")))
            continue
        if match := LEAN_SECTION_RE.match(line):
            scopes.append(("section", match.group("name") or "<anonymous>"))
            continue
        if match := LEAN_END_RE.match(line):
            name = match.group("name")
            if name:
                for pos in range(len(scopes) - 1, -1, -1):
                    if scopes[pos][1] == name or scopes[pos][1].endswith("." + name):
                        del scopes[pos:]
                        break
            elif scopes:
                scopes.pop()
            continue

        if match := LEAN_DECL_RE.match(line):
            namespaces = [name for kind, name in scopes if kind == "namespace"]
            # A universe suffix starts with `.{...}`; the declaration-name
            # regex intentionally stops before `{`, so discard that dot.
            ident = unquote_name(match.group("name")).rstrip(".")
            actual = ident if "." in ident else ".".join([*namespaces, ident])
            attrs = " ".join(pending_attrs)
            relpath = str(path.relative_to(root))
            source_decls.append(
                LeanDecl(relpath, "", actual, match.group("kind"), line_no, attrs)
            )
            if pending:
                for alias in pending:
                    aliases.append(
                        LeanDecl(relpath, alias, actual, match.group("kind"), line_no, attrs)
                    )
            pending.clear()
            pending_attrs.clear()
        elif LEAN_ANON_INSTANCE_RE.match(line):
            # Lean permits anonymous instances, whereas Rocq's corresponding
            # global Instance declarations are named.  Keep their aliases
            # attached to this command (instead of accidentally carrying them
            # to the next named declaration), but do not invent a named Lean
            # source declaration for the reverse inventory.
            namespaces = [name for kind, name in scopes if kind == "namespace"]
            relpath = str(path.relative_to(root))
            if pending:
                alias_head = pending[0]
                if namespaces and alias_head.startswith(namespaces[0] + "."):
                    actual = alias_head
                else:
                    actual = ".".join([*namespaces, alias_head])
                attrs = " ".join(pending_attrs)
                for alias in pending:
                    aliases.append(
                        LeanDecl(relpath, alias, actual, "instance", line_no, attrs)
                    )
            pending.clear()
            pending_attrs.clear()

    return aliases, source_decls, ignores


def all_lean_aliases(
    root: Path,
) -> tuple[dict[str, list[LeanDecl]], list[LeanDecl], dict[str, str]]:
    aliases: dict[str, list[LeanDecl]] = collections.defaultdict(list)
    fallbacks: dict[str, list[LeanDecl]] = collections.defaultdict(list)
    all_sources: list[LeanDecl] = []
    ignores: dict[str, str] = {}
    source_roots = (root / "CRIS" / "CRIS", root / "itreeS" / "itreeS")
    for source_root in source_roots:
        for path in sorted(source_root.rglob("*.lean")):
            if any(part in path.relative_to(root).parts for part in ("Examples", "Test", "IrisCompat")):
                continue
            file_aliases, source_decls, file_ignores = parse_lean_file(path, root)
            all_sources.extend(source_decls)
            for alias in file_aliases:
                aliases[alias.alias].append(alias)
            for declaration in source_decls:
                parts = declaration.name.split(".")
                keys = {declaration.name, parts[-1]}
                if len(parts) > 1:
                    keys.add(".".join(parts[-2:]))
                    if parts[0] in {"CRIS", "itreeS", "itreeS"}:
                        keys.add(".".join(parts[1:]))
                fallback = dataclasses.replace(
                    declaration, attrs=(declaration.attrs + " synthetic-name-match").strip()
                )
                for key in keys:
                    fallbacks[key].append(fallback)
            ignores.update(file_ignores)
    for key, candidates in fallbacks.items():
        if key not in aliases:
            aliases[key].extend(candidates)
    return dict(aliases), all_sources, ignores


DIR_MAP = {
    "lib": "Lib",
    "common": "Common",
    "iris_system": "IrisSystem",
    "base_logic": "BaseLogic",
    "modules": "Modules",
    "proofmode": "ProofMode",
    "simulations": "Simulations",
    "ctxrefine": "CtxRefine",
    "gsim": "GSim",
    "lsim": "LSim",
    "msim": "MSim",
    "filter": "Filter",
    "cancellation": "Cancellation",
    "apc": "APC",
    "helping": "Helping",
    "prophecy": "Prophecy",
    "scheduler": "Scheduler",
}
FILE_MAP = {
    "atomic": "Atomic",
    "functions": "Functions",
    "invariants": "Invariants",
    "iprop": "IProp",
    "precise": "Precise",
    "proofmode": "ProofMode",
    "sProp": "SProp",
    "sflib": "sflib",
    "syn_invariants": "SynInvariants",
    "upred": "UPred",
}


def pascal_source_name(component: str) -> str:
    if "_" in component:
        return "".join(part[:1].upper() + part[1:] for part in component.split("_"))
    return component[:1].upper() + component[1:]


def cap_component(component: str) -> str:
    return DIR_MAP.get(component, pascal_source_name(component))


def expected_lean_path(rocq_path: str) -> str:
    path = Path(rocq_path)
    stem = FILE_MAP.get(path.stem, pascal_source_name(path.stem)) + ".lean"
    parts = list(path.parts[:-1])
    if parts[0] == "itreeS":
        return str(Path("itreeS", "itreeS", *parts[1:], stem))
    if parts[0] == "theories":
        mapped = [cap_component(part) for part in parts[1:]]
        return str(Path("CRIS", "CRIS", *mapped, stem))
    if parts[0] == "library":
        mapped = [cap_component(part) for part in parts[1:]]
        return str(Path("CRIS", "CRIS", "Library", *mapped, stem))
    raise ValueError(f"unexpected Rocq path: {rocq_path}")


def select_lean_decl(
    declaration: RocqDecl,
    candidates: list[LeanDecl],
    file_preferences: dict[str, str],
) -> LeanDecl | None:
    if not candidates:
        return None
    preferred = file_preferences.get(declaration.path)
    if preferred:
        for candidate in candidates:
            if candidate.path == preferred:
                return candidate
    expected = expected_lean_path(declaration.path)
    for candidate in candidates:
        if candidate.path == expected:
            return candidate
    return candidates[0]


def infer_file_preferences(
    declarations: list[RocqDecl], aliases: dict[str, list[LeanDecl]]
) -> dict[str, str]:
    counts: dict[str, collections.Counter[str]] = collections.defaultdict(collections.Counter)
    for declaration in declarations:
        for candidate in aliases.get(declaration.name, []):
            counts[declaration.path][candidate.path] += 1
    return {path: counter.most_common(1)[0][0] for path, counter in counts.items() if counter}


def endpoint_change(old: RocqDecl, new: RocqDecl, moved: bool) -> str:
    if normalized(old.header) != normalized(new.header):
        return "move+change" if moved else "change"
    if normalized(old.block) != normalized(new.block):
        return "move+proof-only" if moved else "proof-only"
    return "move" if moved else "unchanged"


def opacity_note(declaration: RocqDecl, lean: LeanDecl | None) -> str:
    if lean is None:
        return ""
    if declaration.opacity == "opaque-definition":
        if lean.kind != "opaque" and "irreducible" not in lean.attrs:
            return "Coq definition is explicitly opaque; Lean opacity needs audit"
    if declaration.opacity in {"axiom", "admitted"}:
        return "Baseline has an axiom/admission; do not add a Lean axiom without permission"
    return ""


def is_lean_split_file(actual: str, expected: str) -> bool:
    actual_path = Path(actual)
    expected_path = Path(expected)
    return (
        actual_path.parent == expected_path.parent
        and actual_path.stem.startswith(expected_path.stem)
    )


def make_rows(
    old_decls: list[RocqDecl],
    new_decls: list[RocqDecl],
    aliases: dict[str, list[LeanDecl]],
    lean_sources: list[LeanDecl],
    ignores: dict[str, str],
) -> list[AuditRow]:
    old_exact = {(decl.path, decl.name): decl for decl in old_decls}
    old_by_name: dict[str, list[RocqDecl]] = collections.defaultdict(list)
    for declaration in old_decls:
        old_by_name[declaration.name].append(declaration)

    preferences = infer_file_preferences(new_decls, aliases)
    matched_old: set[tuple[str, str]] = set()
    matched_lean: set[tuple[str, str, int]] = set()
    rows: list[AuditRow] = []

    for declaration in new_decls:
        old = old_exact.get((declaration.path, declaration.name))
        moved = False
        if old is None:
            available = [
                candidate for candidate in old_by_name.get(declaration.name, [])
                if (candidate.path, candidate.name) not in matched_old
            ]
            if len(available) == 1:
                old = available[0]
                moved = old.path != declaration.path
            elif available:
                equal = [
                    candidate for candidate in available
                    if normalized(candidate.header) == normalized(declaration.header)
                ]
                if len(equal) == 1:
                    old = equal[0]
                    moved = old.path != declaration.path

        if old is None:
            change = "add"
        else:
            matched_old.add((old.path, old.name))
            change = endpoint_change(old, declaration, moved)

        lean = select_lean_decl(declaration, aliases.get(declaration.name, []), preferences)
        if lean:
            matched_lean.add((lean.path, lean.name, lean.line))
        expected = expected_lean_path(declaration.path)
        actual_path = lean.path if lean else expected
        actual_name = lean.name if lean else "—"
        notes: list[str] = []

        if lean is None and declaration.name in ignores:
            reason = ignores[declaration.name]
            if "tactic" in reason.lower() or declaration.name.startswith(("tac_", "i")):
                status = "tactic-only"
                notes.append(reason)
            else:
                status = "pending-add"
                notes.append(f"currently ignored: {reason}")
        elif lean is None:
            status = "pending-add"
            notes.append("no matching @[rocq_alias] declaration")
        elif actual_path != expected and not is_lean_split_file(actual_path, expected):
            status = "pending-move"
            notes.append(f"target path: `{expected}`")
        elif change == "unchanged":
            status = "unchanged"
            notes.append("unchanged from recorded sync point; alias present")
        elif change.startswith("move"):
            status = "pending-move"
        elif change == "add":
            status = "pending-add"
        else:
            status = "pending-change"

        if lean and actual_path != expected and is_lean_split_file(actual_path, expected):
            notes.append(f"Lean split implementation exported through `{expected}`")

        note = opacity_note(declaration, lean)
        if note:
            notes.append(note)

        rows.append(
            AuditRow(
                declaration.path,
                declaration.name,
                declaration.kind,
                change,
                actual_path,
                actual_name,
                declaration.opacity,
                status,
                "; ".join(notes),
                declaration.line,
            )
        )

    new_preferences = infer_file_preferences(old_decls, aliases)
    for declaration in old_decls:
        key = (declaration.path, declaration.name)
        if key in matched_old:
            continue
        lean = select_lean_decl(declaration, aliases.get(declaration.name, []), new_preferences)
        if lean:
            matched_lean.add((lean.path, lean.name, lean.line))
            status = "pending-remove"
            lean_path, lean_name = lean.path, lean.name
            notes = "Rocq declaration removed at HEAD; remove stale Lean alias/declaration"
        elif declaration.name in ignores:
            status = "pending-remove"
            lean_path, lean_name = expected_lean_path(declaration.path), "#rocq_ignore"
            notes = "Rocq declaration removed at HEAD; remove stale ignore entry"
        else:
            status = "removed"
            lean_path, lean_name = expected_lean_path(declaration.path), "—"
            notes = "already absent from Lean"
        rows.append(
            AuditRow(
                declaration.path,
                declaration.name,
                declaration.kind,
                "remove",
                lean_path,
                lean_name,
                declaration.opacity,
                status,
                notes,
                declaration.line,
            )
        )

    # An explicit alias can legitimately be a second alias for a declaration
    # already selected by name.  Treat every alias targeting either endpoint
    # as matched so it does not also appear as a spurious Lean-only helper.
    rocq_names = {decl.name for decl in old_decls} | {decl.name for decl in new_decls}
    for alias_name in rocq_names:
        for lean in aliases.get(alias_name, []):
            if "synthetic-name-match" not in lean.attrs:
                matched_lean.add((lean.path, lean.name, lean.line))

    for lean in lean_sources:
        key = (lean.path, lean.name, lean.line)
        if key in matched_lean:
            continue
        opacity = "opaque" if lean.kind in {"theorem", "lemma", "opaque"} else "transparent"
        rows.append(
            AuditRow(
                "—",
                "—",
                f"Lean {lean.kind}",
                "lean-only",
                lean.path,
                lean.name,
                opacity,
                "lean-only",
                "no Rocq declaration with a matching alias/name at HEAD; Lean encoding or proof helper",
                lean.line,
            )
        )

    return sorted(
        rows,
        key=lambda row: (
            row.rocq_path == "—",
            row.rocq_path.lower() if row.rocq_path != "—" else row.lean_path.lower(),
            row.sort_line,
            row.rocq_name,
        ),
    )


def md(value: str) -> str:
    return value.replace("|", "\\|").replace("\n", " ")


def render_table(rows: list[AuditRow]) -> str:
    lines = [
        "| Rocq file | Rocq declaration | Kind | Endpoint change | Lean file | Lean declaration | Opacity | Status | Notes |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for row in rows:
        values = (
            f"`{row.rocq_path}`",
            f"`{row.rocq_name}`",
            row.kind,
            f"`{row.change}`",
            f"`{row.lean_path}`",
            f"`{row.lean_name}`",
            f"`{row.opacity}`",
            f"`{row.status}`",
            row.notes,
        )
        lines.append("| " + " | ".join(md(value) for value in values) + " |")
    return "\n".join(lines)


def update_marked_table(path: Path, table: str, marker_prefix: str = "AUDIT_TABLE") -> None:
    text = path.read_text()
    start_marker = f"<!-- {marker_prefix}_START -->"
    end_marker = f"<!-- {marker_prefix}_END -->"
    start = text.index(start_marker) + len(start_marker)
    end = text.index(end_marker)
    replacement = "\n" + table + "\n"
    path.write_text(text[:start] + replacement + text[end:])


def camel_to_snake(name: str) -> str:
    first = re.sub(r"(.)([A-Z][a-z]+)", r"\1_\2", name)
    return re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", first).lower()


def index_lean_paths(
    root: Path, paths: list[Path]
) -> tuple[dict[str, list[LeanDecl]], list[LeanDecl]]:
    explicit: dict[str, list[LeanDecl]] = collections.defaultdict(list)
    fallback: dict[str, list[LeanDecl]] = collections.defaultdict(list)
    sources: list[LeanDecl] = []
    for path in paths:
        file_aliases, file_sources, _ = parse_lean_file(path, root)
        sources.extend(file_sources)
        for alias in file_aliases:
            explicit[alias.alias].append(alias)
        for declaration in file_sources:
            parts = declaration.name.split(".")
            keys = {declaration.name, parts[-1]}
            if len(parts) > 1:
                keys.add(".".join(parts[-2:]))
                if parts[0] == "CRIS":
                    keys.add(".".join(parts[1:]))
            candidate = dataclasses.replace(
                declaration, attrs=(declaration.attrs + " synthetic-name-match").strip()
            )
            for key in keys:
                fallback[key].append(candidate)
    for key, candidates in fallback.items():
        if key not in explicit:
            explicit[key].extend(candidates)
    return dict(explicit), sources


def example_expected_path(path: str) -> str:
    source = Path(path)
    category = source.parts[0].capitalize()
    dirs = [pascal_source_name(part) for part in source.parts[1:-1]]
    return str(Path("CRIS", "CRIS", "Examples", category, *dirs, source.stem + ".lean"))


def example_audit_rows(example_root: Path, lean_root: Path) -> list[AuditRow]:
    lean_base = lean_root / "CRIS" / "CRIS" / "Examples"
    lean_paths = [
        path for path in sorted(lean_base.rglob("*.lean"))
        if "/Test/" not in str(path.relative_to(lean_root))
    ]
    aliases, lean_sources = index_lean_paths(lean_root, lean_paths)

    suite_dirs: set[Path] = set()
    for path in lean_paths:
        rel = path.relative_to(lean_base)
        if len(rel.parts) < 3:
            continue
        category = rel.parts[0].lower()
        directory_parts = [camel_to_snake(part) for part in rel.parts[1:-1]]
        candidate = example_root / category / Path(*directory_parts)
        if candidate.is_dir() and any(candidate.glob("*.v")):
            suite_dirs.add(candidate)

    rocq_decls: list[RocqDecl] = []
    for directory in sorted(suite_dirs):
        for path in sorted(directory.glob("*.v")):
            relpath = str(path.relative_to(example_root))
            rocq_decls.extend(parse_rocq(path.read_text(errors="replace"), relpath))

    preferences = infer_file_preferences(rocq_decls, aliases)
    matched_lean: set[tuple[str, str, int]] = set()
    rows: list[AuditRow] = []
    for declaration in rocq_decls:
        expected = example_expected_path(declaration.path)
        candidates = aliases.get(declaration.name, [])
        lean = None
        preferred = preferences.get(declaration.path)
        if preferred:
            lean = next((candidate for candidate in candidates if candidate.path == preferred), None)
        if lean is None:
            lean = next((candidate for candidate in candidates if candidate.path == expected), None)
        if lean is None and candidates:
            lean = candidates[0]
        if lean:
            matched_lean.add((lean.path, lean.name, lean.line))
            lean_path, lean_name = lean.path, lean.name
            status = "pending-example-check"
            notes = "recheck statement/proof after the core HEAD API synchronization"
            if lean_path != expected:
                notes += f"; Lean split/placement target is `{expected}`"
        else:
            lean_path, lean_name = expected, "—"
            status = "pending-add"
            notes = "no matching Lean alias/name in the existing example suite"
        rows.append(
            AuditRow(
                declaration.path,
                declaration.name,
                declaration.kind,
                "example-head",
                lean_path,
                lean_name,
                declaration.opacity,
                status,
                notes,
                declaration.line,
            )
        )

    rocq_names = {declaration.name for declaration in rocq_decls}
    for name in rocq_names:
        for lean in aliases.get(name, []):
            if "synthetic-name-match" not in lean.attrs:
                matched_lean.add((lean.path, lean.name, lean.line))

    for lean in lean_sources:
        if (lean.path, lean.name, lean.line) in matched_lean:
            continue
        opacity = "opaque" if lean.kind in {"theorem", "lemma", "opaque"} else "transparent"
        rows.append(
            AuditRow(
                "—",
                "—",
                f"Lean {lean.kind}",
                "lean-only",
                lean.path,
                lean.name,
                opacity,
                "lean-only",
                "example-specific Lean encoding/proof helper with no matching Rocq name",
                lean.line,
            )
        )
    return sorted(
        rows,
        key=lambda row: (
            row.rocq_path == "—",
            row.rocq_path.lower() if row.rocq_path != "—" else row.lean_path.lower(),
            row.sort_line,
        ),
    )


def render_example_table(rows: list[AuditRow]) -> str:
    lines = [
        "| Rocq example file | Rocq declaration | Kind | Lean file | Lean declaration | Opacity | Status | Notes |",
        "| --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for row in rows:
        values = (
            f"`{row.rocq_path}`",
            f"`{row.rocq_name}`",
            row.kind,
            f"`{row.lean_path}`",
            f"`{row.lean_name}`",
            f"`{row.opacity}`",
            f"`{row.status}`",
            row.notes,
        )
        lines.append("| " + " | ".join(md(value) for value in values) + " |")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--lean-root", type=Path, required=True)
    parser.add_argument("--old", required=True)
    parser.add_argument("--new", required=True)
    parser.add_argument("--history", type=Path)
    parser.add_argument("--examples-baseline", type=Path)
    args = parser.parse_args()

    old_decls = all_rocq_declarations(args.baseline, args.old)
    new_decls = all_rocq_declarations(args.baseline, args.new)
    aliases, lean_sources, ignores = all_lean_aliases(args.lean_root)
    rows = make_rows(old_decls, new_decls, aliases, lean_sources, ignores)
    table = render_table(rows)
    if args.history:
        update_marked_table(args.history, table)
    else:
        print(table)

    example_rows: list[AuditRow] = []
    if args.examples_baseline:
        example_rows = example_audit_rows(args.examples_baseline, args.lean_root)
        example_table = render_example_table(example_rows)
        if args.history:
            update_marked_table(args.history, example_table, "EXAMPLE_AUDIT_TABLE")
        else:
            print(example_table)

    statuses = collections.Counter(row.status for row in rows)
    changes = collections.Counter(row.change for row in rows)
    print(f"old declarations: {len(old_decls)}")
    print(f"new declarations: {len(new_decls)}")
    print(f"audit rows: {len(rows)}")
    print("statuses: " + ", ".join(f"{key}={value}" for key, value in sorted(statuses.items())))
    print("changes: " + ", ".join(f"{key}={value}" for key, value in sorted(changes.items())))
    if example_rows:
        example_statuses = collections.Counter(row.status for row in example_rows)
        print(f"example audit rows: {len(example_rows)}")
        print(
            "example statuses: "
            + ", ".join(f"{key}={value}" for key, value in sorted(example_statuses.items()))
        )


if __name__ == "__main__":
    main()
