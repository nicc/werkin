"""Build, audit transitive axioms in Lean and check the theorem-to-source index.

Run from any working directory with the pinned Lean toolchain on PATH.
No third-party Python packages are needed.
"""
import argparse
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
args = argparse.ArgumentParser()
args.add_argument("--clean", action="store_true")
args.add_argument("--index", action="store_true", help="Refresh the Markdown proof index")
args.add_argument("--require-index", action="store_true", help="Fail on a stale Markdown proof index")
opt = args.parse_args()


def run(*cmd):
    p = subprocess.run(cmd, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode or "warning:" in p.stdout or "error:" in p.stdout:
        print(p.stdout)
        raise SystemExit(f"Failed or emitted warnings: {' '.join(cmd)}")
    return p.stdout


if opt.clean:
    run("lake", "clean")
print(run("lake", "build").strip().splitlines()[-1])
actual = {}
audit = None
for row in run("lake", "env", "lean", "Audit.lean").splitlines():
    if row.startswith("PASS|"):
        audit = row.split("|")
    elif row.startswith("DECL|"):
        _, mod, line, name, axioms = row.split("|")
        actual[(mod, int(line), name.split(".")[-1])] = (name, axioms)
    else:
        raise SystemExit("Unexpected audit output: " + row)
sources = sorted((root / "Delegation").rglob("*.lean"))
imports = (root / "Delegation.lean").read_text().splitlines()
expected = ["import " + ".".join(f.relative_to(root).with_suffix("").parts) for f in sources]
if not audit or int(audit[1]) != len(sources) + 1 or sorted(imports) != sorted(expected):
    raise SystemExit("The root module, imported modules and source paths must agree")
doc = ["# Proof index", "",
       "Each entry links to a named theorem in the library. The last column lists its transitive logical dependencies, as reported by Lean. Generated auxiliary theorems are audited and omitted from this list.", ""]
total = 0
for path in sources:
    f = path.relative_to(root)
    mod = ".".join(f.with_suffix("").parts)
    lines = path.read_text().splitlines()
    section = []
    for number, line in enumerate(lines, 1):
        if re.match(r"^\s*(axiom|unsafe|partial|noncomputable axiom)\s", line) or re.search(r"\b(sorry|admit|native_decide)\b", line.split("--")[0]):
            raise SystemExit(f"{f}:{number}: disallowed source form: {line}")
        match = re.match(r"^(?:@\[[^\]]*\]\s+)?(?:theorem|lemma)\s+([^\s(:{]+)", line)
        if not match:
            continue
        key = (mod, number, match[1].split(".")[-1])
        if key not in actual:
            raise SystemExit(f"Claim missing from Lean declaration audit: {key}")
        name, axioms = actual[key]
        section.append(f"| [`{name.removeprefix('Delegation.')}`](../{f}#L{number}) | {axioms.replace(',', ', ') or 'None'} |")
        total += 1
    if section:
        doc.extend([f"## {path.stem}", "", "| Theorem | Axioms |", "|---|---|", *section, ""])
print(f"Verified {total} named statements across {len(sources)} source modules. Allowed axioms used {audit[3]}.")
print(f"Kernel declarations audited including generated theorems: {int(audit[2])}.")
doc.insert(4, f"{total} named theorems across {len(sources)} source modules.\n")
out = root / "docs" / "Proofs.md"
content = "\n".join(doc)
if opt.index:
    out.write_text(content)
if opt.require_index and (not out.exists() or out.read_text() != content):
    raise SystemExit("Stale proof index. Run python3 scripts/check.py --index")
