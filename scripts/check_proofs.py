"""Audit named theorems and lemmas in the chapter modules, including private ones.

Run 'lake build' then 'lake env python3 scripts/check_proofs.py' from the
repository root. Optional arguments are chapter numbers, e.g. 4 5 6.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^(?:@\[.+?\] )?(?:private |protected )?(?:theorem|lemma)\s+(\S+)")


def instrument(text):
    """Emit the queries in the defining namespace, before each closing end."""
    scopes = [[]]
    out = []
    count = 0
    for line in text.splitlines():
        if re.match(r"^(namespace |(?:noncomputable )?section\b)", line):
            scopes.append([])
        match = DECL.match(line)
        if match:
            scopes[-1].append(match[1])
            count += 1
        if re.match(r"^end( |$)", line) and len(scopes) > 1:
            out.extend("#print axioms " + n for n in scopes.pop())
        out.append(line)
    out.extend("#print axioms " + n for scope in reversed(scopes) for n in scope)
    return "\n".join(out) + "\n", count


def check(path):
    code, expected = instrument(path.read_text(encoding="utf-8"))
    process = subprocess.run(
        ["lean", "--stdin"], cwd=ROOT, input=code, text=True, encoding="utf-8",
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    output = process.stdout
    groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    found = {ax.strip() for group in groups for ax in group.split(",") if ax.strip()}
    observed = len(groups) + output.count("does not depend on any axioms")
    if process.returncode or expected != observed or found - STANDARD:
        raise RuntimeError(
            f"{path.name} checked {observed}/{expected}, unexpected {found - STANDARD}\n{output}"
        )
    return observed, found


def main():
    chapters = set(map(int, sys.argv[1:])) or set(range(4, 14))
    files = sorted(p for p in ROOT.glob("[0-9][0-9]_*/" + "*.lean")
                   if int(p.parent.name[:2]) in chapters)
    missing = chapters - {int(p.parent.name[:2]) for p in files}
    if missing:
        raise SystemExit(f"No Lean sources in chapters {sorted(missing)}")
    total = 0
    used = set()
    with ThreadPoolExecutor(max_workers=3) as pool:
        for path, (count, axioms) in zip(files, pool.map(check, files)):
            total += count
            used.update(axioms)
            print(f"{path.relative_to(ROOT)}  {count}", flush=True)
    print(f"Checked {total} named proofs in {len(files)} modules")
    print("Axioms encountered", ", ".join(sorted(used)) or "none")


if __name__ == "__main__":
    main()
