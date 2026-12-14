"""Kernel replay of all supported fixtures and checks for forged outputs."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
from certify import ROOT, BIN, source

if not __debug__:
    raise RuntimeError("Do not run with -O")

def verify(pairs, expected):
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp)/"Results.lean"
        f.write_text(source(pairs))
        r = subprocess.run(["lake","env","lean",f],cwd=ROOT,capture_output=True,text=True)
        if expected:
            assert r.returncode == 0 and "sorryAx" not in r.stdout, (r.stdout,r.stderr)
        else:
            assert r.returncode != 0 and "decide" in r.stdout and "false" in r.stdout, (r.stdout,r.stderr)

jobs = {x.stem: (x,json.loads(x.read_text())) for x in sorted((ROOT/"examples").glob("*.json"))}
files = [p for p,w in jobs.values() if w["kind"] in {"portfolio","team"}]
all_runs = json.loads(subprocess.check_output([BIN,"--batch",*files],text=True))
studies = {p.stem: (jobs[p.stem][1],out) for p,out in zip(files,all_runs,strict=True)}
verify(list(studies.values()),True)
print(f"Replayed {len(files)} typed briefs and their full policy trees.")
w,out = deepcopy(studies["shared-2"])
out["total"] -= 1
verify([(w,out)],False)
w,out = deepcopy(studies["shared-1"])
out["jobs"][0]["policy"]["false"]["return"] = "release"
verify([(w,out)],False)
w,out = deepcopy(studies["private-4"])
out["policy"]["send"]["no"] = not out["policy"]["send"]["no"]
verify([(w,out)],False)
w,out = deepcopy(studies["private-4"])
out["status"] = "infeasible"
verify([(w,out)],False)
print("Rejected changed cost, changed terminal, flipped private bit and false impossibility.")
