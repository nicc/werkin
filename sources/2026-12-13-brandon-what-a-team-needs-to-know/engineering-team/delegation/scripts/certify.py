#!/usr/bin/env python3
"""Produce standalone Lean certificates for small portfolio and team files.

The normal path runs the native lab and then replays its choice inside
Lean's kernel. The output path must be new. Without --out the file is
temporary. No input is used as a Lean identifier or as raw source code.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake" / "build" / "bin" / "lab"


def literal(x):
    if type(x) is str:
        safe = {"\n": "\\n", "\t": "\\t", "\\": "\\\\", '"': '\\"'}
        def esc(c):
            if c in safe:
                return safe[c]
            if ord(c) < 32 or ord(c) == 127:
                return f"\\x{ord(c):02x}"
            return c
        return '"' + "".join(map(esc, x)) + '"'
    if type(x) is int and x >= 0:
        return str(x)
    if type(x) is bool:
        return "true" if x else "false"
    if type(x) is list:
        return "[" + ", ".join(map(literal,x)) + "]"
    raise ValueError("Unsupported value in the input")


def record(*parts):
    return "⟨" + ", ".join(parts) + "⟩"


def array(items):
    return "[\n    " + ",\n    ".join(items) + "]"


def fields(item, *keys):
    return [literal(item[k]) for k in keys]


def public(w, out):
    def encode_job(j):
        return record(*fields(j, "name", "deadline"),
                      array(record(*fields(x,"name","answers","allow","frequency"))
                            for x in j["scenarios"]))
    typed = record(literal(w["title"]),
                   array(record(*fields(x, "name","build")) for x in w["artifacts"]),
                   array(record(*fields(q, "name","actor","time","cost","requires"))
                         for q in w["probes"]),
                   literal(w["actions"]), array(map(encode_job,w["jobs"])))
    def node(tree):
        if "return" in tree:
            return "(.stop " + literal(tree["return"]) + ")"
        return f'(.ask {literal(tree["ask"])} {node(tree["false"])} {node(tree["true"])})'
    expected = "none"
    if out["status"] == "optimal":
        plan = array(node(x["policy"]) for x in out["jobs"])
        names = literal([x["name"] for x in out["build"]])
        expected = f'some ({literal(out["total"])}, {names}, {plan})'
    return "Brief.Work", typed, "Public", expected


def private(w,out):
    typed = record(*fields(w,"title","deadline"),
                   array(record(*fields(a, "name","time","cost")) for a in w["actors"]),
                   *fields(w,"signals","actions"),
                   array(record(*fields(x,"name","views","allow","frequency"))
                         for x in w["scenarios"]))
    def node(tree):
        if "localActions" in tree:
            rows = [[tree["localActions"][a["name"]][k] for k in w["signals"]]
                    for a in w["actors"]]
            return "(.stop " + literal(rows) + ")"
        bits = literal([tree["send"][k] for k in w["signals"]])
        speaker = literal(tree["speaker"])
        return f'(.ask ({speaker}, {bits}) {node(tree["false"])} {node(tree["true"])})'
    expected = "none"
    if out["status"]=="optimal":
        expected = f'some ({literal(out["total"])}, {node(out["policy"])})'
    return "Crew.Brief", typed, "Private", expected


def evidence(number, data, out):
    choose = {"portfolio":public,"team":private}
    ty, typed, mode, expected = choose[data["kind"]](data["input"],out)
    return f"""
namespace Case{number}

def brief : {ty} := {typed}

def result : Option {mode} := {expected}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem certificate : {mode}Good brief result :=
  check_{mode.lower()} brief result (by decide)

#print axioms certificate

end Case{number}
"""


def source(cases):
    return ("import Delegation.Receipt\nopen Delegation Delegation.Receipt\n" +
            "".join(evidence(i,w,out) for i,(w,out) in enumerate(cases,1)))


def distinct(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Duplicate JSON key")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=Path)
    parser.add_argument("--out",type=Path,help="Save the checked file under a new .lean path")
    opt = parser.parse_args()
    if opt.out and opt.out.suffix != ".lean":
        parser.error("Use a new .lean path")
    data = [json.loads(path.read_text(),object_pairs_hook=distinct) for path in opt.files]
    if any(x.get("kind") not in {"portfolio","team"} for x in data):
        parser.error("Only portfolio and team inputs are supported.")
    run = subprocess.run([BIN,"--batch", *opt.files],stdout=subprocess.PIPE,text=True)
    if run.returncode:
        raise SystemExit(run.returncode)
    text = source(zip(data,json.loads(run.stdout),strict=True))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"Receipt.lean"
        path.write_text(text)
        checked = subprocess.run(["lake","env","lean",path],cwd=ROOT,text=True,
                                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(checked.stdout, end="")
        if checked.returncode or "sorryAx" in checked.stdout or "warning:" in checked.stdout:
            raise SystemExit("Certificate did not pass cleanly.")
        if opt.out:
            with opt.out.open("x") as f:
                f.write(text)
            print(f"Wrote {opt.out}")
    print(f"Rechecked {len(data)} decision(s).")


if __name__ == "__main__":
    main()
