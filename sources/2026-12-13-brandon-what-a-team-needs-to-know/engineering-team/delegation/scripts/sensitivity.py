"""Stress the synthetic mark design by changing access and fault assumptions.

Built-in Python only. Delegation.Architecture.build solves every variant.
The outer loop is for sensitivity analysis, not a proof about a real team.
"""
from copy import deepcopy
from itertools import combinations
from pathlib import Path
import json
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
LAB=ROOT/".lake/build/bin/lab"
BASE=json.loads((ROOT/"examples/design.json").read_text())
ART=BASE["input"]["job"]["artifacts"]
ITEMS=tuple(a["name"] for a in ART)
ALL=frozenset(range(len(ART)))
NAMES={a["name"]:i for i,a in enumerate(ART)}

def question(subset=ALL, shared=(), public=None, t=1):
    q=deepcopy(BASE)
    q["input"]["trials"]=[]
    w=q["input"]["job"]
    w["failures"]=t
    if shared:
        w["sources"].append("extra dependency")
        for i in shared:
            w["artifacts"][i]["depends"].append("extra dependency")
    if public is not None:
        w["artifacts"][public]["readers"]=w["readers"]
    w["artifacts"]=[a for i,a in enumerate(w["artifacts"]) if i in subset]
    return q

def solve(qs):
    with tempfile.TemporaryDirectory() as folder:
        paths=[]
        for i,q in enumerate(qs.values()):
            p=Path(folder)/f"{i}.json"
            p.write_text(json.dumps(q))
            paths.append(p)
        rows=json.loads(subprocess.check_output([LAB,"--batch",*paths]))
        return dict(zip(qs,rows,strict=True))

def sensitivity():
    # The removal experiment asks which other instruments are still available
    # when something vanishes. The optimizer may always change the policy.
    subsets={frozenset(s):question(s) for r in range(len(ALL)+1) for s in combinations(sorted(ALL),r)}
    runs=solve(subsets)
    base=runs[ALL]
    installed=frozenset(NAMES[n] for n in base["installed"])
    feasible={d for d in runs if runs[d]["status"]=="feasible"}
    minimal=sorted([d for d in feasible if not any(d-{i} in feasible for i in d)],key=lambda s:(len(s),sorted(s)))
    # Sanity check monotone feasibility and nonincreasing optimum when adding an option.
    for d in feasible:
        for i in ALL-d:
            assert d|{i} in feasible
            assert runs[d|{i}]["total"]<=runs[d]["total"]
    winners=[sorted(d) for d in feasible if runs[d]["total"]==base["total"] and
             not any(runs[d-{i}].get("total")==base["total"] for i in d)]
    hazards={(i,j):question(shared=[i,j]) for i,j in combinations(sorted(ALL),2)}
    restricted={(i,j):question(installed,shared=[i,j]) for i,j in hazards}
    changed=solve(hazards)
    locked=solve(restricted)
    critical=["".join(map(str,key)) for key,row in locked.items() if row["status"]=="impossible"]
    new_costs={"".join(map(str,k)):r.get("total") for k,r in changed.items() if r.get("total")!=base["total"]}
    access=solve({i:question(public=i) for i in [0,1]})
    higher=solve({2:question(t=2)})
    def removed(indices):
        return runs[ALL-set(indices)].get("total")
    output={
        "variants":len(runs)+len(hazards)+len(restricted)+len(access)+len(higher),
        "index":list(ITEMS),"baseline":base["total"],"leastInstallations":winners,
        "feasibleCatalogs":len(feasible),"minimalCatalogs":[sorted(d) for d in minimal],
        "dropOne":[removed([i]) for i in range(len(ITEMS))],
        "dropPairs":{pair:removed([int(i) for i in pair]) for pair in ["01","35","46"]},
        "newSharedSourceBreaksInstalledMenu":sorted(critical),
        "newSharedSourceChangesOptimum":new_costs,
        "openToBothReaders":[access[i]["total"] for i in [0,1]],
        "twoSilentFailures":higher[2]["status"]
    }
    return output

if __name__=="__main__":
    if not __debug__:raise SystemExit("Use normal Python with assertions enabled.")
    result=sensitivity()
    assert result["variants"]==173 and result["feasibleCatalogs"]==31
    assert len(result["minimalCatalogs"])==7
    assert result["dropPairs"]=={"01":27,"35":28,"46":None}
    assert result["baseline"]==21
    assert result["leastInstallations"]==[[0,1,2,3,4]]
    assert result["dropOne"]==[27,27,27,22,26,21,21]
    assert result["newSharedSourceBreaksInstalledMenu"]==["03","04","13","14","23","24","34"]
    assert result["newSharedSourceChangesOptimum"]==dict(zip(["03","04","13","14","23","24","34"],
                                                               [22,26,22,26,22,26,22],strict=True))
    assert result["openToBothReaders"]==[19,20]
    assert result["twoSilentFailures"]=="impossible"
    print(json.dumps(result,indent=2))

