#!/usr/bin/env python3
"""Cross-check the Lean CLI on small independent instances.

Uses only the Python standard library. Run after 'lake build lab'.
All generated inputs stay in a temporary directory. Exhaustive checks are
on small windows and alphabets. They supplement the general Lean proofs.
"""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import json
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake" / "build" / "bin" / "lab"
INF = float("inf")
RANDOM = random.Random(6127)
TOTAL = 0
if not __debug__:
    raise RuntimeError("This test uses assertions. Do not run with -O.")


def run(files):
    global TOTAL
    p = subprocess.run([BIN, "--batch", *files], check=False, capture_output=True, text=True)
    if p.returncode:
        raise AssertionError(p.stderr)
    out = json.loads(p.stdout)
    assert len(out) == len(files)
    TOTAL += len(files)
    return out


def check(data, fn):
    """Batch execution amortizes process startup."""
    with tempfile.TemporaryDirectory() as tmp:
        for start in range(0, len(data), 160):
            batch = data[start:start + 160]
            files = [Path(tmp) / f"{i}.json" for i in range(len(batch))]
            for path, (inp, _) in zip(files, batch):
                path.write_text(json.dumps(inp))
            for (inp, expected), result in zip(batch, run(files)):
                try:
                    fn(inp["input"], result, expected)
                except Exception as e:
                    raise AssertionError((inp, result, expected)) from e


def example():
    files = sorted((ROOT / "examples").glob("*.json"))
    results = dict(zip([p.stem for p in files], run(files)))
    for n in [5, 6, 7]:
        assert results[f"recovery-{n}"].get("total") == {5: None, 6: 6, 7: 2}[n]
    assert [results["signals"][k]["states"] for k in ["reliable","oneMissEver","labeled","unlabeled"]]==[1,65,2,3]
    assert results["resource-leak"]["infeasibleByJob"]==31
    assert results["alternate"]["controllerBits"]==1
    assert len(results["ledger"]["controller"])==5
    assert results["two-regimes"]["unconstrainedRegret"]["worstRegret"]==8
    assert not results["two-regimes"]["feasibleWithinCaps"]
    assert [x["costs"] for x in results["price-gap"]["frontier"] if x["withinCaps"]]==[[6,6]]
    assert [x["costs"] for x in results["exposure"]["frontier"] if x["withinCaps"]]==[[2,20,4]]
    assert results["shared-1"]["total"] == 8
    assert results["shared-2"]["total"] == 11
    assert results["private-3"]["status"] == "infeasible"
    assert results["private-4"]["total"] == 2
    assert results["private-authority"]["total"] == 0
    assert results["snapshot"]["minimum"] == 2
    assert results["restart"]["minimum"] == 100
    assert results["wait"]["canStaySafe"] and results["wait"]["minimum"] is None
    assert not results["dead-end"]["canStaySafe"]
    assert results["failover"]["status"] == "late"
    assert results["checkpoints"]["total"] == 215
    assert results["alerts"]["standaloneBits"] == 121
    assert results["alerts"]["givenDeparturesBits"] == 14
    assert results["alerts"]["roundsAtMinimum"]==9990
    assert [int(x["records"]) for x in results["adaptive-12"]["curve"]]==[4096,1415,958]
    assert results["four-64"]["minimumPublicRecords"]=="36839165"
    assert results["exact-one"]["unlimitedRecords"]=="22"
    assert results["refresh"]["freshRecord"]["minimumPublicRecords"]=="208"
    assert results["roots"]["cost"]==11 and results["roots-known"]["cost"]==5
    assert results["roots-gap"]["status"]=="impossible"
    assert results["omit-two"]["nextBypass"]==["S3","S1"]
    assert results["agreement"]["flexible"]==["pending"] and results["agreement"]["minimum"]==4
    assert [results[i].get("total") for i in ["design","design-tagged","design-clean","design-one-bit","design-present"]]==[21,15,10,None,15]
    assert [t["actions"] for t in results["design"]["trials"]]==[[False,True],[False,False]]
    assert results["agreement-locked"]["status"]=="impossible"
    assert results["agreement-uneven"]["flexible"]==[]
    assert results["gray"]["standaloneBits"] == 7
    assert results["majority-rolling"]["standaloneBits"] == 98
    assert results["migrate"]["earliestAtBudget"]==1798 and not results["migrate"]["readyAtBudget"]
    assert results["migrate-bundle"]["immediateBits"]==10 and results["migrate-bundle"]["bitsAfterWait"]==4
    assert results["handoff"]["contextStates"] == 5
    assert results["lease"]["contextStates"] == 9
    assert max(len(t["events"]) for t in results["lease"]["challenges"])==7
    assert results["rate"]["optimalBatchSize"] == 8
    assert results["calendar"]["freshCapacity"] == 216
    assert results["majority"]["bitsForTallyAtTolerance"] == 5
    assert results["selection"]["bitsForTallyAtTolerance"] == 0


def matrices():
    data = []
    for H, s in product(range(4), range(4)):
        possibilities = defaultdict(set)
        for rows in product(product([0, 1], repeat=H), repeat=s):
            margins = tuple(map(sum, rows))
            counts = [sum(x[i] for x in rows) for i in range(H)]
            for k in range(s + 2):
                possibilities[margins, k].add(sum(v >= k for v in counts))
        for (margins, k), counts in possibilities.items():
            for z in range(H+1):
                opts = dict(window=H, threshold=k, budget=z, totals=margins, includeWitness=True)
                data.append((dict(kind="quorum", input=opts), counts))

    def expect(q, out, counts):
        assert set(range(out["minimum"], out["maximum"]+1)) == counts
        z = q["budget"]
        label = "pass" if max(counts) <= z else "fail" if min(counts) > z else "need alignment"
        assert out["status"] == label
        if label == "need alignment":
            for key, value in [("atBudget", z), ("justOver", z+1)]:
                rows = out["witnesses"][key]
                assert tuple(row.count("1") for row in rows) == q["totals"]
                assert all(len(row) == q["window"] for row in rows)
                assert sum(sum(row[i] == "1" for row in rows) >= q["threshold"]
                           for i in range(q["window"])) == value
        else:
            assert out["witnesses"] is None
    check(data, expect)


def serial():
    data = []
    for n in range(4):
        for xs, ys in product(combinations_with_replacement(range(3), n), repeat=2):
            for d in range(5):
                counts = {sum(x+y > d for x, y in zip(xs, perm)) for perm in permutations(ys)}
                for z in range(n+1):
                    opts = dict(first=xs, second=ys, deadline=d, budget=z)
                    data.append((dict(kind="latency", input=opts), counts))

    def expect(q, out, counts):
        d, z = q["deadline"], q["budget"]
        label = "pass" if max(counts) <= z else "fail" if min(counts) > z else "need alignment"
        assert out["status"] == label
        if "localDeadlines" in out:
            a, b = out["localDeadlines"]
            assert a+b == d
            assert sum(x > a for x in q["first"]) + sum(y > b for y in q["second"]) <= z
        if label == "fail":
            a, b = out["exclusiveCutoffs"]
            assert a+b == d+1
            assert sum(x < a for x in q["first"]) + sum(y < b for y in q["second"]) < len(q["first"])-z
        if label == "need alignment":
            for key, ok in [("passingPairing", True), ("failingPairing", False)]:
                pairs = out[key]
                assert tuple(sorted(p[0] for p in pairs)) == q["first"]
                assert tuple(sorted(p[1] for p in pairs)) == q["second"]
                assert (sum(a+b > d for a, b in pairs) <= z) == ok
    check(data, expect)


def omit(t, d):
    def sheet(i):
        cells = defaultdict(int)
        for x, value in zip(product([0, 1], repeat=d), t):
            cells[x[:i]+x[i+1:]] += value
        return tuple(v for key, v in sorted(cells.items()))
    return tuple(sheet(i) for i in range(d))


def joint():
    data = []
    for d in (1, 2, 3):
        groups = defaultdict(list)
        for n in range(6):
            for cases in combinations_with_replacement(range(2**d), n):
                t = tuple(cases.count(x) for x in range(2**d))
                groups[omit(t, d)].append(t)
        for views, tables in groups.items():
            p = [bool(RANDOM.getrandbits(1)) for _ in range(2**d)]
            opts = dict(tables=views, predicate=p, tolerance=RANDOM.randrange(3))
            data.append((dict(kind="joint", input=opts), tables))

    def expect(q, out, tables):
        def value(t):
            return sum(n*b for n, b in zip(t, q["predicate"]))
        assert out["status"] == "coherent"
        assert out["compatibleTables"] == len(tables)
        assert out["sampleSize"] == sum(tables[0])
        values = sorted(set(map(value, tables)))
        assert [out["minimum"], out["maximum"]] == [min(values), max(values)]
        assert out["bitsForJoint"] == (len(tables)-1).bit_length()
        # For intervals on the line, greedily place each covering point
        # as far right as possible while covering the leftmost uncovered value.
        stop, labels = -1, 0
        for x in values:
            if x > stop:
                stop = x + 2*q["tolerance"]
                labels += 1
        assert out["bitsForTallyAtTolerance"] == (labels-1).bit_length()
        for endpoint in out["extremes"]:
            t = tuple(endpoint["cells"])
            assert t in tables
            assert value(t) == endpoint["tally"]
    check(data, expect)
    bad = dict(kind="joint", input=dict(tables=[[1, 1], [1, 2]], predicate=[True]*4, tolerance=0))
    assert run_dict(bad)["status"] == "inconsistent projections"


def run_dict(record):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "case.json"
        path.write_text(json.dumps(record))
        return run([path])[0]


def scheduling():
    data = []
    for h, c, t in product(range(18), range(1, 4), [0, 1, 3, 10, 20]):
        n = RANDOM.randrange(1, 8)
        opts = dict(fixedWidth=h, widthPerCut=c, tolerance=t, initialWidth=n)
        best = min(range(1, h+3), key=lambda j: Fraction((j+1)*(h+c*j), j))
        data.append((dict(kind="rate",input=opts), (best, n <= 2*t+1 and (best+1)*(h+c*best) <= best*(2*t+1))))

    def expect(q, out, expected):
        assert (out["optimalBatchSize"], out["sustainable"]) == expected
    check(data, expect)
    data = []
    for n, b, t in product(range(4), range(5), range(4)):
        for ds in product(range(2), repeat=n):
            values = {}
            for sizes in product(range(b+1), repeat=n):
                if sum(sizes) > b:
                    continue
                fresh = 2*t+1
                frozen = max(0, 2*(t-sum(ds))+1)
                for size, v in reversed(list(zip(sizes,ds))):
                    fresh = (size+1)*max(0, fresh-2*v)
                    frozen *= size+1
                values[sizes] = (fresh, frozen)
            opts = dict(drift=ds, comparisons=b, tolerance=t, candidates=12)
            data.append((dict(kind="calendar",input=opts), values))

    def verify(q, out, values):
        for i, mode in enumerate(["fresh", "frozen"]):
            best = max(v[i] for v in values.values())
            assert out[mode+"Capacity"] == best
            assert values[tuple(out[mode+"BatchSizes"])][i] == best
            assert out[mode+"Fits"] == (q["candidates"] <= best)
    check(data, verify)


def cheapest(rows, time, queries, feasible):
    """Independent finite enumeration using memoized row sets."""
    @lru_cache(None)
    def rec(selected, left):
        group = [rows[i] for i in selected]
        if feasible(group):
            return 0
        best = INF
        for index, duration, cost in queries:
            if duration > left:
                continue
            first = tuple(i for i in selected if not rows[i]["bits"][index])
            second = tuple(i for i in selected if rows[i]["bits"][index])
            if not first or not second:
                continue
            now = cost * sum(r["frequency"] for r in group)
            best = min(best, now+rec(first,left-duration)+rec(second,left-duration))
        return best
    return rec(tuple(range(len(rows))),time)


def check_minimal(rows, names, solve):
    chosen = [r for r in rows if r["name"] in names]
    assert solve(chosen) == INF
    for i in range(len(chosen)):
        assert solve(chosen[:i]+chosen[i+1:]) != INF


def portfolio():
    data = []

    def cost(inp, j, bought, scenarios=None):
        qs = [(idx,q["time"],q["cost"]) for idx,q in enumerate(inp["probes"])
              if set(q["requires"]) <= set(bought)]
        rows = j["scenarios"] if scenarios is None else scenarios
        return cheapest([dict(r, bits=r["answers"]) for r in rows], j["deadline"], qs,
                        lambda group:any(all(a in r["allow"] for r in group) for a in inp["actions"]))

    for _ in range(100):
        items = [dict(name=x,build=RANDOM.randrange(12)) for x in ("a","b")]
        probes = [dict(name=f"p{i}",actor="reader",time=RANDOM.randrange(1,4),cost=RANDOM.randrange(5),
                       requires=[a["name"] for a in items if RANDOM.randrange(3) == 1])
                  for i in range(RANDOM.randrange(5))]
        actions = ["accept","reject","defer"]
        jobs = []
        for i in range(RANDOM.randrange(1,4)):
            rows = [dict(name=str(j),answers=[bool(RANDOM.getrandbits(1)) for _ in probes],
                         allow=[a for a in actions if RANDOM.randrange(2)],frequency=RANDOM.randrange(5))
                    for j in range(RANDOM.randrange(1,7))]
            jobs.append(dict(name=f"job{i}",scenarios=rows,deadline=RANDOM.randrange(8)))
        inp = dict(title="test",jobs=jobs,probes=probes,actions=actions,artifacts=items)
        best = INF
        for flags in product([False,True], repeat=len(items)):
            enabled = [a for a,flag in zip(items,flags) if flag]
            total = sum(a["build"] for a in enabled)
            total += sum(cost(inp,j,[a["name"] for a in enabled]) for j in jobs)
            best = min(best,total)
        data.append((dict(kind="portfolio",input=inp),best))

    def expect(inp, out, expected):
        if expected == INF:
            assert out["status"] == "infeasible" and out["jobs"]
            for entry in out["jobs"]:
                j = next(j for j in inp["jobs"] if j["name"] == entry["job"])
                enabled = [a["name"] for a in inp["artifacts"]]
                check_minimal(j["scenarios"],entry["explanation"]["minimalConflict"],
                              lambda xs:cost(inp,j,enabled,xs))
            return
        assert out["status"] == "optimal" and out["total"] == expected
        built = {a["name"] for a in out["build"]}
        total = sum(a["build"] for a in inp["artifacts"] if a["name"] in built)
        assert len(inp["jobs"]) == len(out["jobs"])
        index = {q["name"]:i for i,q in enumerate(inp["probes"])}
        for j,sol in zip(inp["jobs"],out["jobs"]):
            for row,run in zip(j["scenarios"], sol["runs"],strict=True):
                node, elapsed, spend, path = sol["policy"], 0, 0, []
                while "ask" in node:
                    i = index[node["ask"]]
                    q = inp["probes"][i]
                    assert set(q["requires"]) <= built
                    path.append(q["name"])
                    elapsed += q["time"]
                    spend += q["cost"]*row["frequency"]
                    node = node[str(row["answers"][i]).lower()]
                assert node["return"] in row["allow"]
                assert elapsed == run["time"] <= j["deadline"] and spend == run["amount"]
                assert path == run["path"] and node["return"] == run["action"]
                total += spend
        assert total == expected
    check(data, expect)


def private():
    data = []
    joint = [list(a) for a in product(["off","on"],repeat=2)]

    def cost(inp, cases):
        rows = [dict(r, bits=[v=="yes" for v in r["views"]]) for r in cases]
        # All nonconstant bits on a binary view distinguish the same two inputs.
        qs = [(i,r["time"],r["cost"]) for i,r in enumerate(inp["actors"])]

        def works(group):
            for local in product(inp["actions"],repeat=4):
                if all([local[r["bits"][0]],local[2+r["bits"][1]]] in r["allow"] for r in group):
                    return True
            return False
        return cheapest(rows,inp["deadline"],qs,works)

    for _ in range(80):
        actors = [dict(name=x,time=RANDOM.randrange(1,4),cost=RANDOM.randrange(5)) for x in ("A","B")]
        views = ["no","yes"]
        cases = [dict(name=str(i),views=vw,frequency=RANDOM.randrange(5),
                      allow=[a for a in joint if RANDOM.randrange(2)])
                 for i,vw in enumerate(product(views,repeat=2))]
        inp = dict(title="test",deadline=RANDOM.randrange(7),actors=actors,
                   actions=["off","on"],signals=views,scenarios=cases)
        data.append((dict(kind="team",input=inp),cost(inp,cases)))

    def expect(inp, out, best):
        if best==INF:
            assert out["status"]=="infeasible"
            check_minimal(inp["scenarios"], out["explanation"]["minimalConflict"],lambda xs:cost(inp,xs))
            return
        assert out["status"] == "optimal" and best == out["total"]
        total = 0
        for s,run in zip(inp["scenarios"],out["runs"],strict=True):
            node,clock,transcript = out["policy"],0,[]
            while "speaker" in node:
                i = out["order"].index(node["speaker"])
                who = inp["actors"][i]
                clock += who["time"]
                total += who["cost"]*s["frequency"]
                bit = node["send"][s["views"][i]]
                transcript.append(dict(speaker=who["name"],bit=bit))
                node = node[str(bit).lower()]
            chosen = [node["localActions"][name][s["views"][i]] for i,name in enumerate(out["order"])]
            assert chosen == run["actions"] and chosen in s["allow"]
            assert clock == run["time"] <= inp["deadline"]
            assert run["transcript"] == transcript
        assert total == best
    check(data,expect)


def frontier():
    data=[]
    rng=random.Random(4747)
    labels=['no','yes']
    joint=[list(x) for x in product(['keep','drop'],repeat=2)]
    for _ in range(130):
        w=dict(title='front',deadline=rng.randrange(7),actors=[dict(name=a,time=rng.randrange(1,4),cost=4) for a in ['a','b']],
               signals=labels,actions=['keep','drop'],scenarios=[])
        for i,views in enumerate(product(labels,repeat=2)):
            w['scenarios'].append(dict(name=str(i),views=views,allow=[a for a in joint if rng.randrange(2)],frequency=1))
        accounts=[]
        for i in range(rng.randrange(1,5)):
            peak=bool(rng.randrange(2))
            accounts.append(dict(name=str(i),peak=peak,charges=[rng.randrange(7) for _ in range(2)],
                                 frequencies=[] if peak else [rng.randrange(4) for _ in range(4)]))
        caps=[rng.randrange(18) for _ in accounts]
        problem=dict(work=dict(team=w,caps=caps,meters=accounts),commonScale=True)
        # Enumerate all reduced 2-worker communication trees explicitly.
        # For binary signals the second question, if any, asks the other worker.
        def accept(indices):
            return any(all([fn[2*j+labels.index(x)] for j,x in enumerate(w["scenarios"][i]["views"])]
                          in w["scenarios"][i]["allow"] for i in indices) for fn in product(w["actions"],repeat=4))
        def score(paths):
            def measure(m):
                counts=[sum(m["charges"][j] for j in path) for path in paths]
                if m["peak"]: return max(counts)
                return sum(a*b for a,b in zip(counts,m["frequencies"],strict=True))
            return tuple(map(measure,accounts))
        vals=set()
        if accept(range(4)): vals.add(score([[]]*4))
        for who in range(2):
            for both in product([False,True],repeat=2):
                paths=[[who]+([1-who] if both[labels.index(z["views"][who])] else []) for z in w["scenarios"]]
                if any(sum(w["actors"][j]["time"] for j in path)>w["deadline"] for path in paths): continue
                groups=defaultdict(list)
                for i,path in enumerate(paths):
                    groups[tuple(w["scenarios"][i]["views"][j] for j in path)].append(i)
                if all(accept(g) for g in groups.values()): vals.add(score(paths))
        efficient={v for v in vals if not any(all(a<=b for a,b in zip(u,v,strict=True)) for u in vals-{v})}
        data.append((dict(kind='frontier',input=problem),efficient))
    def validate(problem,out,expected):
        work=problem["work"]
        team=work["team"]
        axes=work["meters"]
        assert len(out["frontier"])==len(expected)
        assert set(tuple(item["costs"]) for item in out["frontier"])==expected
        assert out["feasibleWithinCaps"]==any(z["withinCaps"] for z in out["frontier"])
        for option in out["frontier"]:
            assert option["withinCaps"]==all(c<=r for c,r in zip(option["costs"],work["caps"],strict=True))
            spent=[0]*len(axes)
            for j,case in enumerate(team['scenarios']):
                elapsed=0
                run=[0]*len(axes)
                node=option["protocol"]
                while "speaker" in node:
                    i=['a','b'].index(node["speaker"])
                    elapsed+=team["actors"][i]["time"]
                    for r,m in enumerate(axes): run[r]+=m["charges"][i]
                    node=node[str(node["send"][case["views"][i]]).lower()]
                assert elapsed<=team['deadline']
                assert [node['localActions'][n][case['views'][i]] for i,n in enumerate(['a','b'])] in case["allow"]
                for i,m in enumerate(axes):
                    spent[i]=max(spent[i],run[i]) if m['peak'] else spent[i]+run[i]*m["frequencies"][j]
            assert option["costs"]==spent
        if not expected:
            assert out["idealByAccount"] is None and out["unconstrainedRegret"] is None
        else:
            ideal=[min(col) for col in zip(*expected)]
            assert ideal==out["idealByAccount"]
            regret=lambda v:max(a-b for a,b in zip(v,ideal,strict=True))
            result=out["unconstrainedRegret"]
            assert tuple(result["costs"]) in expected and result["worstRegret"]==regret(result["costs"])==min(map(regret,expected))
    check(data,validate)


def capacity():
    """Conserved balances allow an independent finite greatest fixed point.
    Separately verify every edge and initial condition of positive certificates.
    """
    data=[]
    rng=random.Random(39901)
    def compute(w):
        n=sum(w["initial"])
        states={(m,i,n-i) for m in w["modes"] for i in range(n+1)}
        def transition(s,o):
            return (o["next"],*(a+e-p for a,e,p in zip(s[1:],o["earn"],o["spend"],strict=True)))
        live=states
        initial=(w["start"],*w["initial"])
        steps=0
        while initial in live:
            steps+=1
            nxt={s for s in live if any(q["mode"]==s[0] and all(transition(s,q[side]) in live for side in ["no","yes"])
                                       for q in w["jobs"])}
            if nxt==live: return None
            live=nxt
        return steps
    def check_edges(w,out,lose):
        if lose is not None:
            assert out["status"]=="unsustainable" and out["infeasibleByJob"]>=lose
            return
        assert out["status"]=="sustainable"
        rows=out["controller"]
        assert out["controllerBits"]==(len(rows)-1).bit_length()
        initial=rows[out["initialRow"]]
        assert initial['mode']==w["start"]
        le=lambda a,b:all(x<=y for x,y in zip(a,b,strict=True))
        assert le(initial["requires"],w["initial"])
        for i,r in enumerate(rows):
            assert r['id']==i
            assert not any(i!=s['id'] and s["mode"]==r["mode"] and le(s["requires"],r["requires"]) for s in rows)
            q,=[j for j in w["jobs"] if j["mode"]==r["mode"] and j["name"]==r["workflow"]]
            for b,side in [('false','no'),('true','yes')]:
                o=q[side]
                dest=rows[r[b]]
                after=[a+e-p for a,e,p in zip(r["requires"],o["earn"],o["spend"],strict=True)]
                assert dest['mode']==o["next"] and le(dest["requires"],after)
    for _ in range(180):
        n=rng.randrange(5)
        split=rng.randrange(n+1)
        modes=['a','b'][:rng.randrange(1,3)]
        w=dict(title='test',resources=['r','s'],modes=modes,start='a',initial=[split,n-split],jobs=[])
        def outcome():
            x=rng.randrange(-2,3)
            return dict(next=rng.choice(modes),earn=[max(0,x),max(0,-x)],spend=[max(0,-x),max(0,x)])
        for mode in modes:
            for j in range(rng.randrange(4)):
                w['jobs'].append(dict(name=str(j),mode=mode,no=outcome(),yes=outcome()))
        data.append((dict(kind="capacity",input=w),compute(w)))
    for name,lose in [('no-reserve',1),('alternate',None),('response',None),('resource-leak',31),
                      ('round-robin',None),('ledger',None)]:
        data.append((json.loads((ROOT/f"examples/{name}.json").read_text()),lose))
    check(data,check_edges)


def signals():
    """Compare controller sizes with small exhaustive transition searches.
    For a fixed transition table, infer every forced output. A single
    conflict makes that table impossible for every output function.
    """
    data=[]
    for n in range(9):
        for q in range(n+1):
            for r in range(n+1):
                req=dict(deferrals=n,lead=q,losses=r,includeTables=True)
                data.append((dict(kind="signals",input=req),None))
    def admissible(what,n,q,r,already):
        # The flag remembers whether the single lifetime loss was spent.
        z=(0,)*(n+1)
        if what in ("reliable","oneMissEver"):
            yield (1,)+z[1:],q,already
            if what=="oneMissEver" and not already:
                yield z,q,True
        else:
            for mask in range(1,1<<(r+1)):
                word=tuple((r-i+1 if what=="labeled" else 1) if mask>>i&1 else 0 for i in range(n+1))
                yield word,r,False
    def feasible(what,n,q,r,edges,letters,actions=None):
        work={(0,False)}
        seen=set()
        required={}
        while work:
            item=work.pop()
            if item in seen: continue
            seen.add(item)
            origin,spent=item
            for word,due,used in admissible(what,n,q,r,spent):
                i=origin
                for j,v in enumerate(word):
                    pos=i*letters+v
                    if required.setdefault(pos,j==due)!=(j==due): return False
                    if actions is not None and actions[pos]!=(j==due): return False
                    i=edges[pos]
                work.add((i,used))
        return True
    @lru_cache(None)
    def refute(what,n,q,r,m):
        letters=r+2 if what=="labeled" else 2
        if m and m**(letters*m)<=100000:
            for edges in product(range(m),repeat=letters*m):
                assert not feasible(what,n,q,r,edges,letters), (n,q,r,what,m,edges)
    def verify(req,out,_):
        n,q,r=req["deferrals"],req["lead"],req["losses"]
        assert out["initialState"]==0 and out["cycleLength"]==n+1 and out["noticeSlots"]==r+1
        for what,rows in out["tables"].items():
            edges=[]
            actions=[]
            for state,row in enumerate(rows):
                assert row["state"]==state
                steps=[row["absent"]]+(row["byLead"] if what=="labeled" else [row["present"]])
                assert len(steps)==(r+2 if what=="labeled" else 2)
                for s in steps:
                    assert 0<=s["next"]<len(rows)
                    edges.append(s["next"])
                    actions.append(s["fire"])
            assert feasible(what,n,q,r,edges,len(steps),actions)
            assert out[what]==dict(states=len(rows),bits=(len(rows)-1).bit_length())
            if n<=4:
                refute(what,n,q if what in ("reliable","oneMissEver") else 0,
                       r if what in ("labeled","unlabeled") else 0,len(rows)-1)
    check(data,verify)


def partitions():
    """Enumerate every composition, including non-balanced ones."""
    def split(n):
        if n==0:
            yield ()
        for i in range(1,n+1):
            for tail in split(n-i):
                yield (i,*tail)
    data=[]
    for n in range(11):
        for cap in range(int(n>0),n+3):
            for fee in [0,1,4,8,9,21,35,106]:
                def score(xs):
                    return sum(2**i-1 for i in xs) + max(0,len(xs)-1)*fee
                best=min(score(xs) for xs in split(n) if len(xs)<=cap)
                data.append((dict(kind="checkpoints",input=dict(components=n,maxBlocks=cap,boundaryCost=fee)),best))

    def validate(q,out,best):
        xs=out["blocks"]
        assert sum(xs)==q["components"] and len(xs)<=q["maxBlocks"] and all(i>0 for i in xs)
        assert sum(2**i-1 for i in xs)==out["commands"]
        assert out["total"]==best==out["commands"]+max(0,len(xs)-1)*q["boundaryCost"]
    check(data,validate)


def dynamic():
    data=[]
    for _ in range(130):
        worlds=[f"w{i}" for i in range(RANDOM.randrange(1,5))]
        moves=[dict(name=f"m{i}",actor="guide",time=RANDOM.randrange(1,6)) for i in range(RANDOM.randrange(1,4))]
        acts=["start","stop"]
        states=[]
        for name in worlds:
            row=dict(name=name,allow=[a for a in acts if RANDOM.randrange(3)==0],edges=[])
            for command in moves:
                edge={"move":command["name"]}
                for key in ("no","yes"):
                    edge[key]=[w for w in worlds if RANDOM.randrange(4)==0]
                if edge["yes"] or edge["no"]:
                    row["edges"].append(edge)
            states.append(row)
        w=dict(title="random graph",states=states,initial=RANDOM.sample(worlds,k=RANDOM.randrange(1,len(worlds)+1)),
               moves=moves,actions=acts,deadline=RANDOM.randrange(8),includeController=True)
        data.append((dict(kind="dynamic",input=w),None))

    def validate(w,out,_):
        # Mark closed components directly, then tighten finite values.
        ids=[s["name"] for s in w["states"]]
        states={s["name"]:s for s in w["states"]}
        actions={m["name"]:m["time"] for m in w["moves"]}
        subs=[frozenset(v for v,b in zip(ids,bits) if b)
              for bits in product([0,1], repeat=len(ids))]
        zero={s:set(w["actions"]).intersection(*(set(states[x]["allow"]) for x in s)) for s in subs}

        def next_edges(s):
            for name,time in actions.items():
                edges = [edge for x in s for edge in states[x]["edges"] if edge["move"]==name]
                if s and len(edges)==len(s):
                    yield name,(time, *(frozenset(y for e in edges for y in e[k]) for k in ("no","yes")))
        choices={s:dict(next_edges(s)) for s in subs}
        safe=set(subs)
        opt={s:0 if zero[s] else INF for s in subs}
        changed=True
        while changed:
            changed=False
            for s in subs:
                if not zero[s] and s in safe and all(l not in safe or r not in safe for _,l,r in choices[s].values()):
                    safe.remove(s)
                    changed=True
                for t,l,r in choices[s].values():
                    cost=t+max(opt[l],opt[r])
                    if cost<opt[s]:
                        opt[s]=cost
                        changed=True

        initial=frozenset(w["initial"])
        assert out["canStaySafe"]==(initial in safe)
        rows={frozenset(r["possible"]):r for r in out["safetyController"]}
        assert set(rows)==safe-{frozenset()}
        for s,row in rows.items():
            if "move" in row:
                time,l,r=choices[s][row["move"]]
                assert l in safe and r in safe
                assert frozenset(row["false"])==l and frozenset(row["true"])==r
            else:
                assert row["return"] in zero[s]

        def replay(s,node):
            if not s:
                assert node is None
                return 0
            assert set(node["possible"])==s
            if "return" in node:
                assert node["return"] in zero[s]
                return 0
            time,l,r=choices[s][node["move"]]
            assert node["time"]==time
            return time+max(replay(l,node["false"]),replay(r,node["true"]))

        best=opt[initial]
        if best==INF:
            assert out["status"]=="no finite completion" and out["policy"] is None and out["minimum"] is None
        else:
            assert best==out["minimum"]==replay(initial,out["policy"])
            assert out["status"]==("late" if best>w["deadline"] else "on time")
    check(data,validate)


def rolling():
    data=[]
    for n in range(1,8):
        # Refine the partition of raw windows by both possible continuations.
        # This uses no closed form and no structural knowledge of threshold sets.
        for mask in range(1,1<<n):
            cut=[k for k in range(n,0,-1) if mask>>(k-1)&1]
            q=dict(window=n,thresholds=cut)
            alphabet=range(1<<n)
            current=[sum(x.bit_count()>=k for k in cut) for x in alphabet]
            while True:
                index={}
                newer=[]
                for x in alphabet:
                    key=(current[x],current[x>>1],current[(x>>1)|(1<<(n-1))])
                    newer.append(index.setdefault(key,len(index)))
                if len(index)==len(set(current)):
                    break
                current=newer
            data.append((dict(kind="rolling",input=q),len(index)))

    def verify(q,out,states):
        from math import comb
        n=q["window"]
        assert int(out["standaloneStates"])==states==int(out["minimumPublicRecords"])
        cuts=[n+1]+q["thresholds"]+[0]
        rounds=max(a-b for a,b in zip(cuts,cuts[1:]))
        assert out["roundsAtMinimum"]==rounds==out["waitForFullWindow"]+1
        assert out["initialParallelReads"]==n+1-rounds
        assert out["standaloneBits"]==(states-1).bit_length()
        assert out["givenDeparturesBits"]==n.bit_length()
        assert out["departureSourceBits"]==out["allThresholdsBits"]==n
        for entry,k in zip(out["separate"],q["thresholds"],strict=True):
            assert entry["threshold"]==k and int(entry["states"])==comb(n+1,k)
            assert entry["persistentBits"]==(comb(n+1,k)-1).bit_length()
    check(data,verify)


def migrate():
    """Compute each future response table over ALL prefixes directly.
    At send time the future stream is unknown. Two windows conflict if
    either can give different reports on the same future sequence.
    """
    data=[]
    bits=lambda states:(states-1).bit_length()
    for n in range(0,6):
        windows=range(1<<n)
        cuts=lambda mask:[k for k in range(n,0,-1) if mask>>(k-1)&1]
        # Earlier arrival subtrees successively omit their root display.
        table={}
        for mask in windows:
            keys=cuts(mask)
            initial=[sum(x.bit_count()>=k for k in keys) for x in windows]
            for age in reversed(range(n+1)):
                # A full replacement depends solely on the future.
                if age==n:
                    signature=initial if n==0 else initial[:]
                else:
                    signature=[(initial[x],signature[x>>1],signature[(x>>1)|(1<<(n-1))]) for x in windows]
            table[mask]=[signature]
            for age in range(1,n+1):
                # Only reports at this age and later. The arrival word
                # appears in every order and the same order for each x.
                table[mask].append([tuple(signature[(x>>age)|(w<<(n-age))]
                                           for w in range(1<<age)) for x in windows])
        def width(a,c,t):
            cells=defaultdict(set)
            for old,new in zip(table[a][0],table[c][t]):
                cells[old].add(new)
            return max(map(len,cells.values()))
        all_mask=(1<<n)-1
        full={a:[bits(width(a,all_mask,t)) for t in range(n+1)] for a in windows}
        count=lambda mask:bits(len(set(table[mask][0])))
        for a,c in product(windows,repeat=2):
            labels=width(a,c,0)
            curve=[bits(width(a,c,t)) for t in range(n+1)]
            for t in range(n+2):
                b=(a+c+t)%(n+2)
                earliest=lambda values:next(i for i,v in enumerate(values) if v<=b)
                q=dict(window=n,fromThresholds=cuts(a),toThresholds=cuts(c),extraBits=b,waitEvents=t)
                e=dict(window=n,oldBits=count(a),freshTargetBits=count(c),freshBothBits=count(a|c),
                       immediateLabels=str(labels),immediateBits=bits(labels),bitsAfterWait=curve[min(n,t)],
                       earliestAtBudget=earliest(curve),readyAtBudget=earliest(curve)<=t,
                       earliestWithoutHandoff=curve.index(0),fullHistory=dict(
                           immediateBits=full[a][0],bitsAfterWait=full[a][min(n,t)],
                           earliestAtBudget=earliest(full[a]),readyAtBudget=earliest(full[a])<=t,
                           bestGapWithAsManyCutoffs=min(full[m][0] for m in windows if m.bit_count()<=a.bit_count())))
                data.append((dict(kind="migrate",input=q),e))
    def verify(q,out,e):
        assert out==e
    check(data,verify)


def context():
    data=[]
    for _ in range(150):
        labels=[str(i) for i in range(RANDOM.randint(1,11))]
        events=[f"key{j}" for j in range(RANDOM.randint(0,4))]
        states=[dict(name=i,display=str(RANDOM.randrange(3)),
                     targets=RANDOM.choices(labels,k=len(events))) for i in labels]
        data.append((dict(kind="context",input=dict(title="random",states=states,events=events)),None))

    def verify(q, out, _):
        from collections import deque
        states={s["name"]:s for s in q["states"]}
        events=q["events"]
        def distance(a,b):
            seen={(a,b)}
            todo=deque([(a,b,0)])
            while todo:
                i,j,m=todo.popleft()
                if states[i]["display"]!=states[j]["display"]:
                    return m
                for u,v in zip(states[i]["targets"],states[j]["targets"]):
                    if (u,v) not in seen:
                        seen.add((u,v))
                        todo.append((u,v,m+1))
            return None
        groups={row["code"]:row for row in out["rules"]}
        rep={name:k for k,r in groups.items() for name in r["members"]}
        assert set(rep)==set(states) and sum(len(r["members"]) for r in groups.values())==len(states)
        assert len(groups)==out["contextStates"]
        assert out["persistentBits"]==(len(groups)-1).bit_length()
        assert out["visibleAnswers"]==len(set(s["display"] for s in states.values()))
        compared={}
        for item in out["challenges"]:
            i,j=item["fromCodes"]
            assert groups[i]["display"]==item["initialDisplay"]==groups[j]["display"]
            compared[frozenset((i,j))]=len(item["events"])
            for event in item["events"]:
                i,j=(groups[k]["nextCodes"][events.index(event)] for k in (i,j))
            assert [groups[k]["display"] for k in (i,j)]==item["finalDisplays"]
            assert i!=j and groups[i]["display"]!=groups[j]["display"]
        for a,sa in states.items():
            rule=groups[rep[a]]
            assert sa["display"]==rule["display"]
            assert [rep[j] for j in sa["targets"]]==rule["nextCodes"]
            for b in states:
                d=distance(a,b)
                assert (rep[a]==rep[b])==(d is None)
                if d:
                    assert compared[frozenset((rep[a],rep[b]))]==d
                    assert d+out["visibleAnswers"]<=len(groups)
    check(data,verify)


def relay():
    data=[]
    def fresh():
        return json.loads((ROOT/"examples/relay-trace.json").read_text())

    # All 15 partitions of (route, verdict) into observer labels.
    # A two-step mux with an uninformed publisher must ask the router,
    # then the selected worker. Both routes in one class block job two.
    for codes in product(range(4),repeat=4):
        if codes[0] or any(c>max(codes[:i])+1 for i,c in enumerate(codes) if i):
            continue
        spec = fresh()
        inp = spec["input"]
        ch = inp["shifts"][0]["channels"][-1]
        inp["shifts"][0]["channels"]=[ch]
        ch["observations"]=[str(codes[int(s["views"][0])*2+int(s["allow"][0][0]=="go")])
                            for s in inp["team"]["scenarios"]]
        data.append((spec,not set(codes[:2]) & set(codes[2:])))
    for amount in [0,1,2]:
        spec=fresh()
        spec["input"]["shifts"][0]["channels"][1]["price"]=[amount,0]
        data.append((spec,amount==0))
    for i in [0,1]:
        spec=fresh()
        spec["input"]["shifts"][i]["channels"]=[]
        data.append((spec,False))

    def verify(inp,out,live):
        assert (out["status"]=="sustainable")==live
        if not live:
            # Track all concrete balances in each public history without
            # assuming that their coordinatewise minima are attainable.
            @lru_cache(None)
            def can(h,phase,stocks):
                if not h:
                    return True
                shift=inp["shifts"][phase]
                for ch in shift["channels"]:
                    obs=ch["observations"]
                    labels=sorted(set(obs))
                    for reports in product([False,True],repeat=len(labels)):
                        emit=dict(zip(labels,reports))
                        # A correct second job can use either informed worker.
                        # Asking additional people cannot decrease expenses.
                        for payer in (range(2) if phase else [None]):
                            branches=defaultdict(set)
                            for j,row in enumerate(inp["team"]["scenarios"]):
                                if row["name"] not in shift["cases"]:
                                    continue
                                who=payer if phase else int(row["views"][0])
                                for stock in stocks:
                                    branches[emit[obs[j]]].add(tuple(
                                        stock[i]+shift["allowance"][i]-2*(who==i)-ch["price"][i]
                                        for i in range(2)))
                            if all(min(min(b) for b in sub)>=0 and can(h-1,1-phase,tuple(sorted(sub)))
                                   for sub in branches.values()):
                                return True
                return False
            assert not can(out["infeasibleByJob"],0,(tuple(inp["initial"]),))
            return
        team=inp["team"]
        actors=[a["name"] for a in team["actors"]]
        shifts={sh["name"]:sh for sh in inp["shifts"]}
        rows=out["controller"]
        init=rows[out["initialRow"]]
        assert init["shift"]==inp["start"]
        assert all(r<=b for r,b in zip(init["requires"],inp["initial"],strict=True))
        for idx,row in enumerate(rows):
            assert idx==row["id"]
            sh=shifts[row["shift"]]
            ch=next(c for c in sh["channels"] if c["name"]==row["source"])
            assert set(ch["observations"])==set(row["report"])
            for j,world in enumerate(team["scenarios"]):
                if world["name"] not in sh["cases"]:
                    continue
                clock=0
                balance=[r+a-c for r,a,c in zip(row["requires"],sh["allowance"],ch["price"],strict=True)]
                node=row["protocol"]
                while "speaker" in node:
                    i=actors.index(node["speaker"])
                    clock+=team["actors"][i]["time"]
                    balance=[b-c for b,c in zip(balance,inp["perMessage"][i],strict=True)]
                    node=node[str(node["send"][world["views"][i]]).lower()]
                outcome=[node["localActions"][a][world["views"][i]] for i,a in enumerate(actors)]
                assert clock<=team["deadline"] and outcome in world["allow"]
                bit=row["report"][ch["observations"][j]]
                nxt=rows[row[str(bit).lower()]]
                assert nxt["shift"]==sh["next"]
                assert all(r<=b for r,b in zip(nxt["requires"],balance,strict=True))
    check(data,verify)


def routing():
    data=[]
    for k,r,c in product(range(1,6),range(7),[1,2,3]):
        # Enumerate all encoders, including wasteful encoders.
        largest=min(max(tags.count(j) for j in range(c)) for tags in product(range(c),repeat=k))
        cheap=r*(k-largest)
        split=None
        if k==2:
            span=min(max(j-i for i in range(r+1) for j in range(i,r+1) if tags[i]==tags[j])
                     for tags in product(range(c),repeat=r+1))
            split=r-span
        for f in [0,r,max(cheap-1,0),cheap+1]:
            inp=dict(workers=k,units=r,messages=c,followUps=f,cycles=3)
            data.append((dict(kind="routing",input=inp),(cheap,split)))
    def verify(inp,out,expected):
        for key,goal in zip(["oneWorkerBilled","verdictAlone","splitBillBetweenTwoWorkers"],
                            [expected[0],0,expected[1]]):
            if goal is None:
                assert out[key] is None
                continue
            assert out[key]["maximumFollowUps"]==goal
            assert out[key]["necessaryAndSufficientStock"]==3*max(inp["followUps"]-goal,0)
        tags=out["oneWorkerBilled"]["reportByWorker"]
        assert len(tags)==inp["workers"] and max(tags)<inp["messages"]
        assert max(map(tags.count,tags))==out["oneWorkerBilled"]["largestGroup"]
    check(data,verify)


def framing():
    from math import comb
    data=[]
    def bits(k,n): return (comb(n+k-1,k-1)-1).bit_length()
    def costs(k,n,cap):
        # All ordered compositions of n with parts at most cap.
        if n==0:
            yield 0
        for i in range(1,min(n,cap)+1):
            for sub in costs(k,n-i,cap):
                yield bits(k,i)+sub
    for k,n,cap in product(range(1,6),range(11),range(1,9)):
        workers=list(map(str,range(k)))
        log=[workers[(i*i+3*i+cap)%k] for i in range(n)]
        data.append((dict(kind="framing",input=dict(workers=workers,assignments=log,maxFrame=cap)),
                     min(costs(k,n,cap))))
    def verify(inp,out,expected):
        log=list(inp["assignments"])
        k=len(inp["workers"])
        assert out["minimumBits"]==expected==sum(row["bits"] for row in out["schedule"])
        assert out["immediateBits"]==len(log)*bits(k,1)
        assert out["singleFrameBitsWithoutLimit"]==bits(k,len(log))
        for row in out["schedule"]:
            m=row["size"]
            assert 0<m<=inp["maxFrame"] and row["bits"]==bits(k,m)
            hist=[log[:m].count(w) for w in inp["workers"]]
            assert row["counts"]==hist and row["followUps"]==[m-x for x in hist]
            # Independent rank using blocks of zeros followed by delimiters.
            events_left=m
            rank=0
            for j,x in enumerate(hist[:-1]):
                events_left-=x
                rank+=comb(events_left+k-2-j,k-1-j)
            assert rank==row["packetValue"]<2**row["bits"]
            log=log[m:]
        assert not log
    check(data,verify)


def checks():
    from itertools import combinations
    from math import ceil
    data=[]
    for _ in range(200):
        n=RANDOM.randrange(1,8)
        den=RANDOM.choice([1,2,3,10])
        times=[RANDOM.randrange(1,11) for i in range(n)]
        goals=[RANDOM.randrange(den*sum(times)+1) for i in range(n)]
        rows=[dict(name=str(i),time=t,target=h) for i,(t,h) in enumerate(zip(times,goals))]
        keep=bool(RANDOM.randrange(2))
        data.append((dict(kind="checks",input=dict(title="test",checks=rows,denominator=den,
                                                 preserveOrder=keep,includeOrders=True)),None))
    for path in (ROOT/"examples").glob("checks-*.json"):
        data.append((json.loads(path.read_text()),None))

    def solve_square(a,b):
        mat=[list(map(Fraction, row))+[Fraction(rhs)] for row,rhs in zip(a,b,strict=True)]
        for j in range(len(mat)):
            pivot=next((i for i in range(j,len(mat)) if mat[i][j]),None)
            if pivot is None:
                return None
            mat[pivot],mat[j]=mat[j],mat[pivot]
            mat[j]=[x/mat[j][j] for x in mat[j]]
            for i,row in enumerate(mat):
                if i!=j and row[j]:
                    mat[i]=[x-y*row[j] for x,y in zip(row,mat[j],strict=True)]
        return [row[-1] for row in mat]

    def vertices(times,goals):
        # Independent LP by enumerating possible active constraints.
        # Every feasible order can receive positive mass at a vertex.
        names=tuple(times)
        orders=list(permutations(names))
        def at(order,i):
            return sum(times[a] for a in order[:order.index(i)+1])
        answers={p:Fraction(0) for p in orders}
        for r in range(1,min(len(orders),1+len(times))+1):
            for support in combinations(orders,r):
                table={i:[at(p,i) for p in support] for i in times}
                for active in combinations(names,r-1):
                    weights=solve_square([[1]*r]+[table[i] for i in active],
                                         [1]+[goals[i] for i in active])
                    if weights is None or min(weights)<0:
                        continue
                    if any(sum(p*z for p,z in zip(weights,table[i]))>goals[i] for i in times):
                        continue
                    for p,z in zip(support,weights):
                        answers[p]=max(answers[p],z)
        return answers

    def verify(inp,out,_):
        den=inp["denominator"]
        times={x["name"]:x["time"] for x in inp["checks"]}
        goals={x["name"]:Fraction(x["target"],den) for x in inp["checks"]}
        groups=[s for i in range(1,len(times)+1) for s in combinations(times,i)]
        duration=lambda s:sum(times[x] for x in s)
        area=lambda s:Fraction(duration(s)**2+sum(times[i]**2 for i in s),2)
        slack=lambda s:sum(times[i]*goals[i] for i in s)-area(s)
        extra=max(0,max(ceil(-slack(s)*den/duration(s)) for s in groups))
        assert Fraction(**out["minimumCommonIncrease"])==Fraction(extra,den)
        assert (out["status"]=="infeasible")==bool(extra)
        if extra:
            msg=out["conflict"]
            assert msg["required"]-msg["offered"]==-2*slack(msg["group"])*den>0
        else:
            assert out["conflict"] is None
        goals={i:g+Fraction(extra,den) for i,g in goals.items()}
        data=out["afterMinimumIncrease"]
        phases={frozenset(s) for s in groups if len(s)<len(times) and slack(s)==0}
        assert set(map(frozenset,data["mandatoryPrefixes"]))==phases

        def stats(draws):
            assert sum(w for _,w in draws)==1 and min(w for _,w in draws)>0
            avg=defaultdict(Fraction)
            for order,w in draws:
                assert sorted(order)==sorted(times)
                ticks=0
                for i in order:
                    ticks+=times[i]
                    avg[i]+=ticks*w
                assert ticks==out["allClearTime"]
            return avg
        draws=[(tuple(row["order"]),Fraction(**row["probability"])) for row in data["policy"]["draws"]]
        avg=stats(draws)
        for row in data["policy"]["times"]:
            i=row["check"]
            assert Fraction(**row["expected"])==avg[i]<=goals[i]==Fraction(**row["applied"])
        equal=out["ifTargetsWereUniform"]
        cycle=list(times)
        declared=[(cycle[j:]+cycle[:j],Fraction(**equal["startInListedCycle"][i]))
                  for j,i in enumerate(cycle)]
        assert set(stats(declared).values())=={Fraction(**equal["minimum"])}=={area(times)/duration(times)}
        if len(times)<=3:
            options=vertices(times,goals)
            for p,z in options.items():
                assert (z>0)==all(frozenset(p[:len(s)])==s for s in phases)
        if inp["preserveOrder"]:
            share=Fraction(**data["retainInputOrder"]["maximumShare"])
            assert share==sum(w for p,w in draws if p==tuple(times))
            if len(times)<=3:
                assert share==options[tuple(times)]
            if share<1:
                s=data["retainInputOrder"]["limitingGroup"]
                excess=sum(times[i]*duration(cycle[:cycle.index(i)+1]) for i in s)-area(s)
                assert excess>0 and share==slack(s)/excess
    check(data,verify)


def public():
    """Enumerate actual local partitions and adaptive conversations on three flags.

    At most four local values if no worker sees everything. A worker with
    all three flags can directly send the required result in one round.
    No cover or prefix formula is used to compute the expected records.
    """
    from itertools import combinations

    @lru_cache(None)
    def enum(xs):
        if not xs:
            return [()]
        out = []
        for p in enum(xs[1:]):
            out.append(((xs[0],),)+p)
            for i,g in enumerate(p):
                out.append(p[:i]+((xs[0],)+g,)+p[i+1:])
        return out

    @lru_cache(None)
    def votes(actor,worlds):
        seen=tuple(sorted({x & actor for x in worlds}))
        return [tuple(tuple(x for x in worlds if x & actor in block) for block in p)
                for p in enum(seen)]

    @lru_cache(None)
    def conversations(actors,worlds):
        options={(worlds,)}
        for actor in actors:
            more=set()
            for a in options:
                for b in votes(actor,worlds):
                    more.add(tuple(sorted(tuple(x for x in s if x in t)
                                   for s in a for t in b if not set(s).isdisjoint(t))))
            options=more
        options.discard((worlds,))
        return options

    @lru_cache(None)
    def optimum(actors,worlds,labels,d,private):
        if len({labels[x] for x in worlds})==1:
            return 1
        if not d:
            return INF
        if 7 in actors:
            return len({labels[x] for x in worlds})
        best=INF
        for sub in conversations(actors,worlds):
            if private and sum(len({labels[x] for x in g}) for g in sub)!=len({labels[x] for x in worlds}):
                continue
            cost=sum(optimum(actors,g,labels,d-1,private) for g in sub)
            best=min(best,cost)
        return best

    scenarios=[]
    worlds=tuple(range(8))
    goals=tuple(int(bool(x)) for x in worlds)
    for length in (1,2,3):
        for actors in combinations(range(8),length):
            for split in ([1,2,4],[3,4],[1,6],[7]):
                names=['c0','c1','c2']
                def row(name,m):
                    return dict(name=name,checks=[s for i,s in enumerate(names) if (m>>i)&1])
                def depth(blocks):
                    labels=tuple(next((i for i,b in enumerate(blocks) if b&x),len(blocks)) for x in worlds)
                    return next((t for t in range(1,4) if optimum(actors,worlds,labels,t,True)<INF),None)
                for d in [1,2,3]:
                    case=dict(title='Independent protocol search',rounds=d,
                      actors=[row('reader-'+str(a),a) for a in actors],
                      stages=[row('part-'+str(x),x) for x in split])
                    scenarios.append((dict(kind='public',input=case),
                       (depth([1,2,4]),depth(split),optimum(actors,worlds,goals,d,False))))
    def verify(inp,out,expected):
        first,stage,binary=expected
        assert out['firstCheckOnly']['minimumRounds']==first
        assert out['firstStageOnly']['minimumRounds']==stage
        table={a['name']:set(a['checks']) for a in inp['actors']}
        raw=['c0','c1','c2']
        stages={a['name']:set(a['checks']) for a in inp['stages']}
        for key,target in [('firstCheckOnly',{i:{i} for i in raw}),('firstStageOnly',stages)]:
            pos=0
            for step in out[key]['ifStillGreen']:
                through=step['through']
                assert through>pos and step['checks']==list(target)[pos:through]
                assert all(target[name]<=table[step['actor']] for name in step['checks'])
                pos=through
            if pos<len(target):
                part=list(target)[pos]
                assert out[key]['firstUnseen']==part
                assert all(not target[part]<=items for items in table.values())
        got=out['yesOrNoWithMinimumDisclosure']
        if binary==INF:
            assert got['status']=='infeasible'
            return
        assert got['minimumPublicRecords']==binary
        assert got['strictlyBinaryPossible']==(binary==2)
        transcript=set()
        for x in worlds:
            public=[]
            for batch in got['ifStillGreen']:
                votes=tuple(any(x&(1<<i) and raw[i] in table[a] for i in range(3)) for a in batch)
                public.append(votes)
                if any(votes): break
            assert bool(x)==any(public[-1])
            transcript.add(tuple(public))
        assert len(transcript)==binary
    check(scenarios,verify)


def batches():
    """Partition full assignments by every subset of new replies.
    No binomial coefficients or count-state memoization in the reference."""
    data=[]
    for n in range(6):
        for v in product(range(2),repeat=n+1):
            if v[0]: continue  # complements have the same change points
            table=tuple(v[x.bit_count()] for x in range(1<<n))
            @lru_cache(None)
            def opt(xs,d):
                if len({table[x] for x in xs})==1: return 1,0
                if not d: return INF,0
                best=(INF,0)
                for mask in range(1<<n):
                    buckets=defaultdict(list)
                    for x in xs: buckets[x&mask].append(x)
                    t=sum(opt(tuple(group),d-1)[0] for group in buckets.values())
                    best=min(best,(t,mask.bit_count()))
                return best
            ks=[k for k in range(n,0,-1) if v[k]!=v[k-1]]
            counts=[opt(tuple(range(1<<n)),d)[0] for d in range(n+1)]
            fast=counts.index(counts[-1])
            for d in range(0 if not ks else 1,n+2):
                q=dict(title='symmetric',checks=n,rounds=d,includePolicy=True)
                if d%2: q.update(thresholds=ks)
                else: q.update(labels=list(map(str,v)))
                active=min(fast,d)
                todo=[(n,0)] if active else []
                plan={}
                for r in range(active,0,-1):
                    other=set()
                    for m,j in todo:
                        xs=tuple((x<<(n-m))|((1<<j)-1) for x in range(1<<m))
                        c,b=opt(xs,r)
                        plan[(r,m,j)]=c,b
                        if c>1: other.update((m-b,j+t) for t in range(b+1))
                    todo=other
                data.append((dict(kind='batches',input=q),(ks,counts,fast,active,plan)))
    def verify(inp,out,expected):
        ks,counts,fast,r,plan=expected
        assert out["thresholds"]==ks and int(out["unlimitedRecords"])==counts[-1]
        assert out["roundsAtMinimum"]==fast and out["roundsUsed"]==r
        assert int(out["minimumPublicRecords"])==counts[r]
        assert out["indexBits"]==(counts[r]-1).bit_length()
        assert [(row["rounds"],int(row["records"]),row["indexBits"]) for row in out["curve"]]==[
            (i,counts[i],(counts[i]-1).bit_length()) for i in range(1,r+1)]
        assert len(out["policy"])==len(plan)
        assert {(row["roundsLeft"],row["remaining"],row["positives"]):
                (int(row["records"]),row["nextBatch"]) for row in out["policy"]}==plan
    check(data,verify)

    # Enumerate 4,096 assignments for every two-stage commitment.
    def number(first,second):
        records=set()
        for x in range(4096):
            k=0
            record=[]
            for b in (first,second,lambda _:12-k):
                hits=(x&((1<<k)-1)).bit_count()
                if hits>=4 or hits+12-k<4: break
                m=b(hits)
                record.append((x>>k)&((1<<m)-1))
                k+=m
            records.add(tuple(record))
        return len(records)
    assert min(number(lambda _:i,lambda _:j) for i in range(13) for j in range(13-i))==1030
    assert number(lambda _:8,lambda _:2)==1030
    assert number(lambda _:8,lambda t:[2,3,3,2][t])==958


def refresh():
    """Search all two-round closed record partitions for n <= 4.
    For longer windows close each proposed first prefix under both
    transitions by iterative partition refinement on full windows."""
    def all_plans(n):
        best=1<<n
        windows=range(1<<n)
        for first in windows:
            tail=[i for i in windows if not i&first]
            prior=[i for i in windows if i&first==i]
            for masks in product(tail,repeat=len(prior)):
                receives=dict(zip(prior,masks))
                value=[x&(first|receives[x&first]) for x in windows]
                if value.count(0)>1: continue
                machine={}
                for x,s in enumerate(value):
                    z=(x<<1)%len(windows)
                    v=(value[z],value[(z+1)%len(windows)])
                    if machine.setdefault(s,v)!=v: break
                else: best=min(best,len(machine))
        return best
    data=[]
    for n in range(9):
        windows=range(1<<n)
        candidates=[]
        for b in range(n+1):
            mask=(1<<b)-1
            values=[(x&mask) or x for x in windows]
            while True:
                classes={}
                ids=[]
                for x,s in enumerate(values):
                    z=(x<<1)%len(windows)
                    state=(s,values[z],values[(z+1)%len(windows)])
                    ids.append(classes.setdefault(state,len(classes)))
                if len(classes)==len(set(values)): break
                values=ids
            candidates.append((len(classes),b,ids))
        count,first,ids=min(candidates)
        if n<=4: assert count==all_plans(n)
        one=min(2**k+2**(n-k)-1 for k in range(n+1))
        for x in windows:
            flags=[bool(x>>k&1) for k in range(n)]
            stream=[False]*(n+1)+[True,False,True,True,False,True,False]
            req=dict(title="rolling status",initialNewestFirst=flags,arrivals=stream)
            data.append((dict(kind="refresh",input=req),(one,count,first,ids)))
    codes=defaultdict(dict)
    def verify(q,out,expected):
        one,count,b,ids=expected
        n=len(q["initialNewestFirst"])
        a,z=out["futureVerdicts"],out["freshRecord"]
        assert out["window"]==n and z["initialBatch"]==b
        assert int(a["minimumPublicRecords"])==one and int(z["minimumPublicRecords"])==count
        assert a["indexBits"]==(one-1).bit_length() and z["indexBits"]==(count-1).bit_length()
        raw=q["initialNewestFirst"]
        for e,row in zip([None]+q["arrivals"],z["trace"],strict=True):
            if e is not None: raw=([e]+raw)[:n]
            x=sum((int(v)<<i) for i,v in enumerate(raw))
            shown=tuple(row["retainedNewestFirst"])
            assert row["allClear"]== (x==0) and shown==tuple(raw[:len(shown)])
            assert codes[n].setdefault(ids[x],shown)==shown
        assert len(codes[n])==len(set(codes[n].values()))
    check(data,verify)


def provenance():
    from itertools import combinations
    data=[]
    def clear(q):
        roots=q['sources']
        return [set(ds) for k in range(min(q['failures'],len(roots))+1)
                for ds in combinations(roots,k)]
    def works(q,mask):
        # Generate possible corrupted reports directly in {0,1}.
        # A single collision refutes recoverability. Only binary clean labels here.
        outputs={}
        for row in q["cases"]:
            for bad in clear(q):
                variants=[(val,) if not (bad&set(check["depends"])) else ('0','1')
                          for i,(check,val) in enumerate(zip(q["checks"],row["readings"]))
                          if mask>>i&1]
                for vals in product(*variants):
                    key=(frozenset(bad) if q["identified"] else None,vals)
                    if outputs.setdefault(key,row["decision"])!=row["decision"]:return False
        return True
    def price(q,mask):
        return sum(x["cost"] for i,x in enumerate(q['checks']) if mask>>i&1)
    rng=random.Random(992)
    for _ in range(220):
        n=rng.randrange(6)
        sources=list(map(str,range(rng.randrange(6))))
        checks=[dict(name=str(i),cost=rng.randrange(8),
                depends=[r for r in sources if rng.random()<0.36]) for i in range(n)]
        cases=[dict(name=str(j),decision=str(rng.randrange(3)),
                readings=[str(rng.randrange(2)) for _ in range(n)]) for j in range(4)]
        q=dict(title="bad evidence",sources=sources,checks=checks,cases=cases,
               failures=rng.randrange(4),identified=bool(rng.randrange(2)))
        best=min((price(q,k) for k in range(1<<n) if works(q,k)),default=INF)
        data.append((dict(kind="provenance",input=q),best))
    def verify(q,out,best):
        assert out["sourcesToRemove"]==q["failures"]*(1 if q["identified"] else 2)
        if best!=INF:
            assert out["status"]=="feasible"
            mask=sum(1<<int(x) for x in out["choose"])
            assert price(q,mask)==best==out["cost"] and works(q,mask)
        else:
            assert out["status"]=="impossible"
            l,r=[q["cases"][int(out[k])] for k in ["firstCase","secondCase"]]
            a,b=[set(out[k]) for k in ["badInFirst","badInSecond"]]
            assert a in clear(q) and b in clear(q) and (not q["identified"] or a==b)
            assert l["decision"]!=r["decision"]
            assert all(u==v or (a|b)&set(c["depends"]) for u,v,c in
                       zip(l["readings"],r["readings"],q["checks"]))
    check(data,verify)


def faults():
    """Solve the actual alternatives game on the full set of live worlds.
    Replay both possible answers at every reached node before checking it."""
    from itertools import combinations_with_replacement
    for n in range(3,7):
        names=[str(i) for i in range(n)]
        worlds=tuple(product(range(n),[False,True]))
        queries=list(combinations_with_replacement(range(n),2))
        def after(states,pair,answer):
            return tuple((i,t) for i,t in states if i not in pair or t==answer)
        @lru_cache(None)
        def value(states):
            if len({t for _,t in states})<2:return 0
            best=INF
            for q in queries:
                a,b=[after(states,q,r) for r in [False,True]]
                if states not in (a,b):best=min(best,1+max(value(a),value(b)))
            return best
        def problem(replies):
            return dict(kind='faults',input=dict(sources=names,replies=replies))
        level=[(problem([]),worlds)]
        while level:
            later=[]
            def verify(q,out,states):
                assert out["fixedChecks"]==n*(n-1)//2 and out["adaptiveLimit"]==value(worlds)
                assert out["remainingWorstCase"]==value(states)
                assert set(out["possibleIfTrue"])=={str(i) for i,t in states if t}
                assert set(out["possibleIfFalse"])=={str(i) for i,t in states if not t}
                assert [s["returned"] for s in out["trace"]]==q["replies"]
                if out["verdict"] is not None:
                    assert out["nextBypass"] is None and {t for _,t in states}=={out["verdict"]}
                else:
                    pair=list(map(int,out["nextBypass"]))
                    assert 1<=len(pair)<=2
                    for a in [False,True]:
                        child=after(states,pair,a)
                        assert child and value(child)<value(states)
                        later.append((problem(q["replies"]+[a]),child))
            check(level,verify)
            level=later


def agreement():
    """Brute-force installations, contract intact observation groups,
    and then enumerate the remaining degree of choice by component."""
    rng=random.Random(489)
    data=[]
    def optimal(q):
        groups=q["groups"]
        best,solutions=INF,set()
        for mask in range(1<<len(groups)):
            fee=sum(g['cost'] for i,g in enumerate(groups) if mask>>i&1)
            if fee>best or any(mask>>i&1 and not g["editable"] for i,g in enumerate(groups)):continue
            components=[{x} for x in q["cases"]]
            for i,g in enumerate(groups):
                if mask>>i&1:continue
                s=set(g["members"])
                if s:
                    parts=[x for x in components if x&s]
                    components=[x for x in components if not x&s]+[set().union(*parts)]
            for levels in product([False,True],repeat=len(components)):
                yes=frozenset().union(*(c for c,b in zip(components,levels) if b))
                if not set(q["required"])<=yes or set(q["forbidden"])&yes:continue
                if fee<best: best,solutions=fee,set()
                solutions.add(yes)
        return best,solutions
    for _ in range(210):
        cases=list(map(str,range(1+rng.randrange(6))))
        groups=[dict(name="G"+str(j),cost=rng.randrange(4),editable=rng.random()<0.7,
            members=[x for x in cases if rng.random()<0.43]) for j in range(rng.randrange(7))]
        q=dict(title="overlap",cases=cases,required=[x for x in cases if rng.random()<0.4],
            forbidden=[x for x in cases if rng.random()<0.3],groups=groups)
        data.append((dict(kind="agreement",input=q),optimal(q)))
    def verify(q,out,expected):
        best,solutions=expected
        if best==INF:
            assert out["status"]=="impossible"
            return
        assert out["minimum"]==best and out["optimalPolicies"]==len(solutions)
        low,high=frozenset.intersection(*solutions),frozenset.union(*solutions)
        assert set(out["flexible"])==high-low
        for target,verdict in [('conservative',low),('permissive',high)]:
            assert verdict in solutions and set(out[target]["positive"])==verdict
            assert out[target]["split"]==[g["name"] for g in q["groups"]
                                    if set(g["members"])&verdict and set(g["members"])-verdict]
    check(data,verify)



def design():
    """Compare against concrete damaged bit reports and direct product reachability.
    This checker does not use the 2t theorem, the label table, or the Lean planner."""
    seed=random.Random(732)
    data=[]
    def benchmark(job):
        roots=job["sources"]
        cases=job["states"]
        arts=job["artifacts"]
        names=[s["name"] for s in cases]
        n=len(cases)
        transitions=[[names.index(t) for t in s["next"]] for s in cases]
        seen={(x,y):{(x,y)} for x in range(n) for y in range(n)}
        for pos,cloud in seen.items():
            todo=list(cloud)
            while todo:
                x,y=todo.pop()
                for successor in zip(transitions[x],transitions[y]):
                    if successor not in cloud:
                        cloud.add(successor)
                        todo.append(successor)
        # For binary labels, two arbitrary corruptions that collide can always
        # choose an already present symbol. Enumerate every permitted report.
        per_role=[]
        for r in job["readers"]:
            grid=[]
            for case in range(n):
                entries=set()
                for bad in product([False,True],repeat=len(roots)):
                    if sum(bad)>job["failures"]:continue
                    broken={s for s,b in zip(roots,bad) if b}
                    possible=[(["0","1"] if broken.intersection(a["depends"]) else [a["values"][case]])
                              if r in a["readers"] else [""] for a in arts]
                    entries.update((bad if job["identified"] else (),values) for values in product(*possible))
                grid.append(entries)
            per_role.append(grid)
        best=INF
        solutions=set()
        for p in product(*(s["allow"] for s in cases)):
            future={(x,y) for (x,y),cloud in seen.items() if all(p[s]==p[t] for s,t in cloud)}
            count=sum(all((y,x) not in future for y in range(x)) for x in range(n))
            b=(count-1).bit_length()
            if b>job["maxBits"]:continue
            for mask in product([False,True],repeat=len(arts)):
                ids=[i for i,yes in enumerate(mask) if yes]
                cost=sum(arts[i]["fee"] for i in ids)+job["perBit"]*b
                if cost>best:continue
                good=True
                for grid in per_role:
                    reduced=[{(tag,tuple(vals[i] for i in ids)) for tag,vals in row} for row in grid]
                    if any(reduced[x]&reduced[y] and (x,y) not in future for x in range(n) for y in range(x)):
                        good=False
                        break
                if not good:continue
                if cost<best:best,solutions=cost,set()
                solutions.add((p,tuple(arts[i]["name"] for i in ids),b,count))
        return best,solutions
    for j in range(280):
        n=seed.randint(1,5)
        labels=[f"x{x}" for x in range(n)]
        readers=["A","B"][:seed.randint(1,2)]
        sources=["paper","gauge","assumption"]
        events=["expire","advance"][:seed.randint(0,2)]
        states=[dict(name=x,allow=seed.choice([[True],[False],[False,True]]),
                     next=[seed.choice(labels) for e in events]) for x in labels]
        artifacts=[dict(name=f"m{i}",fee=seed.randint(0,6),
              readers=[r for r in readers if seed.random()<.82],
              depends=[r for r in sources if seed.random()<.27],
              values=[seed.choice(["0","1"]) for s in states]) for i in range(seed.randint(0,4))]
        w=dict(title="boot",states=states,events=events,readers=readers,sources=sources,artifacts=artifacts,
               failures=seed.choice([0,1,1,2]),identified=bool(seed.getrandbits(1)),
               maxBits=seed.randrange(4),perBit=seed.randrange(4))
        trials=[]
        for x,s in enumerate(states):
            for r in readers:
                faults=seed.sample(sources,w["failures"])
                v=[("!" if set(a["depends"]) & set(faults) else a["values"][x]) for a in artifacts]
                trials.append(dict(reader=r,identified=faults if w["identified"] else [],
                           values=v,events=events*3))
        data.append((dict(kind="design",input=dict(job=w,trials=trials)),benchmark(w)))
    def verify(q,result,expected):
        best,options=expected
        if best==INF:
            assert result["status"]=="impossible"
            return
        assert result["status"]=="feasible" and result["total"]==best
        assert (tuple(row["action"] for row in result["assignments"]),tuple(result["installed"]),
                result["bitsPerReader"],result["states"]) in options
        w=q["job"]
        assigns={a["case"]:a["code"] for a in result["assignments"]}
        table={row["code"]:row for row in result["controller"]}
        assert len(table)==result["states"]
        for s,row in zip(w["states"],result["assignments"],strict=True):
            entry=table[row["code"]]
            assert entry["action"]==row["action"] and entry["onEvent"]==[assigns[t] for t in s["next"]]
        for j,(trial,run) in enumerate(zip(q["trials"],result["trials"],strict=True)):
            code=assigns[w["states"][j//len(w["readers"])]["name"]]
            path=[code]
            for e in trial["events"]:
                path.append(table[path[-1]]["onEvent"][w["events"].index(e)])
            assert run["path"]==path and run["actions"]==[table[k]["action"] for k in path]
    check(data,verify)


def invalid():
    bad = [
        dict(kind="latency",input=dict(first=[1],second=[],deadline=2,budget=0)),
        dict(kind="quorum",input=dict(window=3,threshold=1,budget=0,totals=[4],includeWitness=False)),
        dict(kind="joint",input=dict(tables=[[0,0]],predicate=[True],tolerance=0)),
        dict(kind="rate",input=dict(fixedWidth=2,widthPerCut=0,tolerance=4,initialWidth=1)),
        dict(kind="checkpoints",input=dict(components=2,maxBlocks=0,boundaryCost=1)),
        dict(kind="dynamic",input=dict(title="bad",states=[],initial=["ghost"],moves=[],actions=["stop"],
                                       deadline=0,includeController=False)),
        dict(kind="rolling",input=dict(window=10,thresholds=[5,4,4])),
        dict(kind="rolling",input=dict(window=10,thresholds=[2,3])),
        dict(kind="rolling",input=dict(window=10,thresholds=[0])),
        dict(kind="context",input=dict(title="bad",events=["save"],states=[dict(name="a",display="1",targets=["b"])])),
        dict(kind="migrate",input=dict(window=5,fromThresholds=[5],toThresholds=[6],extraBits=4,waitEvents=2)),
        dict(kind="migrate",input=dict(window=5,fromThresholds=[5,5],toThresholds=[3],extraBits=0,waitEvents=0)),
        dict(kind="signals",input=dict(deferrals=3,lead=4,losses=2,includeTables=True)),
        dict(kind="batches",input=dict(title="bad",checks=3,thresholds=[1],rounds=0,includePolicy=True)),
        dict(kind="batches",input=dict(title="bad",checks=3,labels=["0","1"],rounds=1,includePolicy=True)),
        dict(kind="batches",input=dict(title="bad",checks=3,thresholds=[1,1],rounds=1,includePolicy=True)),
        dict(kind="batches",input=dict(title="bad",checks=2,labels=["0"]*3,thresholds=[1],rounds=1,includePolicy=True)),
        dict(kind="refresh",input=dict(title="bad",initialNewestFirst=[True],arrivals=[0])),
        dict(kind="faults",input=dict(sources=["a","b"],replies=[])),
        dict(kind="faults",input=dict(sources=["a","b","c"],replies=[True]*4)),
        dict(kind="unknown",input={}),
        dict(kind="team", input=dict()),
    ]
    bad.extend([dict(kind="framing",input=dict(workers=["A"],assignments=["B"],maxFrame=1)),
                dict(kind="routing",input=dict(workers=0,units=0,followUps=0,messages=1,cycles=1))])
    for mode in range(6):
        item=json.loads((ROOT/"examples/design.json").read_text())
        h=item["input"]["job"]
        if mode==0:h["states"][0]["next"][0]="nowhere"
        if mode==1:h["states"][1]["allow"]=[False,False]
        if mode==2:h["artifacts"][0]["readers"].append("unknown")
        if mode==3:h["readers"]=[]
        if mode==4:item["input"]["trials"][0]["identified"]=["journal"]
        if mode==5:item["input"]["trials"][0]["values"].pop()
        bad.append(item)
    dep=json.loads((ROOT/"examples/roots.json").read_text())
    dep["input"]["checks"][0]["depends"].append("ghost")
    bad.append(dep)
    shape=json.loads((ROOT/"examples/roots.json").read_text())
    shape["input"]["cases"][0]["readings"].pop()
    bad.append(shape)
    badcell=json.loads((ROOT/"examples/agreement.json").read_text())
    badcell["input"]["groups"][0]["members"].append("unknown")
    bad.append(badcell)
    duplicate=json.loads((ROOT/"examples/public-recovery.json").read_text())
    duplicate['input']['stages'][1]['checks'].append('render')
    bad.append(duplicate)
    emptyStage=json.loads((ROOT/"examples/public-recovery.json").read_text())
    emptyStage['input']['stages'][0]['checks']=[]
    bad.append(emptyStage)
    zero=json.loads((ROOT/"examples/checks-2.json").read_text())
    zero["input"]["checks"][0]["time"]=0
    bad.append(zero)
    empty=json.loads((ROOT/"examples/checks-4.json").read_text())
    empty["input"]["denominator"]=0
    bad.append(empty)
    off = json.loads((ROOT/"examples/relay-trace.json").read_text())
    off["input"]["shifts"][1]["channels"][0]["observations"].pop()
    bad.append(off)
    mode = json.loads((ROOT/"examples/response.json").read_text())
    mode["input"]["jobs"][0]["yes"]["next"]="unknown"
    bad.append(mode)
    wrong = json.loads((ROOT/"examples/alternate.json").read_text())
    wrong["input"]["jobs"][0]["yes"]["earn"] = [1]
    bad.append(wrong)
    strange = json.loads((ROOT/"examples/price-gap.json").read_text())
    strange["input"]["work"]["meters"][0]["frequencies"] = [1,1]
    bad.append(strange)
    src = json.loads((ROOT/"examples/shared-2.json").read_text())
    src["input"]["actions"].append("hold")
    bad.append(src)
    other = json.loads((ROOT/"examples/rate.json").read_text())
    other["input"]["untrusted_typo"] = 7
    bad.append(other)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"invalid.json"
        for item in bad:
            path.write_text(json.dumps(item))
            p = subprocess.run([BIN,path], capture_output=True, text=True)
            assert p.returncode == 1 and p.stderr and not p.stdout, (item,p)
    return len(bad)


if __name__ == "__main__":
    for test in [example,matrices,serial,joint,scheduling,portfolio,private,frontier,capacity,signals,partitions,dynamic,rolling,migrate,context,relay,routing,framing,checks,public,batches,refresh,provenance,faults,agreement,design]:
        before = TOTAL
        test()
        print(f"{test.__name__} passed {TOTAL-before} cases")
    rejected = invalid()
    print(f"All {TOTAL} valid inputs passed. All {rejected} invalid inputs rejected.")
