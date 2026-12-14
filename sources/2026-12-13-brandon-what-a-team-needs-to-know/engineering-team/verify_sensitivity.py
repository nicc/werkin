"""Independent verification of the entire 173-run sensitivity sweep.
The three physical states have pairwise incompatible future responses.
Independently enumerate actually possible finite reading tuples.
No call to the Lean optimizer or to its Python driver.
"""
import json,itertools
if not __debug__: raise RuntimeError('Run with assertions enabled.')
from pathlib import Path
ROOT = Path(__file__).resolve().parent
items=json.loads((ROOT/"delegation/examples/design.json").read_text())['input']['job']
truth=json.loads((ROOT/"SENSITIVITY.json").read_text())
X=items['states'];V=items['artifacts'];R=items['readers']
n=len(V);allopts=tuple(range(n));U=(1<<n)-1
# Check the state lower bound directly. Every pair of states conflicts
# on an empty or one-event suffix for *every* permitted policy.
indices={s['name']:i for i,s in enumerate(X)}
for p in itertools.product(*(s['allow'] for s in X)):
 responses={tuple([p[i]]+[p[indices[name]] for name in s['next']]) for i,s in enumerate(X)}
 assert len(responses)==3
def alternatives(joint=(),extra=None,t=1):
    deps=[set(a['depends']) for a in V]
    for i in joint:deps[i].add('injected')
    roots=set().union(*deps)
    signatures=[]
    for r in R:
        cells=[]
        for x in range(3):
            outputs=set()
            for length in range(t+1):
              for failed in itertools.combinations(sorted(roots),length):
                possible=[]
                for i,a in enumerate(V):
                    if i!=extra and r not in a['readers']:possible.append([''])
                    elif deps[i].intersection(failed):
                        # If a collision uses a symbol outside this alphabet,
                        # both reports are corrupt. Substitute any common symbol.
                        possible.append(set(a['values']))
                    else:possible.append([a['values'][x]])
                outputs.update(itertools.product(*possible))
            cells.append(outputs)
        signatures.append(cells)
    prices={}
    for m in range(U+1):
        take=[i for i in allopts if (m>>i)&1]
        valid=True
        for sets in signatures:
            pr=[{tuple(line[i] for i in take) for line in cell} for cell in sets]
            if any(a&b for a,b in itertools.combinations(pr,2)):
                valid=False;break
        if valid:prices[m]=sum(V[i]['fee'] for i in take)+2*items['perBit']
    return prices
def opt(table,available):
    return min((v for k,v in table.items() if k&available==k),default=None)
P=alternatives()
S=[opt(P,m) for m in range(U+1)]
assert sum(q!=None for q in S)==truth['feasibleCatalogs']
assert S[-1]==truth['baseline']
assert sum(1 for price in P.values() if price==S[-1])==1
installed=next(m for m,v in P.items() if v==S[-1])
def submask(m):return [i for i in allopts if (m>>i)&1]
assert [submask(installed)]==truth['leastInstallations']
minimal=[submask(m) for m in P if not any(m!=k and m&k==k for k in P)]
assert sorted(minimal)==sorted(truth['minimalCatalogs'])
assert [S[U^(1<<i)] for i in allopts]==truth['dropOne']
for ij,v in truth['dropPairs'].items():
    assert S[U^sum(1<<int(i) for i in ij)]==v
pairs={};broken=[]
for i,j in itertools.combinations(allopts,2):
    prices=alternatives((i,j))
    v=opt(prices,U)
    if v!=S[-1]:pairs[f'{i}{j}']=v
    if opt(prices,installed)==None:broken.append(f'{i}{j}')
assert pairs==truth['newSharedSourceChangesOptimum']
assert broken==truth['newSharedSourceBreaksInstalledMenu']
assert [opt(alternatives(extra=i),U) for i in [0,1]]==truth['openToBothReaders']
assert not alternatives(t=2) and truth['twoSilentFailures']=='impossible'
print("Independent report enumeration passed for all 128 subsets, 42 joint-source cases, 2 permissions and 1 double-failure scenario.")
