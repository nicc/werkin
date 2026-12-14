# Three questions about the same stream

A team must decide whether four of twelve checks failed. Each check has a different owner. A release manager wants few public distinctions and a three-round deadline. A separate team wants to maintain that same verdict for a rolling set of the last twelve events. A third is asking how long it would take to switch that rolling monitor back to the full window.

**These problems share an exact parameter.** The rolling monitor needs 715 distinct states. With enough rounds, the release decision needs 715 distinct possible public records. The shortest public discussion attaining that minimum takes nine rounds. Reconstructing the full updated window from the minimal monitor alone takes eight new events. Keep three supplemental bits and the wait drops to five. A three-round deadline changes the minimum public record count to 958.

The statements are about three experiments on the same Boolean function. They do not require the twelve check owners to be the producers of successive stream events.

## Assumptions

The public experiment uses the [public channel model](Publicity.md). One Boolean flag per owner. Every combination possible. Simultaneous replies in each round. A sender can use its flag and all previous public replies. Everyone sees all messages, including silence. Local computation and message alphabets are unrestricted. Strategies are deterministic and must be exact. Count distinct transcripts across inputs. An index of a transcript can be shorter than the messages that produced it.

The [rolling experiment](Memory.md) has an arbitrary initial window and learns only arrivals. The oldest bit expires at each arrival. The monitor must answer now and forever. In the [migration experiment](Migration.md) the initial state preserves exactly the future distinctions needed by this monitor. When a side message is supplied, its author can see the initial full window. The goal after waiting is the *then current* full window.

## The common parameter

Let $f(j)$ be any label for $j$ positives in a window of size $n$. Mark positions $k$ between 1 and $n$ where $f(k-1)\ne f(k)$. Call the set of marks $K$ and let $g$ be the longest run of unmarked positions. Equivalently $g+1$ is the length of the longest constant interval of the label table on $0,\dots,n$.

1. **Content.** Let $C(n,K)$ be the minimum number of rolling states. It is also the minimum public record count with unrestricted rounds. Only adjacent changes matter. For example, “exactly one” and a three-way answer distinguishing zero, one and several have the same minimum. This extends to the entire deadline curve below.
2. **Time.** If the decision is nonconstant, at least $g+1$ rounds are necessary and sufficient to reach $C(n,K)$ records. A shortest attaining protocol reads $n-g$ flags simultaneously, then one at a time until the answer is determined. Constant decisions need one record and zero rounds.
3. **Change.** A side message of $b$ bits followed by $t$ arrivals suffices for the full current window exactly when $b+t\ge g$. Thus a nonconstant decision attains its minimum public record count in $b+t+1$ rounds iff that migration can succeed.

For a threshold $k$, $C=\binom{n+1}{k}$ and the shortest time at that minimum is $\max(k,n+1-k)$. For eleven misses among 10,000, the index needs 121 bits and the shortest time at minimum count is 9,990 rounds. Pre-reading eleven flags at once is safe. Thresholds one through eleven together retain the same bit width and delay, though their exact number of states is larger. At the other extreme parity changes everywhere. It needs a record for every assignment, and a single round suffices. The asymmetry comes from what the decision lets us forget.

For the proofs see [SymmetricOutput](../Delegation/SymmetricOutput.lean), [SymmetricMemory](../Delegation/SymmetricMemory.lean), [PublicMemory](../Delegation/PublicMemory.lean) and [ThreeClocks](../Delegation/ThreeClocks.lean). The statement `bridge` is an equivalence of feasibility questions. It does not turn public replies into side bits.

### Why the equality holds

Consider the newest flag. If there is a change point, an adversary can expire all other original flags and choose new arrivals so that this single flag tips the answer. Future behavior therefore determines it. After fixing the flag, shrink the window by one and shift the marks one step left on a positive. If the remaining label table is flat, stop. Otherwise recurse. This gives the canonical rolling state. A public discussion in newest-first order can obtain precisely this state, including when the same label recurs on disconnected ranges. [PublicScan](../Delegation/PublicScan.lean) proves equality of the partitions.

For the opposite bound, take any nonconstant public discussion. At its first varying message some participant has revealed its entire flag since it only had two possible values. Restrict the remaining work to each value of that flag. The resulting public records are disjoint, and the count-based decision has the same two subproblems whichever flag was chosen. This proves the bound without assuming an order or a decision-tree syntax. See [PublicPivot](../Delegation/PublicPivot.lean), [PublicSlice](../Delegation/PublicSlice.lean) and [PublicTree](../Delegation/PublicTree.lean).

At minimum size each of those subproblems must also attain its own minimum. If one branch becomes constant, a simultaneous second varying reply would split that branch unnecessarily. Following a longest plateau repeatedly forces serial rounds on at least one path. The initial batch in the construction groups positions that every branch will need before any suffix can be discarded. The detailed proof is in [PublicTight](../Delegation/PublicTight.lean), [PublicPause](../Delegation/PublicPause.lean), [PublicGaps](../Delegation/PublicGaps.lean), [PublicDelay](../Delegation/PublicDelay.lean) and [PublicSprint](../Delegation/PublicSprint.lean).

## The entire deadline curve

For $m$ unseen flags, $j$ positives so far and $d$ remaining rounds, write $P_d(m,j)$ for the smallest possible number of remaining public records. A constant residual decision costs one. For an active decision in the last round every remaining flag must be revealed, so the cost is $2^m$. For $d>1$,

$$
P_d(m,j)=\min_{0\le b\le m}\ \sum_{u=0}^{b}\binom{b}{u}P_{d-1}(m-b,j+u).
$$

Every varying sender is binary. A batch therefore separates *all* assignments to its newly revealed coordinates. Child policies with the same count can be shared, but the histories leading to them remain distinct. That explains the binomial coefficient. The lower bound even allows adaptive identities and arbitrary messages. The matching policy uses the next $b$ flags and replies with single bits. Zero width permits skipping a round.

The [specification](../Delegation/CountPolicy.lean) sums over both possibilities recursively. [CountBatch](../Delegation/CountBatch.lean) and [CountLower](../Delegation/CountLower.lean) prove necessity. [CountReplies](../Delegation/CountReplies.lean) and [CountUpper](../Delegation/CountUpper.lean) construct the protocol. [CountCache](../Delegation/CountCache.lean) and [CountTable](../Delegation/CountTable.lean) verify the tabulation used in the lab. Repeatedly add adjacent entries of a row to price all possible widths. This avoids enumerating the $2^n$ inputs.

### A whole index bit for one conditional choice

Run [adaptive-12](../examples/adaptive-12.json). For four failures among twelve checks,

| Rounds | Possible records at the optimum | Index bits |
|---:|---:|---:|
| 1 | 4,096 | 12 |
| 2 | 1,415 | 11 |
| 3 | 958 | 10 |
| 9 | 715 | 10 |

In three rounds, ask eight owners first. With zero or three positives, ask two more. With one or two, ask three more. With four or more, stop. In the last round reveal all remaining flags only if the decision is still open.

Fixing both initial widths in advance makes ten bits impossible. Even allowing the identities to adapt, early stopping once resolved and a free choice in the last round, there must be at least 1,030 records. [CountCalendar](../Delegation/CountCalendar.lean) states this policy restriction precisely, [CountFixed](../Delegation/CountFixed.lean) gives the general bound and [TenBits](../Delegation/TenBits.lean) checks the strict separation by kernel reduction. The [independent enumeration](../scripts/test_lab.py) also counts 1,030 for the ordinary 8, 2, 2 calendar. The Lean separation uses only the fixed lower bound.

Try [exactly one](../examples/exact-one.json) or [four of 64](../examples/four-64.json). For the latter, five rounds give 36,839,165 records or 26 index bits. This is the output of the checked algorithm on illustrative input. Public discussion can still require all 64 flags on the hardest path.

## Qualifications and related work

If one role can read multiple flags, use the [overlapping-view result](Publicity.md) for all-clear. For arbitrary update rules or order-sensitive outputs, use [future equivalence](Handoff.md) directly. For a record that itself has to be kept current, read [Renewal](Renewal.md). That requirement changes the optimum under a deadline.

The binomial expression has a close precedent. [Kowshik and Kumar, Theorem 2](https://arxiv.org/pdf/1105.1242#page=10) obtain its logarithm for amortized zero-error block communication of threshold functions in a broadcast network. The quantity here is the number of distinct single-instance transcripts, with a separate bound on synchronous rounds and a connection to incremental memory. We have not established priority for any of these formulas.
