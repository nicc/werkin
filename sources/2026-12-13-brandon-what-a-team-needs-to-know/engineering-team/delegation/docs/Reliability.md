# When release evidence loses the answer

A component team owns its counters, an incident lead owns the decision and an instrumentation engineer can add one more field. Which field should it be? Start by asking what the system-level promise means.

## A quorum of Boolean events

There are $H$ requests and $s$ services, one Boolean flag per service and request. A service may supply a membership test for a slow response, a missing response or a specific error class. Every service saw the same requests and each contributes at most one flag per request. A system miss occurs when at least $k$ flags are raised. Only the per-service totals $b_i$ reach the reviewer. Request IDs have been lost.

This is also a model for a product team. If the operational definition of a bad recovery is two or more of “missing record”, “truncated audio” and “wrong playback position”, separate counters can fail to establish the incidence of bad recovery. Whether that definition matches the human promise is a separate decision.

For valid counts in $[0,H]$, exactly $m$ misses are possible if and only if $0≤m≤H$ and

$$
km ≤ \sum_i \min(m,b_i),\qquad
(s+1-k)(H-m) ≤ \sum_i \min(H-m,H-b_i).
$$

The first condition counts flags available for the bad columns. The second counts clear cells available for the good columns. Necessity follows by counting. For sufficiency, target the first $m$ columns as misses. Within each service, place up to $m$ flags there, cyclically continuing where the previous service stopped. On the other $H-m$ columns, do the same with clear cells. Each row ends with its prescribed total. The cyclic construction distributes each kind of token so that every designated column gets enough. The proof handles thresholds of zero and above the number of services, and empty windows.

[Window](../Delegation/Window.lean) defines the observations. [Rotation](../Delegation/Rotation.lean) builds a witness. [Quorum](../Delegation/Quorum.lean) proves `Window.exact`. [Envelope](../Delegation/Envelope.lean) proves that every integer from the lowest to the highest possibility occurs. This is a deterministic statement about finite traces. There is neither an independence assumption nor an extrapolation to future traffic.

### Only two scans for the release verdict

Suppose the release allows at most $z$ misses. [Release](../Delegation/Release.lean) proves that the executable `fast` verdict agrees with the exact extremal calculation. Check whether $z+1$ bad columns can receive enough flags, then whether $H-z$ good columns can receive enough clears. The result can be one of three.

* **Pass** means every alignment fits the miss budget.
* **Fail** means every alignment exceeds it.
* **Align** means both outcomes are possible. `showConflict` returns two synthetic traces, one with exactly $z$ misses, the other with $z+1$. Both have precisely the supplied counters.

Five required services report 100 misses each in 10,000 shared requests. If a single flag constitutes system failure, the range is 100 to 500 misses. A budget of 99 certifies failure, 500 certifies success, and 150 requires more information. At a three-of-five threshold with totals 9,000, 40, 30, 20 and 10, the exact range is 0 to 50. The high-volume component cannot raise three flags on one request by itself.

A count outside the shared window or a mixture of sampled and unsampled populations violates the preconditions. Do not use this decision rule as a substitute for cohort validation. The goal is to request correlation evidence only when its absence affects the decision.

## Serial latency

Now each request has nonnegative integer durations $x_i$ on a serial path. Stage $i$ has a local budget $d_i$. Local counters count strict overruns $x_i>d_i$. The end-to-end budget is $\sum_i d_i$, and its miss event is $\sum_i x_i>\sum_i d_i$. Service durations must compose by addition in this model. Parallel fanout, queues, retries, missing stages and overlapping spans require the corresponding path semantics.

[Latency](../Delegation/Latency.lean) proves the worst possible number of total deadline violations is $\min(H,\sum_i b_i)$ for every fixed set of nonnegative stage budgets, given only local overrun counts. A construction attaining it sets every duration at budget or one unit above. With other durations, an early finish can absorb an overrun. The lower bound from the Boolean union no longer applies.

### Perfect local histograms plus late IDs still fail

Give two stages a budget of 100 time units each, over 10,000 requests. On the first 100 requests, stage A takes 200, 199, …, 101. Stage B takes 0, 1, …, 99. All sums are 200. On the remaining requests both stages take 100.

Keep stage A and cyclically shift stage B's first 100 samples to 1, 2, …, 99, 0. Now the first 99 requests total 201. The last of the 100 totals 101. All later requests are unchanged.

Every per-stage duration histogram agrees between these runs. Even the complete sets of request IDs with a local deadline violation agree. The first run has zero end-to-end violations, the second has 99. A trace schema logging only local threshold crossings can drop the evidence needed to explain the difference. A joint total or sufficiently aligned duration evidence would distinguish the runs.

[Pairing](../Delegation/Pairing.lean) parameterizes this construction. In a nonempty window of $H$ requests, if one pairing of two fixed histograms passes everywhere, at most $H-1$ can fail in another pairing. Otherwise the sum of all durations would have to grow. [Conservation](../Delegation/Conservation.lean) proves that bound. The construction attains it with no padding.

## A local deadline split can be complete

Suppose two teams provide exact, unpaired histograms of durations, represented as lists $X,Y$ including multiplicities. Let the deadline be $D$ and let $z<H$. Write $T_X(a)$ for the number of durations strictly over $a$. There is a precise criterion for safety against **every** pairing.

$$
\forall\text{ pairings},\; \#(x+y>D)≤z
\quad\Longleftrightarrow\quad
\exists a\in[0,D],\; T_X(a)+T_Y(D-a)≤z.
$$

The right side gives an implementable contract. A reviewer can verify the split using two counts once the split has been found. Finding it may require more information. A candidate $a$ only needs to range over zero and observed durations in $X$. Moving it down to the preceding observed duration leaves its tail count unchanged and helps the other service.

The dual test detects when even the best pairing cannot meet the target. Look for $a$ between 0 and $D+1$ such that

$$
\#(x<a)+\#(y<D+1-a)<H-z.
$$

The proof matches the largest candidate durations against one another in reverse order within a critical prefix. If the matching fails, the two offending order statistics witness a cut through which too few favorable pairs can pass. The same construction in increasing order handles the dual.

* [Matching](../Delegation/Matching.lean) proves the construction for any compatible ordering and monotone predicate.
* [Split](../Delegation/Split.lean) finds a deadline split or constructs a violating alignment. [Refute](../Delegation/Refute.lean) handles the opposite direction.
* [Serial](../Delegation/Serial.lean) implements `diagnose` with a checked explanation for every outcome. It explicitly handles different vector lengths and budgets allowing all requests to miss.

For example, histograms $[1,9]$ and $[1,9]$ with deadline 10 can pair as $(1,9),(9,1)$ and both pass, or as $(9,9),(1,1)$ and one fails. The service teams each provided enough to reproduce their own histogram completely.

This finite matching result has a close relative in the classical distributional question about a sum with fixed marginals. See [Makarov's article](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=3510&wshow=paper) and [Frank, Nelsen and Schweizer](https://link.springer.com/content/pdf/10.1007/BF00569989.pdf#page=1). Here the proof returns actual permutations of the inputs or integer cuts.

## A third component changes the contract

For $2d+1$ serial services each taking one unit on a single request and zero elsewhere, the end-to-end deadline is $d$. A violation needs at least $d+1$ spikes. There are enough spikes for one violation and too few for two. Align all spikes to attain one.

Any nonnegative integer allocation of the same deadline to individual services gives a positive budget to at most $d$ services. At least $d+1$ are left with zero budget, each reporting a local miss. The best split followed by a union bound reports $d+1$ possible misses when the window has at least that many requests. [ManyStages](../Delegation/ManyStages.lean) proves this unbounded ratio. At three stages and deadline one the exact answer is one and the best split gives two. Counting spikes jointly under the quorum rule recovers the sharp guarantee here.

The practical question is whether the interface between teams retains the conservation law. In this example it is “a failed request consumes at least $d+1$ spikes.” That statement makes a small, useful shared artifact.

## When additive prices lose a whole request

Three serial services report the following exact histograms. One request misses if its sum exceeds 8.

| Service | Six durations |
|---|---|
| A | 0, 1, 2, 3, 4, 6 |
| B | 0, 1, 2, 3, 4, 6 |
| C | 0, 1, 3, 3, 7, 8 |

With $n$ copies of each histogram the maximum possible miss count is

$$
6n - (n \bmod 2).
$$

So one copy permits only five misses. Two copies allow all twelve.

The proof is short. Total elapsed time is exactly nine per request on average. If every request misses, each sum must be exactly nine. Count occurrences of the value 1 at A and B. Each of the $n$ eights at C consumes exactly one such occurrence. Every remaining occurrence must come in a pair $(1,1,7)$. There are $2n$ occurrences in all. Thus $n$ must be even. Explicit six- and twelve-request witnesses establish the bound for odd and even cases by concatenation. See [Replication](../Delegation/Replication.lean) and [Price](../Delegation/Price.lean).

Now assign each individual duration at each service an arbitrary signed integer price. Suppose the sum of prices for any admissible triple pays at least $q>0$ for a miss and at least zero otherwise. The observed total price divided by $q$ is then a valid upper bound on misses. The prices may depend on the whole problem. But the twelve-request construction forces the price of one six-request histogram to be at least $6q$. No such certificate can prove the true bound of five. A common scaling can express rational prices.

This finding is specific to **separable prices for individual occurrences**. A mechanism allowing bundled constraints, cross-service terms or a global divisibility check is outside the impossibility theorem. The useful extra artifact here is the short parity argument. The underlying observations already contain the evidence. It takes a richer form of reasoning to use it.
