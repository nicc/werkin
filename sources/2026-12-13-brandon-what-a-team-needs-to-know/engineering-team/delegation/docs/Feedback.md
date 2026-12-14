# When should the team ask again?

Suppose product is choosing the point at which the app gives up on automatic recovery and offers a manual flow. Perhaps the decision owner accepts one delay and all shorter delays. Or an engineer needs the greatest load at which a fixed service build meets a latency bound on a controlled benchmark. In either case, an experiment at setting $q$ returns the bit $q≤x$ for some hidden integer threshold $x$.

This assumption is testable. Duplicate an item, change presentation order and check for reversals. Actual users can disagree. Faster and slower animation examples can have different aesthetics. Benchmarks can be noisy and performance may be nonmonotone. In those cases first change the question or the error model. The results below concern time and information under an explicit threshold assumption.

## One stable threshold

Ask a batch of $b$ questions about the same $x$. There are at most $b+1$ different answer vectors. Even for unsorted lists with duplicates, the count of positive replies suffices to reconstruct the full reply vector given the list. The count alone can be a good handoff artifact here. Discarding individual answers would hide evidence that the assumption failed in a real review.

With $r$ batches of sizes $b_i$, the exact number of consecutive candidates one can resolve is

$$
P = \prod_{i=1}^{r}(b_i+1).
$$

Choose the next cuts one remaining block apart. The answers tell you which block to subdivide next. The product is maximal with sizes differing by at most one given a total budget. Even allowing the size of each batch to depend on all previous answers does not beat the balanced allocation under a worst-case budget. Adapting *where* to place the cuts is essential to this construction. There is no assertion that precommitting the batch sizes minimizes average workload.

To identify one of 1,024 values exactly, the minimum totals for one, two, five and ten reviews are 1,023, 62, 15 and 10 comparisons respectively. See [Reviews](../Delegation/Reviews.lean), [Balance](../Delegation/Balance.lean) and [Dialogue](../Delegation/Dialogue.lean), especially `threshold_1024`.

## A frozen snapshot can expire while you study it

Every reply describes one snapshot. At deployment the target could be anywhere within $s$ units either side. The chosen setting must be within $t$ of *every* possible target. For a nonempty domain the exact condition is

$$
s≤t, \qquad n≤ P\,[2(t-s)+1].
$$

One setting can serve a whole interval of nominal inputs. Choose the center of that interval. If $s>t$ even exact knowledge of the entire snapshot fails. This includes signed target values near a boundary. Clipping the possible real states would change the problem.

Suppose six comparisons are available and each scheduled cycle ages the snapshot by one unit. Tolerance is four. To handle 81 nominal values, **exactly three cycles** work. A cycle is elapsed time whether it is used for review or left empty. If immediate early deployment is possible it must be allowed in the model. [Drift](../Delegation/Drift.lean) proves the claim for all nonnegative cycle counts.

## Re-measurement changes the answer

Now the queries observe the current value. After a batch the state can change by any amount in $[0,d]$. This also represents symmetric drift $±s$ when $d=2s$ by moving the coordinate origin each round. [Signed](../Delegation/Signed.lean) checks this change of coordinates in both directions for the running guarantee.

Let $W=2t+1$ be the span one action can serve. Start at the deadline with capacity $W$ and work backward. For each batch of $b$ cuts with disturbance width $d$ and later capacity $C$, replace $C$ by

$$
(b+1)\max(0,C-d).
$$

This is exact. For necessity, if the starting interval is larger, two endpoints at distance $C-d$ (or zero when negative) and all points between them give identical replies in some block. The next disturbance makes the possible interval too wide. For sufficiency, space the cuts so every reply leaves a block that fits after expansion. [Tracking](../Delegation/Tracking.lean) implements a calendar where number of cuts can affect both delay and remaining resources.

For a predetermined schedule the same answer has a useful closed form. Write $P_i$ for the product of the first $i$ fanouts, including the batch preceding delay $d_i$. Then

$$
C_0=\max\left(0, P_r W - \sum_i P_i d_i\right).
$$

An extra unit of uncertainty late in a pipeline can destroy many more distinguishable starting states than an early unit. With equal delays, moving the larger of two adjacent batches later can only help. For a common total budget a fixed schedule of batch sizes again attains the optimum, while cut locations use the latest evidence. See [Delay](../Delegation/Delay.lean).

For the six-comparison example the exact capacities are as follows. Each row fixes elapsed cycles. Only the age of the evidence differs between columns.

| Elapsed cycles | Frozen snapshot | Fresh observations |
|---:|---:|---:|
| 0 | 9 | 9 |
| 1 | 49 | 49 |
| 2 | 80 | 104 |
| 3 | 81 | 165 |
| 4 | 36 | 216 |

With fresh data and four cycles, the solver chooses batches of 1, 1, 2, 2. The reverse order handles 192. See [Calibration](../Delegation/Calibration.lean). Before adding reviewers, determine whether they observe different states or keep interpreting the same capture.

## An indefinite tracking limit

Every cycle the team sees up to $a>0$ threshold responses at once. It then waits through an unknown drift of up to $s$ in either direction before its next estimate is judged. It must be right within $t$ now and at *every* subsequent step, before getting the next readings. Starting from an interval of $n>0$ integer possibilities, the necessary and sufficient conditions are

$$
n ≤ 2t+1,\qquad (a+1)2s ≤ a(2t+1).
$$

With a single comparison per cycle the second condition reduces to $t≥2s$. For $s=1$ and $t=1$, even **knowing the exact initial state** fails by the second cycle. With $t=2$ one stored lower endpoint and a clock suffice indefinitely.

The proof gives a controller. Store an interval covering the current state, measure at cuts spaced $W-2s$ apart, keep the observed cell, expand it for drift and rebase. An arbitrary-memory controller cannot do better. With $d=2s$, the sign of $aW-(a+1)d$ determines what happens when only the eventual deadline matters.

* Positive headroom lets the controller start from any finite interval given enough reviews.
* Exact equality maintains the original capacity at every horizon.
* Negative headroom kills even a one-point starting set in finitely many steps.

See [TrackingRate](../Delegation/TrackingRate.lean), [Monitor](../Delegation/Monitor.lean) and [Signed](../Delegation/Signed.lean). The controller emits estimates. It does not alter the state dynamics through those estimates.

## Can variable batches save a slow team?

Let $g(j)$ be the width of possible nonnegative increments after $j$ simultaneous measurements. Every cycle chooses at least one cut, with no prior upper limit. If every positive $j$ violates $(j+1)g(j)≤jW$, then even an arbitrary history-dependent schedule loses at least one unit of residual capacity per step until none remains. If some $j$ satisfies the inequality, the corresponding fixed-size controller works. [Variable](../Delegation/Variable.lean) proves this for every function $g$, with the same initial-width condition.

For $g(j)=h+cj$ and positive $c$, minimize $(j+1)g(j)/j$. The exact integer minimizers satisfy

$$
c(j-1)j≤h≤cj(j+1).
$$

The executable `batchSize` selects the first acceptable size. Two neighboring sizes can tie. The cost units here are *uncertainty width*, which may be obtained from a justified bound on disturbance per unit time. For $h=64$, $c=1$ the answer is 8. At tolerance 40, batches of 1 or 16 each miss the rate bound. At 39, no adaptive combination can sustain a guarantee. See [Cadence](../Delegation/Cadence.lean).

### How to use the result without overinterpreting it

For a release threshold or ongoing load test, record what can change while a batch is in flight. Separate a fixed turnaround cost from the part that grows with the batch. Measure whether later comparisons see newer state. Validate the claimed drift envelope against holdout traces. If no envelope is defensible, use the calculations to choose experiments and quantify fragility. Do not present a worst-case guarantee.

In a product setting the more valuable finding may be that crossings are inconsistent across audiences or that a review changes the preference itself. That calls for a different state description. The formulas do not turn aesthetic judgment into a scalar.
