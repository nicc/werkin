# Can a soft target force a hard workflow?

Yes. A team may care only about *average* detection time for each class of failure. That can force a strict order between phases on **every** run. It can also leave every order inside a phase possible, with carefully chosen frequencies.

## A release review

Consider three checks. A visual suite takes six minutes, relaunch takes two, and export takes two. All must pass for release. Any one could fail. The incumbent order is visual, relaunch, export. Keep a ten-minute expected detection target for visual defects and vary the common target $t$ for the two short checks.

| Requested $t$ | Feasible? | Maximum share for the incumbent | What the team must change |
|---|---|---|---|
| [2 minutes](../examples/checks-2.json) | No | Undefined until repaired | Relax the targets or change the checks. Adding one minute to all targets suffices. |
| [3 minutes](../examples/checks-3.json) | Yes | 0 | Both short checks must come first. Reverse their order on half the runs. |
| [4 minutes](../examples/checks-4.json) | Yes | 1/6 | The original order can run on one out of six draws in expectation. |

At three minutes, neither short check can consistently be second. Their two completion times already sum to six if they run first in either order. Any time spent elsewhere raises the sum. This leaves no room for even occasional visual-first work.

At four, spending six minutes on visual first increases the two short checks' **combined** completion time from six to eighteen. Their combined target is eight, so the share of that order is at most $(8-6)/(18-6)=1/6$. The bound is achievable. Draw the original order with probability $1/6$, relaunch then export then visual with $1/3$, and export then relaunch then visual with $1/2$. The expected single-failure times in input order are $28/3,4,4$. A clean release still takes ten minutes on every draw. [ReleaseOrder](../Delegation/ReleaseOrder.lean) verifies this example, including the generated mixture. More generally a proposed share $q$ is possible exactly when $6q+3\le t$ and $8q+2\le t$. At higher targets, the last check's own deadline becomes the limiting constraint.

These are hypothetical independent diagnostic tasks. If the visual suite **builds the binary** used by the other checks, it is a prerequisite. The model below then omits a real constraint.

## The model

There is a finite list of distinct checks with fixed positive durations $p_i$. Check $i$ returns one deterministic failure flag. The workflow must return whether *any* listed check failed. The all-clear case and every combination of failures are legal inputs. Work is serial. For each run one may sample an arbitrary finite distribution with integer weights over adaptive decision trees. Each individual seed must be correct. A tree may repeat checks and ask irrelevant questions.

For **every fixed input** on which check $i$ would fail, require the expected time to a correct verdict to be at most $D_i$. Expectation is over the workflow's randomization. No failure-frequency distribution is needed. A world with multiple failures imposes the target of each failing check. The protocol can stop on the first failure. A separate worst-case bound $H$ can apply to every seed and input. The result is release detection, not root-cause identification.

## Exact scheduling test

Write $P_S=\sum_{i\in S} p_i$ and

$$
A(S)=\tfrac12\left(P_S^2+\sum_{i\in S}p_i^2\right),
\qquad B(S)=\sum_{i\in S}p_iD_i.
$$

[Detection.both](../Delegation/Guarantee.lean) proves that a team exists exactly when $H\ge P_{\rm all}$ and $B(S)\ge A(S)$ for every subset. [TargetGroups.exact](../Delegation/TargetGroups.lean) proves that one needs only the **cumulative groups by requested deadline**. For each distinct $D$, take all checks with $D_i\le D$ and apply the test. Ties stay together. The implementation uses integers by multiplying both sides by twice the common denominator.

Here is why this test has operational meaning.

* Every successful tree on an all-clear input must probe every check. Otherwise, flip the unasked failure flag. The workflow would wrongly pass the release. On a single-failure input it follows the same path until it first probes the faulty check. [Detection.demands, necessary, last](../Delegation/Detection.lean) make this formal. Each fixed seed has a single defect that can cost at least the full clean-run time.
* In a serial order restricted to $S$, the sum of duration times completion time equals $A(S)$. A check contributes its own squared duration, and each unordered pair contributes the product of their durations exactly once. Extra work can only increase this sum. [Completion](../Delegation/Completion.lean) and [Repetition](../Delegation/Repetition.lean) cover arbitrary repetitions.
* Take a violating set. If a member's target is at least the set's entire duration, dropping that member leaves a violation. Continue until every remaining target is smaller. Including all other checks due by this duration preserves the violation. This proves the cumulative test.
* For sufficiency, shift allowance between two checks until some group containing one and excluding the other is tight. Schedule that group first and debit its duration from the remaining targets. Repeat recursively. Shift in the opposite direction as well. Mix the two endpoint solutions in proportions that restore both allowances. A zero shift skips the second branch. [Transfer](../Delegation/Transfer.lean), [Peel](../Delegation/Peel.lean), [Mixed](../Delegation/Mixed.lean) and [Lottery](../Delegation/Lottery.lean) prove feasibility and account for every mixing weight. [Detection.ordered](../Delegation/Guarantee.lean) converts these permutations to short-circuiting decision trees.
* Finding an endpoint also has a small search space. For a tentative total $P$, use the line of slope $2P$ supporting the quadratic $Q^2$. Include profitable checks and respect the forced inclusion and exclusion. The error is a square. Each check switches once. [ThresholdCut](../Delegation/ThresholdCut.lean), [Shortlist](../Delegation/Shortlist.lean) and [FastOrder](../Delegation/FastOrder.lean) prove at most $n+1$ candidate groups are needed per search. Enumerating all draws of the resulting distribution can still be exponential.

## Deriving the team structure

A **tight group** satisfies $B(S)=A(S)$. It forces every positive-weight decision tree to visit exactly this group first on its all-clear path, with each member visited once. This applies even to adaptive workflows. [Detection.mandatory](../Delegation/Barrier.lean) proves the result by equality in a sum of nonnegative excess costs.

For feasible targets, everyone inside a tight group has target at most $P_S$. Everyone outside must have target at least $P_S+p_i$. Hence all tight groups are nested. Subtract each smaller group from the next to obtain the mandated phases. Ordering *within* each phase remains negotiable. For a fixed permutation, appearing with **some** positive mass in a successful lottery is equivalent to starting with each tight group as a prefix. This is [TargetGroups.all_orders](../Delegation/Phases.lean) via [Quota.support](../Delegation/Freedom.lean). The frequencies remain constrained. A specific internal order may be safe only rarely.

This is a limited inverse design theorem. A set of service targets yields the required precedence structure without describing the old workflow. The result addresses the question “Which dependencies does the work force?” It says nothing about who has the relevant taste, visibility or authority. Those facts need to be provided or learned separately.

## Keeping an existing process

For an incumbent order $p$ write $C_i(p)$ for the completion time of $i$ and $W_p(S)=\sum_{i\in S}p_i C_i(p)$. Assume the targets are feasible. The exact maximum probability of that order among weighted mixtures of permutations is

$$
\min\left(1,\quad \min_{S\colon W_p(S)>A(S)}
 \frac{B(S)-A(S)}{W_p(S)-A(S)}\right).
$$

An empty inner minimum leaves the answer one. Reserve a draw of the incumbent with probability $q$. The remaining mixture must satisfy the residual constraints $qW_p(S)+(1-q)A(S)\le B(S)$. This is another instance of the same scheduling problem. [Quota.exact](../Delegation/Quota.lean) proves the equivalence. [Frequency](../Delegation/Frequency.lean) supplies the limiting group. [Quota.best_share and optimal](../Delegation/OnRamp.lean) count **all** copies of the incumbent and prove the constructed distribution attains the exact maximum. The optional rate calculation enumerates all subsets. Use it on small consequential suites.

If the original targets are infeasible, [TargetGroups.best](../Delegation/Relax.lean) returns the smallest common increase in the specified time grid. It takes the largest positive deficit $A(S)-B(S)$ divided by group duration, rounded up to a grid step, over the cumulative groups. A uniform increase preserves group order. This is a transparent repair proposal. The policy owner may prefer a particular class to absorb the shortfall.

## One common target and a simple rule

For $T=\sum_i p_i>0$, the smallest common target is

$$
D_* = \frac{T^2+\sum_i p_i^2}{2T}.
$$

Choose any circle of checks. Draw the starting check with probability $p_i/T$ and continue around the circle. Stop at the first failure. [Orbit.equal_time](../Delegation/Orbit.lean) and [Orbit.common](../Delegation/Minimax.lean) prove the expected single-failure times equal $D_*$ and the hard bound is $T$. For [the infrastructure example](../examples/checks-service.json) with lengths 1, 2, 5 and 10, this is $227/18$ in place of a worst fixed-order defect time of 18. Longer checks start more often. The guarantee assumes failures are fixed **before** the draw. If the failing check can be chosen after seeing the seed, the worst case returns to $T$.

## Verification, lineage and use

[CheckOrder](../Delegation/CheckOrder.lean) ties these operations to named inputs. [The CLI tests](../scripts/test_lab.py) recompute the group bounds, earliest repair, probabilities, single-failure times and tight barriers. On up to three checks an independent exact-rational solver enumerates vertices of the linear program over permutations, then checks every order's eligibility and the optimal incumbent share. This also tests the display layer.

The scheduling inequalities have established prior art. See Queyranne's [Structure of a simple scheduling polyhedron](https://doi.org/10.1007/BF01581271) and the [Queyranne and Schulz survey](https://web.mit.edu/schulz/www/epapers/queyranne-schulz.pdf). The common-target search problem is a classical perfect-detection box game. See section 3.1 of [Search Games with Predictions](https://arxiv.org/abs/2401.01149) by Angelopoulos, Lidbetter and Panagiotou. The Lean development derives the statements from the definitions here. No claim of priority is intended.

For real work, pick a small serial critical path first. Exclude checks with prerequisites that prevent reordering. Look for shared setup, flaky tests, duration changes after a failure, and hidden queue time. Discount an input class only if its exclusion is a deliberate decision. Compare the proposed order against historic failure replays before changing CI. A stakeholder who meant a maximum or a percentile by “within four minutes” needs a different guarantee.
