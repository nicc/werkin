# When all the overlapping reports almost suffice

A product team studies a recovery episode. Three binary observations record whether there is a durable mark, meaningful audio and a visible acknowledgment. Suppose the team has exact counts for each combination of every pair. No single artifact records all three together. What can the team reconstruct?

## A four-row example

In the first population the observed triples are $000,011,101,110$. In the second they are $001,010,100,111$. In every pair report each possible pair occurs exactly once in both populations. A majority of the three flags holds in three of four cases in the first and one of four in the second. For a different decision that uses flag one to choose which of the other two to inspect, the number of successes is already determined by the pair reports.

The result concerns the **number** of successes, across a shared population with multiplicities. The reports cannot name the individual episodes. It assumes exact, compatible tables on the same set of observations. A missing measurement encoded as false is a different model.

## What is missing?

For $d≥1$ binary signals, record a histogram $f(x)$ at each of the $2^d$ patterns. Release every one-coordinate-deleted histogram. Each entry tells the sum of two neighboring cells. If tables $f$ and $g$ produce the same reports, their differences on neighboring cells have opposite sign. Consequently

$$
f(x)-g(x) = (-1)^{|x|}\,u,
\qquad u=f(0)-g(0),
$$

where $|x|$ counts ones. The converse holds. Any such shift keeping all entries nonnegative is invisible. One integer captures all remaining ambiguity.

[Interaction](../Delegation/Interaction.lean) proves this characterization. Every unit of ambiguity requires at least $2^{d-1}$ cases. Compare the pairs formed by flipping the first bit. In every pair at least one entry must have room for the shift. If there are fewer than $2^{d-1}$ observations the reports actually determine the entire histogram, however correlated the signals may be.

[Fiber](../Delegation/Fiber.lean) constructs the worst case at *every* population size $H$. Put $i$ copies on each even pattern and $M-i$ on each odd pattern, where $M=\lfloor H/2^{d-1}\rfloor$. Put the common remainder in one cell. All $M+1$ histograms produce identical reports. That gives the **exact** condition on the number $b$ of extra bits required for worst-case lossless reconstruction.

$$
2^b ≥ 1+\lfloor H/2^{d-1}\rfloor.
$$

For ten Boolean signals, the ten nine-signal tables suffice on their own through 511 observations. At 512 one bit may be necessary. At one million the exact worst case is eleven extra bits. These bits supplement a substantial collection of preexisting reports. They do not pay for collecting or transmitting the original tables. [Supplement](../Delegation/Supplement.lean) proves that a joint observer can send the all-clear count modulo $M+1$. If nobody can make even a single joint observation, adding a clever encoding of the existing reports will leave the ambiguity intact.

**A caution about information boundaries.** The same reconstruction theorem means that withholding one combined table need not prevent others from inferring its contents. The theorem concerns cell counts only. It gives no guarantee about identifying individuals.

## Pay only for the decision

For a Boolean decision rule $p(x)$ define the integer

$$
C_p=\#\{x:p(x),\;|x|\text{ even}\}
     -\#\{x:p(x),\;|x|\text{ odd}\}.
$$

The difference between the two possible event counts is $u C_p$. For a population of $H$ observations the largest possible absolute difference is exactly $M|C_p|$, attained by the same pair of extreme tables for every rule. [Sensitivity](../Delegation/Sensitivity.lean) proves the formula. When $C_p=0$ the count is already determined, even if every individual observation matters to some decision.

For at least $r$ positive flags, $1≤r≤d$, the magnitude of the coefficient is $\binom{d-1}{r-1}$. See [Pascal](../Delegation/Pascal.lean) and [Voting](../Delegation/Voting.lean). Among 10,000 observations, three-flag majority can hide a discrepancy of 5,000 cases. For ten flags, requiring at least five can hide 2,394 while requiring all ten can hide 19.

A related probability problem is studied by [Natarajan, Ramachandra and Tan](https://arxiv.org/abs/2211.01596) under independence of proper subsets. The assumptions here allow arbitrary compatible projected histograms and require integer multiplicities. This is a connection to a research area, not a claim of priority.

## A decoder that uses the actual data

Often there is much less ambiguity than the worst case. [Rebuild](../Delegation/Rebuild.lean) computes every cell from a proposed all-zero count $z$ via repeated subtraction. The cells are signed intermediate values with slopes $+1$ or $-1$ in $z$. Requiring nonnegativity yields lower and upper bounds on $z$. [Range](../Delegation/Range.lean) proves the entire feasible set is an integer interval $[L,U]$ on a consistent deck of reports.

[Inspect](../Delegation/Inspect.lean) also handles possibly contradictory inputs. Reconstruct the lowest candidate and check every released entry against its projections. A solution exists exactly when this check passes. For valid observations the possible event counts are an arithmetic progression

$$
N_L + j C_p,\qquad 0 ≤ j < W=U-L+1.
$$

Both endpoints come with actual reconstructed tables. This matters for a release gate. If the two endpoints give the same pass/fail decision, extra observations will not change that verdict under the model. If the endpoints differ, they explain why approval from the current evidence would be unsafe.

## A discontinuity at exactness

For a fixed, valid collection of reports, the requested *exact count* either costs no supplementary bits ($C_p=0$) or needs the same number as the entire joint histogram, the least $b$ with $2^b≥W$. Every feasible anchor leads to a distinct count when $C_p≠0$. See [LocalReport](../Delegation/LocalReport.lean). A binary release decision and the exact count it uses have different communication requirements.

If absolute error of $t$ observations is acceptable and $C_p≠0$, the exact condition becomes

$$
W≤ 2^b \left(1+\left\lfloor \frac{2t}{|C_p|}\right\rfloor\right).
$$

Each message can cover a contiguous block of anchor values. The encoder sends the block number. The decoder reconstructs the first candidate and moves its answer toward the rest of the block by the allowed error. The lower bound picks anchors far enough apart that their acceptable answer intervals are disjoint. [Tolerance](../Delegation/Tolerance.lean) and [Precision](../Delegation/Precision.lean) prove correctness and optimality.

With 10,000 observations of three signals, all pair reports and the majority rule, twelve additional bits are necessary in the worst case for exactness. Five suffice and are necessary for accuracy within 100 observations. These are deterministic error guarantees without sampling noise.

### How to apply it

1. Write the actual decision rule. Separate a request for a count, a threshold decision and a request for individual cases.
2. Verify the reports come from the same observation population. Reject contradictory marginal data.
3. Compute the range and inspect the extremal tables. Ask whether the omitted cases are physically possible. If a product invariant rules them out, encode that additional evidence.
4. Decide which extra statistic is cheap to collect. In the binary setting one joint cell is enough. The source needs authority and access to observe that cell.
5. Keep the assumptions near the query. The single missing integer result uses binary signals and **every** projection omitting one coordinate. Fewer sheets or larger alphabets require new calculations.
