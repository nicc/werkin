# What it costs to agree

A human can say “check that both copies match” in one sentence. A service can say “match” with one bit. Neither tells us what the participants had to learn to produce that verdict. This chapter follows one obligation from participant-local policies to exact comparison, randomized readings and suite-specific reporting.

## Who can compute the message?

[Distributed.lean](../Delegation/Distributed.lean) describes a static hidden world. Each worker sees a private projection of that world. A terminal contract can relate all their actions. Team members agree on a protocol in advance. At every internal node the public transcript selects the next speaker and a Boolean function. The speaker evaluates that function on their own private input and broadcasts its result. At a leaf each worker takes their own action from the public transcript and their private input.

For finite catalogs of participants, local views and actions, [Tables.lean](../Delegation/Tables.lean) enumerates all the local functions. The compilation to a probe task is exact for this grammar. The Lean results in `Distributed` include these guarantees.

* `local_execution` shows that an individual worker can reproduce their own decision from the transcript and their view. There is no free reader of everyone's private state at runtime.
* `design_best` and `design_failure` synthesize the least worst-case charge up to a cap, or certify that no deterministic interactive protocol in this model meets it.
* `allocate_best` optimizes a second, additive metric under that cap. For example count contributions from the person or on-call engineer weighted by workload.

The enumerator is intentionally exponential. With $s$ possible private states, $p$ workers and $a$ action choices, even the uncompressed terminal menu can have $a^{sp}$ entries. Use it on small abstractions. The protocol is installed for free and paid for per broadcast. There is no separate timing channel, hidden message to a subset of workers, randomization or changing private state here. The catalog must contain only functions someone is allowed and able to execute.

## A one-bit verdict can cost a whole version

Consider two components with independently chosen $n$-bit configurations. One must decide exact equality. Any pair is possible. [Equality.lean](../Delegation/Equality.lean) proves the deterministic worst-case charge, with unit-cost public bits, is exactly $n$. The lower bound already holds when the longest allowed transcripts are bounded only on inputs where the versions agree.

The reason is the rectangle property. If two matching pairs $(x,x)$ and $(y,y)$ produced the same transcript, then the mixed pair $(x,y)$ would also produce it. Each speaker is seeing an input and history it has seen before. The deciding participant would have the same evidence and different obligations. Thus the $2^n$ matching pairs need distinct transcripts. [Transcript.lean](../Delegation/Transcript.lean) gives a variable-length counting argument. The upper bound sends one value literally.

This is the classic communication-complexity example. See [Roughgarden's deterministic lower bounds](https://theory.stanford.edu/~tim/w15/l/l4.pdf) and [the one-way randomized approach](https://theory.stanford.edu/~tim/w15/l/l3.pdf). This library supplies its own Lean proofs. Shared version registries, public random rows and assumptions about which pairs can actually occur change the problem.

## Three orders of quantification

A parity report selects $k$ binary rows. Each row returns the parity of the chosen input bits. Two states collide if their reports match. The order of “for all” and “there exists” is critical.

1. **Fix the pair first.** For every distinct pair independent of the random rows, exactly a fraction $2^{-k}$ of all $k$-row matrices miss it. Equal inputs always match. This is an exact count over independent uniform rows with replacement. Reusing the same row $k>0$ times gives precisely its original result. [Fingerprint.lean](../Delegation/Fingerprint.lean) proves the product identity and the repeated-row law. [Sketching.lean](../Delegation/Sketching.lean) ties this encoding to an actual $k$-bit protocol.
2. **Fix the rows first.** For every fixed $k<n$ bit encoding, some distinct pair collides. The statement holds even for arbitrary encoders. A long-lived artifact excellent on a predeclared suite can miss future failures. There is no statement about their likelihood under a real workload.
3. **Fix a finite regression suite first, then synthesize the report.** For $n>k$, every suite of $m$ unequal pairs can be handled by a suite-specific $k$-row parity report exactly when $m+1 < 2^{k+1}$. This quantifies over *all* suites of size at most $m$. Above the threshold some suites still fit. [Sharp.lean](../Delegation/Sharp.lean) supplies the exact obstruction.

### How the constructive parity proof works

Take the bitwise differences between the two members of each pair. Every surviving difference must be nonzero. To pick one parity row, split those differences by their first coordinate. Recurse on the tails starting with zero. For entries starting with one, either choice of the first coefficient complements the other. Pick the better choice. If they all start with one, that coordinate alone detects everything.

As a result each row detects **strictly more than half** of every nonempty remaining list. Recursing on the misses gives the proved bound. The code in [Halving.lean](../Delegation/Halving.lean) constructs the actual rows. It does not require a search over all matrices.

The hard suite uses every nonzero variation of $k+1$ coordinates against the all-zero state. Two variations must collide under any $k$-row report. By linearity their nonzero difference goes to zero and is one of the listed obligations. A single nonlinear question, “is this state all zero?”, handles this entire particular suite. The failure belongs to a language of observations, not to the number of ordinary binary messages.

### Remove the parity restriction

An arbitrary assignment of labels to states gives a graph coloring problem. Each pair demands different labels. [Color.lean](../Delegation/Color.lean) implements greedy coloring. Remove a vertex and color the remaining graph. If the removed vertex has fewer than $q$ incident obligations, some color is free. Otherwise removing it drops so many edges that the smaller graph requires at most $q-1$ labels. This proves that $q$ labels always suffice if $2m < q(q+1)$. The complete graph on $q+1$ vertices meets the threshold and defeats the guarantee. [Palette.lean](../Delegation/Palette.lean) proves both directions and connects this construction back to the original team model.

With 11 bits of report per state and 64 bits of input the proved worst-case thresholds are:

| Reporting language | Every suite fits through | First possible obstruction |
|---|---:|---:|
| Binary parity rows | 4,094 pairs | 4,095 pairs |
| Arbitrary 2,048-label table | 2,098,175 pairs | 2,098,176 pairs |

These are capacities of fitted reports. They're not guarantees of generalization. A parity codebook can be stored as 11 rows of 64 bits each. An arbitrary table can be much larger. Its transmission, maintenance, lookup cost and the need to identify the right codebook version are outside the message-size result. The numbers also do not count both sides' report transmissions when a third observer collects them.

## Design exercise for a release pipeline

1. Specify what the comparison is for. Is it catching a named set of known incompatibilities, comparing arbitrary versions exactly, or sampling for anomalies under a stated error budget?
2. Check who can compute the report. A Boolean state exposed by neither side is not a usable primitive.
3. Keep fitted examples separate from fresh validation cases. A perfect regression score is evidence on that suite.
4. If the checker is randomized, state what is fresh and what is reused. Different jobs calling the same fixed transformation may replicate one blind spot.
5. For high-consequence decisions, preserve a route to the underlying evidence when a summary cannot establish the required property. A parity comparison here is a deliberately simple mathematical instrument.
