# What counts as independent evidence?

A reducer, a diagram generated from it and a suite whose expected values come from that same reducer may each make a different computation easy. If a mistaken assumption about persistence breaks all three, agreement among them can still leave the product question open. How should we choose the team’s checks?

## A criterion using the sources of mistakes

Start with worlds $x$, a desired decision $f(x)$ and the value $r_i(x)$ that each check would return when healthy. For a set of bad sources $D$, a reading depending on any of those sources may give *any* value. Other readings must be exact. No probabilistic independence, prevalence or likelihood of failure enters the model. Take care to include sources of mistaken expectations, fixtures, instrument calibration, stale exports and mistaken entity joins when they really can cause errors.

[Provenance](../Delegation/Provenance.lean) handles more general families of permitted error patterns, even case-specific ones. With a unique decision the necessary and sufficient test is

$$
\forall x,y,D,E\quad f(x)\ne f(y) \ \Longrightarrow\
\exists i \quad i\text{ healthy under both }D,E\ \land\ r_i(x)\ne r_i(y).
$$

The quantification is over permitted pairs of cases and error patterns. When the test fails, construct one ambiguous report. At each coordinate forced by either explanation use its required value. Where both force a value they agree. Where neither does, choose freely. Conversely if different decisions can never produce the same report, map each possible report to its forced decision.

If several actions are acceptable, test entire families of possible explanations that agree on all jointly healthy values. They must have a common acceptable action. Each such family could generate one report, so testing only pairs can be inadequate. This is the robust analogue of the [starting delegation criterion](../Delegation/Core.lean).

### The price of discovering which source failed

[RootFaults](../Delegation/RootFaults.lean) proves the following when every set of at most $t$ sources can fail.

* **Unannounced errors.** For each pair of differently decided cases, remove all checks affected by any $2t$ sources. At least one surviving check must still distinguish them. Test sizes up to $2t$. The two explanations can blame different sources, and any set of size at most $2t$ can be split between them.
* **Identified errors.** If a reliable mechanism names the failed sources, the same criterion uses $t$. Whatever the number of checks touched, everyone knows which evidence to ignore.

In hypergraph terms, for each incompatible pair take the sets of dependencies of its distinguishing checks. Every set of sources hitting all these dependency sets has size greater than $2t$ for correction. A check with no dependencies is a strong assumption that it never fails in the modeled way. A corrupted signal is adversarial within this envelope. The formula is conservative if a faulty source can only cause particular structured errors.

This is related to error correction and to the explicit failure families in [Malkhi and Reiter’s Byzantine quorum systems](https://users.ece.cmu.edu/~reiter/papers/1998/DC.pdf). The question here is recovery of an action from arbitrary readings. No consensus, replica protocol or operational assessment of a production system follows.

### From the formula to a portfolio

[Contamination](../Delegation/Contamination.lean) enumerates source subsets and case pairs. Each pair together with a set of removed sources is a demand. A check covers it if the source set misses its dependencies and it gives different healthy readings on that pair. [Assurance](../Delegation/Assurance.lean) selects a minimum sum of check costs over all portfolios that cover every demand. [MissingCheck](../Delegation/MissingCheck.lean) returns a gap in the entire catalog exactly when no selection works.

Consider [an illustrative playback brief](../examples/roots.json). A marked but cache-only phrase and a durable phrase require different promises. The badge looks identical. A storage query and its exported report share the storage fixture. Running both does nothing to protect against its failure. The less costly report, restart playback, and a device trial with its own failure source cost 11 units together. They suffice when one unknown source can be bad.

* If a trustworthy diagnostic [identifies the failed source](../examples/roots-known.json), the report and restart test suffice at five units.
* If the device trial [also shares the audio decoder](../examples/roots-gap.json), no selection works. A durable phrase with a bad storage fixture can look like a cached phrase with a bad decoder. Buying every listed check leaves that explanation intact.

These choices depend on the stipulated healthy readings and dependency graph. A real device trial of the same binary may share the decoder, filesystem or mistaken product rule. A shared cause omitted from the model can invalidate the result. The program never establishes independence by looking at filenames or vendor names.

## When the correct verdict has almost no votes

Here is a special case chosen because both fixed and adaptive costs can be solved exactly. One of $n$ sources may be wrong. A team can make a check that *bypasses* a chosen pair of sources. If the suspect is either bypassed source the answer must be truthful. Otherwise it can be arbitrary. Each check costs one. Think of this as a stress test of a design in which nearly every source is needed for a build. It does not describe ordinary redundant review by default.

**Fixed checklist.** Every pair must be bypassed together somewhere. If sources $i$ and $j$ never are, one verdict with suspect $i$ and its opposite with suspect $j$ can produce the same report. There are exactly $n(n-1)/2$ required checks for $n\ge 2$. A decoder looks for a candidate source whose incident replies are all true. If it finds one, answer true. If the truth were false, the test jointly bypassing the candidate and the actual suspect would have to be false. A symmetric argument covers true.

**Overlap.** For more than four sources, every two such checks still share a possible cause of failure. [SharedCauses](../Delegation/SharedCauses.lean) generalizes this to $t$ faults with all omissions of up to $2t$ sources. For more than $4t$ sources, every two checks overlap in their dependencies. At the tight omission limit, every distinct maximal omission set must occur.

**Minority.** With suspect zero, let exactly the tests bypassing zero answer true. The correct answer is true with just $n-1$ out of $n(n-1)/2$ votes. The ratio $2/n$ becomes arbitrarily small. At twelve sources 55 checks can say false and eleven true, with true forced by the evidence. [Checklist](../Delegation/Checklist.lean) and [Minority](../Delegation/Minority.lean) prove both the decoder and the lower bound. A vote assumes a different structure of evidence.

## Adaptive execution

When every pair can be generated on demand, the exact worst path for $n\ge3$ is

$$
n+\lfloor n/2\rfloor-1.
$$

At twelve sources, **17** checks suffice on every path. A fixed list needs **66**. The organization may still need the ability to perform every pair test somewhere. Provisioning, running, and waiting for checks are three different costs.

Maintain the set of candidate bad sources compatible with each verdict. Split them into unresolved sources, those compatible only with false, those compatible only with true, and eliminated sources. Only the first three lists are needed. When a test bypasses two sources, each can remain compatible only with the reply it actually gave. Other sources are unaffected.

1. If either answer has no candidate, return the other answer.
2. If both exclusive lists are inhabited, bypass one from each. At least one candidate is eliminated.
3. Otherwise pair two unresolved sources. The reply classifies both.
4. Handle a lone unresolved source with one already classified candidate if available.

If there are $u$ unresolved, $a$ false-only and $b$ true-only candidates, the remaining worst cost is $u+\lfloor u/2\rfloor+a+b-1$. Two exceptions matter. A settled decision costs zero. A pool containing only one or two unresolved candidates costs one. Any query can touch at most two candidates, so at least one possible reply leaves a price of at least the old price minus one. The rule above lowers it for both replies. This is how [Suspects](../Delegation/Suspects.lean) and [NextPair](../Delegation/NextPair.lean) establish matching bounds for all residual pools.

[Elimination](../Delegation/Elimination.lean) proves the hypothesis update. [RobustReview](../Delegation/RobustReview.lean) gives an actual decision tree and a lower bound allowing even inconsistent replies from a compromised check. [ConsistentAnswers](../Delegation/ConsistentAnswers.lean) proves the lower bound still holds when all replies were fixed in advance. On a repeated question, supply the earlier answer. On a new one both continuations can be studied with the response added to memory. The proof constructs compatible completions at leaves.

Run [the partial review](../examples/omit-two.json) and append the answer to the recommended check. This stylized study uses the full pair menu. For a real collection with only a handful of independent trials, use the general portfolio method first. Validate each bypass claim with an intervention, for example by changing a fixture and observing whether the supposedly unaffected check still has its own basis for the answer.
