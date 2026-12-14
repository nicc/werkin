# Can every reader independently reproduce a decision?

Consider a live operator and a later reviewer. The operator has a UI. The reviewer has a persisted record. A rule may be acceptable in each context yet impossible to apply consistently across the two.

| Hypothetical history | Live reading | Post-crash reading | Permitted acknowledgment |
|---|---|---|---|
| Complete | Attempt visible | Receipt present | Yes |
| Pending | Attempt visible | No receipt | Either |
| Absent | No attempt | No receipt | No |

The live operator can say yes on visible attempts. The later reviewer can say yes on receipts. Both satisfy the action constraints individually. Yet a common decision must treat complete and pending alike for the live reading, and pending and absent alike for the recovered reading. This equates yes to no. Even though *both readers can distinguish the two endpoints*, a third case makes an independently reproducible decision impossible.

This is a reason to take the meet of observations in [RFC 002](https://github.com/nicc/werkin/blob/main/rfcs/rfc_002_what_an_artifact_can_tell_apart.md) seriously. Joint access to both readings is a different contract.

## The general criterion

Let each observer $i$ see $v_i(x)$ at case $x$. Let $P$ and $N$ be the sets where the common binary answer must be positive and negative respectively. All other answers are discretionary. Draw an undirected link between cases whenever *at least one* observer cannot distinguish them. Let $\leadsto$ be reachability, including a path of length zero.

There is a feasible decision independently readable by every observer if and only if no $x\in P$ reaches a $y\in N$. The necessity proof walks along the links and preserves the same output. For sufficiency, mark the entire region reachable from $P$ as positive and everything else negative. Each observer can label each of its local values consistently. [CommonDecision](../Delegation/CommonDecision.lean) proves the result for arbitrary state spaces, including the three-history example.

This criterion only applies when every named reader must obtain *the same answer independently*. A UI reviewer may be able to depend on a signed verdict supplied by a trusted component. That extra channel changes their reading. A team whose members are responsible for different actions instead needs a joint policy such as [a private team](Communication.md).

## A cheapest repair

An observer's cell is one group of histories it cannot distinguish. An upgrade to a cell makes a truthful action bit readable there and costs $c_e$. Locked cells cannot be upgraded. Include a cell for every relevant ambiguity, including overlapping cells from different readers. The costs add. Each cell can cover any number of histories and has a single charge.

For a proposed positive region $S$, exactly the cells meeting both $S$ and its complement need upgrades. Charge

$$
C(S) = \sum_{e:\ e\cap S\ne\varnothing,\ e\setminus S\ne\varnothing} c_e.
$$

Find a minimum subject to $P\subseteq S$, $S\cap N=\varnothing$ and no locked cell straddling the boundary. This is a weighted hypergraph cut with terminal constraints. [UpgradeCells](../Delegation/UpgradeCells.lean) proves the equivalence to paying to disconnect every incompatible path. It can be much cheaper to repair one ambiguous group blocking many paths than to make every artifact lossless.

### Two kinds of exactness

[Coarea](../Delegation/Coarea.lean) and [Whole](../Delegation/Whole.lean) prove an exact relaxation over arbitrary common positive integer denominators. Give each case a level $s_x$ between zero and $d$, force positive cases to $d$, negative cases to zero and locked cells to a single level. Enclose each cell in an interval $[l_e,h_e]$ and charge $c_e(h_e-l_e)/d$. For each integer threshold $t$ from zero through $d-1$, label a case positive iff $s_x>t$. A cell is split on at most $h_e-l_e$ thresholds. Average over all of them. Some whole decision therefore costs no more than the fractional proposal. Conversely a whole decision scaled to zero and $d$ has the same cost. This proves exact budget feasibility at every such precision. Fractional levels are a mathematical device here. They do not require uncertain feedback to a user.

[EqualRepairs](../Delegation/EqualRepairs.lean) proves submodularity, $C(A\cap B)+C(A\cup B)\le C(A)+C(B)$. If two policies are optimal, their intersection and union are also feasible and optimal. [DiscretionRange](../Delegation/DiscretionRange.lean) takes all optimal finite policies together. The smallest one grants exactly the forced positives. The largest one grants every positive compatible with some optimum. Their difference is precisely where equally cheap decisions differ. Arbitrary mixtures need not work. For example two optional cases in the same locked group can move together but cannot choose opposite answers.

These are familiar structures. [Hein et al. on hypergraph total variation](https://proceedings.neurips.cc/paper/2013/file/8a3363abe792db2d8761d6403605aeb7-Paper.pdf#page=3) express the continuous extension of the hypergraph cut as a weighted sum of within-edge ranges. The application here is the interface between independent interpretations and what to instrument. [IndependentReadings](../Delegation/IndependentReadings.lean) uses exhaustive enumeration as a small exact reference solver. The mathematical reduction leaves room for more scalable algorithms.

## What plays out in the example

Run [agreement-locked](../examples/agreement-locked.json). If neither view can change, the conflict has no solution. Then run [agreement](../examples/agreement.json). If either ambiguity can be split at cost four, both solutions are optimal.

* Let the live view distinguish completion from a pending attempt. Only complete is positive.
* Let recovery distinguish a pending attempt from no attempt. Both attempted histories are positive.

[An unequal-cost version](../examples/agreement-uneven.json) makes the first repair cheaper. The pending verdict stops being discretionary *among minimum-cost solutions*. A product owner can still change the required cases, available instruments, or costs. If the pending case is physically incapable of leaving a recoverable receipt, that split should be locked. A model cannot make it possible by attaching a price.

### Applying it to ProjectR

The local ProjectR reference inspected for this study was at revision `284844ec552cb2574b46b513873f7154c4e27206`. In that checkout the product description discusses a tap, haptic and visual feedback, and persistence of marks (`spec/PRD.md` lines 386–392 and 498–505). The interface contract orders the host haptic before sending `capture.mark` (`spec/CONTRACT.md` line 570). The architecture calls out accepted marks and survival across crashes (`spec/ARCHITECTURE.md` lines 155–167). The interface contract also separates some content events from the high-level flow model (`spec/CONTRACT.md` line 706).

Those facts motivate an experiment. They do not establish a lost mark, a shipping guarantee, or an intended meaning for a haptic.

1. Decide what the immediate response means. Distinguish receipt of a touch, core acceptance, durable metadata, and availability of the audio behind the mark. A later confirmation can carry a different promise.
2. Describe one cut between the host response and command submission, another after acceptance and another around durable commit. Include the closing of the relevant audio piece. Use existing fixtures for ordinary journeys and synthetic audio for crash experiments.
3. Ask what the host, reducer, persistent store and playback harness can independently infer at each cut. Keep separate obligations separate. For any common obligation, enter the ambiguous cells and lock changes the architecture cannot implement.
4. Ask a human to judge only the contrasting presentations where the promise is unresolved. Let an agent run the whole matrix, preserving build identity, input, high-level path, precise cut, recovered artifact and playback outcome. Check the trace-to-model projection explicitly.

A missing crossing in one model tells us which issue needs investigation. It does not prescribe slowing the haptic, logging personal data or shipping either policy. The real boundary may need a different event model or a clarified product obligation.
