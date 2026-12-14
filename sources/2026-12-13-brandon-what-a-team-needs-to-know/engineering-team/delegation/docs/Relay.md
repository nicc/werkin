# What should a handoff remember?

Take a release where everyone already knows whether to ship. A shift ends, the detailed discussion disappears and a second group has to do an independent cross-check. What single bit should survive?

In the example below, retaining the verdict fails. The only successful bit is **which reviewer was used**, with either polarity. A second bit is necessary and sufficient if the next shift also needs to recover the verdict. This is about the report's *recipient and future task*. A product owner deciding what ships might need exactly the opposite report.

## A small experiment

Run from the project root after `lake build lab`.

```sh
.lake/build/bin/lab examples/relay-verdict.json
.lake/build/bin/lab examples/relay-trace.json
```

There are four actors. The router sees which source applies. An editor and a runner each see one private Boolean judgment. The publisher sees a constant. On triage every combination is possible. All four must agree with the selected judgment within two public bits. On cross-check the two judgments agree, the route is fixed, and both possible judgments occur. Each job may bring fresh inputs. Everyone's local actions are functions of their private view and the public discussion within that job.

Each reviewer has a separate account. A message from that reviewer costs two units there. The router and publisher consume time only. Both accounts start at one and earn one at the beginning of each job. A job may leave surplus. A trusted reporting source can see a label after triage and retain one Boolean function of that label. At the next job the public scheduler sees only that bit and its previous memory. It never sees the actual balances, the previous transcript or the raw label. The handoff after the cross-check is constant.

| First route | After triage | Available at cross-check | Who can send? | After cross-check |
|---|---|---|---|---|
| Editor | (0, 2) | (1, 3) | Runner | (1, 1) |
| Runner | (2, 0) | (3, 1) | Editor | (1, 1) |

The table describes the exhibited strategy. The proofs also rule out cleverer private protocols that might evade its costs.

* [Mux.forced and Mux.needed](../Delegation/Mux.lean) use an intervention on the private inputs. Flip only the selected reviewer's value. The publisher must change output, so that reviewer must have spoken. In cross-check, flipping both judgments forces at least one reviewer to speak.
* [Mux.interface](../Delegation/ReleaseTeam.lean) gives an if and only if for **any** first reporting function, even with arbitrary report alphabet and arbitrary subsequent controller memory. Every retained value must distinguish the two routes. A reporting source can identify a route indirectly.
* [Mux.forced_bit, Mux.two_facts and Mux.achievable](../Delegation/Disclosure.lean) classify the two successful one-bit encodings and prove the two-bit threshold. At fixed route the successful one-bit report is invariant to the judgments. Statistical privacy in a population with correlated routes and judgments would be a separate question.
* [Mux.blind_exact](../Delegation/ReserveLimit.lean) gives an exact count even if the encoder can be changed at every cycle. Suppose every available encoding merges at least one case of each route. For a positive number of cycles both opening balances must be positive. With balances $x,y$, the achievable cycle count is bounded exactly by
  $$
  \min\left(\lfloor x/2\rfloor+\lfloor y/2\rfloor,\quad
  1+\lfloor(x-1)/2\rfloor+\lfloor(y-1)/2\rfloor\right).
  $$
  At (2, 2), the sum of floors gives two, but only one cycle is possible. Only the last cross-check can leave a reviewer empty. The lower bound on required stock follows two hidden histories through the same public memory. The matching strategy needs no informative report and schedules reviewers in advance.

No claims about production staffing follow from the toy prices. The reusable question is whether the handoff preserves the cost or capability needed to choose the *next* safe action.

## What the compiler actually synthesizes

[Relay](../Delegation/Relay.lean) converts a small private team and a recurring set of shifts into a joint design problem. The answer includes speaker selection, Boolean tables, terminal local action tables, reporting source, report encoding and a finite controller across shifts. The supplied sources, prices, views, workload and acceptable outcomes remain design inputs. A source could be a billing counter or a trace recording. It must really have the specified visibility.

1. **Private information inside a job.** [Distributed](../Delegation/Distributed.lean) enumerates local encoders and decision rules. [Casewise](../Delegation/Casewise.lean) preserves a Pareto frontier with one cost coordinate for each pair of scenario and resource. A discarded plan has a replacement that spends no more on any account **on each individual case**. Two plans with equal overall worst costs can induce different costs after conditioning on an observed bit. Premature averaging or maximization would erase that distinction.
2. **A selectable report.** [Relay.encode](../Delegation/Relay.lean) covers all Boolean encodings on a source's observed labels. The action space pairs these rules with the surviving private plans. The observer and label function in this version are independent of the chosen plan. A sensor whose meaning depends on which plan ran needs that dependency represented explicitly. In the release study the input already contains the route.
3. **Running with hidden balances.** [Session](../Delegation/Session.lean) defines actual execution, including hidden cases and resource payments. Take the largest charge for each account separately *within each public report*. In general no bill realizes all these maxima together. [Session.necessary](../Delegation/Rectangular.lean) proves why the reduction is nevertheless exact. For each coordinate keep a possibly different history reaching the same public state. The next case can follow each of those histories. The controller must tolerate them all. This is a worst-case closure condition, with no probabilistic independence assumption.
4. **Infinite operation.** [Factory.synthesis_iff](../Delegation/Faithful.lean) and [Relay.successful](../Delegation/Relay.lean) connect the finite search to real case execution. Unreachable bit values get duplicate branches in the search. A normalization proof shows those branches introduce no spurious obligation. If success is possible with unlimited public memory, a finite returned table works forever. [Factory.no_controller](../Delegation/Faithful.lean) certifies a failing horizon on rejection. The horizon can be conservative. See [recurring balances](Capacity.md) for the termination argument. No minimum number of rows is claimed.

The concrete release proof and the general search proof are independent paths to the same conclusion. The source JSON and the mathematical example are separately encoded. The [test suite](../scripts/test_lab.py) checks all 15 partitions of the four route/verdict labels plus variants with fees and missing channels. It replays the returned rows on the listed private cases. For negative examples it propagates sets of actual balance pairs along public histories, retaining correlations between the accounts. This validation caught an overly restrictive test assumption that the rejection horizon would always be two. A fee on the reporting source can lead the general search to return four.

## What breaks the conclusion

[Persistence.contrast](../Delegation/Persistence.lean) exhibits the critical failure mode. A hidden charge can be red or blue at every position. If it alternates from an unknown phase, initial balances of (1, 1) suffice forever. If an adversary may choose the same color repeatedly, every finite reserve fails eventually. Identical sets of possibilities at each individual position support opposite staffing decisions.

In a real system ask about restrictions across time. A persistent incident, correlated tenants, a queue with depletion or a recurring user's preferences can carry information between calls. If those facts affect future possibilities, encode the hidden dynamics, observe more or treat rejection by the fresh-case model as a conservative warning. See [Dynamics](Dynamics.md).

## Applying the lesson

* **Product.** A recovery flow might finish with a valid preview. A later owner needs to know whether the underlying recording reached durable storage. Track both the user-facing outcome and the continuation that can still fail. Give the owner who cares about the latter a replayable test.
* **Infrastructure.** A successful request can consume primary quota or a fallback allowance. Record the actual payer where it affects subsequent admission. Try the decision with quota data masked. Check whether the desired rate still survives plausible correlated demand.
* **Human and agent handoff.** Distinguish the decision record, a person's explanation and the evidence a future controller consumes. A sufficient internal receipt may be unintelligible as a decision explanation. A lucid explanation can be inadequate input for automated recovery. One artifact can play different roles for different readers.

The quantitative generalization, including what happens when the next decision can wait, is in [Settlement](Settlement.md).
