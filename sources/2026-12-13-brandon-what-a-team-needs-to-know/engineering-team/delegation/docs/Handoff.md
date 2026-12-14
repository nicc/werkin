# A compiler for an agent handoff

Suppose an engineer and a product owner agree on the facts to show about an experience. An agent takes over mid-flow with a compact record of the current state. It receives future events and updates that record. It has no other access to the old implementation. What must be in the record?

## A complete example

Consider a provisional ProjectR-like journey that ends at the first playback attempt. In both success and failure we make the final state absorbing. Distinct durable storage designs A and B have the same effect on all the interactions in scope. Cache-only audio is playable until relaunch. A missing phrase leaves its mark visible.

Run the [handoff brief](../examples/handoff.json) with the [local tool](Lab.md). The following table is the resulting transition function.

| Stored code | Input cases | Display | On play | On relaunch |
|---:|---|---|---:|---:|
| 0 | Durable A and durable B | Marked | 3 | 0 |
| 1 | Cache only | Marked | 3 | 2 |
| 2 | Mark without audio | Marked | 4 | 2 |
| 3 | Listening | Playing | 3 | 3 |
| 4 | Failed | Unavailable | 4 | 4 |

The display has three words. An exact maintained summary requires five states. A reader can keep seeing just those three words. A maintainer needs a distinction among the three ways to be marked. The shortest test that separates durable and cache-only is **relaunch, then play**. No zero- or one-event continuation can expose the difference. [Handoff](../Delegation/Handoff.lean) checks the concrete example, including the minimum and the failed display-only scheme.

This is an illustrative model. A real app may display transient states, allow retries, synchronize to a backend or expose a timing difference between A and B. If the team cares about one of those events or observations, extend the input before trusting the merge. If a relaunch cannot follow some state, encode the actual response to an attempted relaunch. The tool assumes every event is defined at every state and every listed state can be a starting point.

## A quantitative reason to keep long tests

Let $v$ count the different visible outputs, $m$ the number of minimal maintained states and $N$ the supplied state count. If the shortest sequence exposing a difference between two states has length $d$, then

$$
v+d \le m \le N.
$$

At depth zero, states are partitioned by current display. At each depth, split them if one more event can expose different classes from the previous depth. If an iteration makes no split, no future iteration will. A pair requiring $d$ steps therefore forces at least $d$ additional classes. A single long test only certifies this lower bound when shorter tests are known to fail to separate that pair.

[Countdown](../Delegation/Countdown.lean) attains the bound for every $d$. A badge shows whether an integer countdown has expired. The last two initial timers can require $d$ ticks to distinguish even with only two visible outputs. See [the lease brief](../examples/lease.json).

## What the algorithm returns

The compiler computes an event sequence for every incompatible pair and keeps the first shortest one it finds. It builds one representative per surviving class and produces a dense transition table. Reordering the input may rename codes or select a different equal-length test. The table is minimal under the chosen event and observation alphabets. It is a decision about **meaningful distinctions**. It does not establish which signals a person will find salient, whether an agent actually has the right initialized value, or how much time the transition computation will take.

[Classes](../Delegation/Classes.lean) proves separation, coverage and dense numbering. [Suffix](../Delegation/Suffix.lean) proves witness minimality. [Minimize](../Delegation/Minimize.lean) proves the bound and exact size. [Difference](../Delegation/Difference.lean) verifies an array implementation with early stopping. [Context](../Delegation/Context.lean) proves correctness of the update table and the handoff requirement for the typed brief. These are finite deterministic specializations of the [residual criterion](Memory.md).

## How to use it in a change review

1. Name one handoff point and the permitted future events. Include the lifecycle events that usually occur outside a feature's own reducer.
2. Have the person who owns the promise specify the output vocabulary. Have an agent enumerate reachable histories and supply candidate transitions. Compare the display with the intended vocabulary.
3. Run the compiler and inspect the shortest challenges. Reproduce the consequential ones on a real build. A failed prediction may reveal a bug in the model or an unexpected product behavior.
4. Keep the maintainer's code and the display at their own granularities. Add a schema version or a reconstruction path before persisting numeric codes across releases. Class numbers are local to the supplied machine.
5. Rerun after a change to event alphabets, observed outputs or transitions. A previously sound merge can become unsafe when any of these change.
