# The first five modules

These were the original Lean studies. The [report](../REPORT.md) develops the open question about costs into the [adaptive solver](Synthesis.md), then adds dynamic state, power to act, imperfect evidence and distributed roles.

## Model

An event is a decision point in a possible history. Supply the set of reachable events as a Lean type. Each event carries the participant, what was available at the last check-in, what that participant can see now, and its age in steps. The common message is a function of the check-in input. A policy sees only participant identity, that message, and local information. Age restricts the events to be handled. The policy sees a clock only if the local context includes it.

For an end-to-end application, justify which histories are possible and what the sensors really reveal. Events can include entire local histories, but adding future knowledge to the check-in input invalidates the intended interpretation. A message is received reliably here. Stale versions or missed deliveries must be modeled explicitly in a richer protocol.

## Read the results in this order

1. [Core](../Delegation/Core.lean). For each local information cell, intersect the acceptable action sets. A policy exists exactly when every such cell admits a common action. Where a unique answer is required, draw an edge between the check-in inputs of two locally indistinguishable events requiring different answers. A briefing works exactly when it gives the endpoints of every edge different messages. A loop rules out every briefing. This is related to [functional compression with side information](https://devavrat.mit.edu/wp-content/uploads/2017/10/Functional-compression-through-graph-coloring.pdf).
2. [ProjectR](../Delegation/ProjectR.lean). A toy acknowledgment contract distinguishes what the owner promises from whether audio is now playable. One initial policy bit works at step zero. No initial report works through step one with only a clock and the unchanged mark count. Adding a live readiness bit succeeds. The final lemma shows why the safety requirement alone admits silence. The example does not model the actual app.
3. [Adaptive](../Delegation/Adaptive.lean). The directory identifies one record. A two-query protocol answers for every key type. For two or more keys, any fixed selection guaranteeing the same answer needs the directory and every record. This is a worst-case separation in the number of catalog reads. The directory returns a key of potentially growing bit length. Free preprocessing, arbitrary new artifacts and token costs are outside that bound.
4. [Discretion](../Delegation/Discretion.lean). If several actions are acceptable, pairwise comparisons can miss a contradiction. Split every locally indistinguishable family with empty action intersection. On finite instances one can restrict to inclusion-minimal such families. The three-case example shows why testing only pairs fails.
5. [Coordination](../Delegation/Coordination.lean). Two workers know their own availability. At least one is up. Exactly one available worker must act, without extra rounds or shared locks. A broadcast must distinguish both-up from at least one single-worker scenario, and that suffices. A party capable of generating the bit is assumed. This joint constraint is separate from the per-event obligations of Core.

## What an engineering tool could do

For finite events with exact actions, enumerate the conflicting pairs. For each candidate artifact, mark every pair it distinguishes. The theorem `exact_iff_cover` justifies selecting columns that cover every row. With additive costs this is weighted set cover. The model assumes selected readings are jointly accessible without further context loss. It does not benchmark readers, verify artifact truth, or model interacting maintenance costs.

An uncovered row with different starting inputs calls for a richer catalog or different encoding. A row with identical starting inputs calls for new information acquired after check-in, altered timing or a revised obligation. An observed live signal can resolve that row without a human interruption.
