# Synthesis from a description of work

Consider the moment someone asks a coding agent to make an app recover from crashes. A short brief can describe the outcome. A protocol has to answer other questions. Who can tell what survived? Which choices require product judgment? What is still possible after waiting half a second? Which failures may be traded against latency?

The distinction matters. We can generate an optimal protocol for a specified decision problem. Choosing the problem, grounding its sensors and deciding which judgments are authorized remain engineering responsibilities.

## The interface to the synthesizer

[Planner.lean](../Delegation/Planner.lean) uses an alternating game. From a public state, a team may return a legal terminal action or select one of the offered moves. Both possible replies have to lead to success. A state can contain a set of possible histories, available tools, remaining money, deadlines, or a transcript. A move may update the world. A binary reply can stand for one bit of a richer message if its encoding, cost and possible prefixes are modeled.

Only information available to the planner at run time may enter the public state. A planner handed the actual hidden world would have a free sensor. A planner whose terminal actions include a forbidden disclosure would have silently acquired a new permission. Those are specification errors.

**What the kernel checks**

* `Planner.search_sound` and `search_complete` establish equivalence between success of the executable search and existence of a valid plan of bounded depth. Search returns a concrete tree, not just a yes/no answer.
* `Planner.adversary_iff` gives the dual proof of impossibility. If the team cannot finish now and every available first move has some reply defeating every residual plan, the team cannot finish within the horizon. Different first moves can have different defeating replies.
* `Planner.transport` is a sufficient way to justify replacing a team's tools. Show that the new system can match every legal terminal outcome in the sense of having an acceptable outcome, and every old move by some new move whose possible replies are covered by old replies. The same depth bound then works. A simulation that preserves success can still change costs and which action wins.
* `Planner.optimize_minimal` finds the first feasible integer budget up to a cap, even for menus that change nonmonotonically with that budget.
* `Score.optimal` minimizes a leaf and branch objective over the hard grammar. The law required of a branch score is monotonicity in each child's score. This includes maxima and sums. When a cost depends on relationships across the two branches, such as sharing a single purchased license, that dependence must be modeled separately.

These claims are relative to the supplied grammar and depth. With depth zero a legal terminal action is still possible. Search order breaks ties. There is no need for rational agents to report their private utilities.

## From arbitrary decision trees to a finite search

[Acquire.lean](../Delegation/Acquire.lean) makes a stronger claim for the static case. A task declares an action catalog, binary probes, a truthful answer function, a Boolean acceptability relation and positive integer probe costs. An initial state contains every possible case and a remaining budget. A leaf may return any action acceptable for all remaining cases. A probe must be affordable and must split those cases.

Why is it safe to ignore apparently valid plans that use a question twice, or to cap plan depth by the budget even when a hand-written workflow has very long unreachable branches?

`Acquire.prune` transforms the existence of any correct, affordable decision tree into the existence of a normalized tree. On each actual case the normalized answer is unchanged and its trace is a subsequence of the original trace. If a test has a constant answer on the remaining cases, keep its one reachable continuation. Otherwise spend its strictly positive cost and apply the argument to both smaller budgets. These two facts make pruning safe under any nonnegative per-case charge on probes.

[Load.lean](../Delegation/Load.lean) uses that theorem to minimize a second objective. In this notation, for a tree $p$, case $w$, deadline $b$ and meter $c$,

$$
\min_p \sum_w \sum_{q\in\operatorname{trace}(p,w)} c(w,q)
\quad \text{subject to}\quad
\forall w,\; \operatorname{OK}(w,p(w))\;\land\;\operatorname{price}(p,w)\le b.
$$

The inner sum counts occurrences. A meter may include an integer case frequency or charge only for one kind of question. Zero-weight cases still have to be correct and on time. The exact minimum is over all finite adaptive trees on the probe and action types when the enumerations cover those types. There is no assumption that an answer follows a known distribution. Frequencies are a separate modeling choice.

## Product study — the price of interrupting a person

A ProjectR-like recovery review has three possible outcomes. The record is missing, the record exists but the phrase cannot be played, or both are available. For this study, unmarked audio is irrelevant. The marked phrase cannot be playable through a missing record. Whether metadata alone counts as success is a fresh product question for this case. This is a teaching example, not a claim about ProjectR's implementation or the approved recovery policy.

| Outcome | Strict policy | Lenient policy |
|---|---|---|
| Record missing | Reject | Reject |
| Only metadata recovered | Reject | Accept |
| Mark and phrase available | Accept | Accept |

The available probes ask whether metadata exists, whether the phrase plays, and which policy applies. Each machine check costs one. Human judgment costs $H\ge1$. All six combinations are possible, the underlying facts stay fixed, and checks are sequential. We require the right answer, including acceptance when warranted. Returning “reject” forever fails the task.

**The fastest worst case interrupts on every case.** Ask the person first, then use the one diagnostic their answer selects. Cost $H+1$. Every optimal tree must start that way. In the strict partial case the tree must read both human policy and audio readiness. Flip either answer in isolation and the correct action reverses. Reading metadata first would spend an extra unit in this case. In the lenient partial case the same argument forces policy and metadata, ruling out audio first. This path argument applies to any tree, and any $H$.

**One unit of slack eliminates every avoidable interruption.** Read metadata, reject immediately if missing, otherwise check audio and accept if playable. Ask the person only if audio is missing. Worst case $H+2$. No correct tree can avoid asking in either partial case. This plan minimizes the number of interruptions separately in each world and hence for every nonnegative weighting. Conversely even avoiding one call requires that extra unit.

[Review.lean](../Delegation/Review.lean) proves the symbolic bounds. [ReviewFrontier.lean](../Delegation/ReviewFrontier.lean) proves both the weighted result and a concrete execution of the planner at $H=5$.

| Deadline | Optimal interruption count over six unit-weight cases |
|---|---|
| 5 | Infeasible |
| 6 | 6 |
| 7 | 2 |

**No constant factor controls the expected-cost penalty.** For any integer $k$, set $H=2k+1$. Give a record-loss case weight $2k+3$ and a strict partial-recovery case weight one. Other cases have zero frequency but must still be handled. The selective workflow spends one unit on loss and $2k+3$ on the hard case. A minimax-optimal workflow spends at least $2k+1$ even on the common loss case. [Regret.lean](../Delegation/Regret.lean) proves its weighted cost strictly exceeds $k$ times that of the selective plan. Dividing both sides by the same total weight preserves the comparison. Both case mix and human cost vary in the family.

**Use this in review.** When evaluating a proposed assistant, publish a hard deadline and a separate budget for human work. Run the challenging boundary cases even if their expected frequency is zero. Record interruptions per case type. If the policy is stable across cases, ask once and cache the decision with its scope. That changes the work description and invalidates the fresh-policy lower bound. If diagnostics can run in parallel or always imply each other in a different way, change the model before reusing the numbers.

## Limits that matter

The search may be exponential or worse with horizon. The implementation is a reference solver for small abstractions. It assumes no accidental loss of the public transcript. It does not claim to infer preferences from prose, check the correspondence between a model and a real sensor, or optimize costs of future questions absent from the model. An impossibility result means some assumption must change. A candidate move left out of the menu can overturn it.
