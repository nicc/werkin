# A team that can keep working

A single-task optimizer can spend all of the team's attention every time. A monthly ledger can show a net surplus while the first morning's work is impossible. For recurring tasks, ask whether the team can finish **every prefix** of work with the available balances, including the bursts a client or a dependency can force.

## A qualified synthesis theorem

Describe the current work by one of finitely many public modes and $k$ nonnegative integer balances. For example, a mode could record whether a review is routine or blocked. It must include any commitments or deadlines needed for future decisions. In each mode, give a finite menu of workflows. A workflow has two possible public outcomes. Each outcome sets the next mode and supplies a vector of allowances and a vector of charges. The workflow is selected before its outcome is known.

Starting from $x$, the transition is legal when $x+e\ge c$ in every account and leaves $x'=x+e-c$. The allowance is available to the job. Every surplus is retained. A different ordering of charges and replenishment should use separate modes. The model requires a successful move at every step. An empty menu loses. A team cannot hide a blocked job by taking a free no-op unless the author has explicitly allowed one.

The following are equivalent for a given initial mode and balance.

* At each finite horizon, **some** plan works against every sequence of outcomes. Plans for different horizons may disagree completely.
* One policy works forever. Its memory could be arbitrarily large.
* One finite controller works forever. It chooses a workflow from its row and moves to one of two rows using the **observed outcome bit alone**.
* The terminating search returns a finite table with a checkable condition at every row.

On failure, the search returns a finite number of jobs the team cannot guarantee to complete. This bound can exceed the first impossible horizon. The positive table is a feasible witness. The algorithm removes certain redundant rows but does not minimize all controller states.

## Why an infinite-credit problem can have a finite answer

Take two nodes along a path with the same work mode. If the later node has at least the earlier balances in every account, the earlier policy can be reused. The reason is structural. The available workflows and outcomes are the same. Taking the same workflow under the same outcome preserves the extra slack.

Any infinite sequence of such nodes has an earlier comparable pair. [Dickson](../Delegation/Dickson.lean) proves this by extracting an infinite nondecreasing subsequence for each account in turn and using finite control to recover a repeated mode. [Trail](../Delegation/Trail.lean) turns this into a termination argument for exploring paths until the first such recurrence. The argument does not require a predetermined bound on balances. It gives no assurance that the computation will be fast.

For each candidate workflow the search checks both outcomes. When one child leads to the same mode with at least the balances of another, the better case can share the harder child's continuation. A failed child refutes that workflow. If all workflows fail, take the maximum of their failure bounds. One argument here is a team choice, the other is a choice by the environment. Reversing their order would give the team foresight.

A positive row contains a mode, sufficient balances and a workflow. Each outcome must be affordable **at those balances**, and its successor must cover another row. The initial position must cover the initial row. After each step the real balances dominate the current row's requirements. This invariant lets the controller forget every surplus it happens to acquire. There is no real-time comparison of possibly unbounded balances in the installed policy.

[Energy](../Delegation/Energy.lean) formalizes the game. [Funding](../Delegation/Funding.lean) proves the search's two possible results. [Controller](../Delegation/Controller.lean) proves the equivalence, including the implementable transition indices. [Thin](../Delegation/Thin.lean) shows that replacing dominated rows is safe even when it creates new cycles. [Capacity](../Delegation/Capacity.lean) ties the table exported by the lab to the execution theorem.

This is an application of multi-dimensional **energy games**. The finite-memory argument has a direct precedent in [Chatterjee et al., The Complexity of Multi-Mean-Payoff and Multi-Energy Games](https://lsv.ens-paris-saclay.fr/~doyen/papers/The_Complexity_of_Multi-Mean-Payoff_and_Multi-Energy_Games.pdf). A related fixed-credit construction for imperfect information appears in [Degorre et al., Energy and Mean-Payoff Games with Imperfect Information](https://lsv.ens-paris-saclay.fr/~doyen/papers/Energy_Mean-Payoff_Games_Imperfect_Information.pdf). Our controller assumes a known initial state and visible outcomes. Its hidden information is limited to whatever a chosen workflow already handles internally.

## What the controller looks like

In [a burst example](../examples/response.json), triage gives the team two units of attention and two net runner units. A blocked result calls for escalation using two attention units and one runner unit. A clear result calls for self-service using one attention unit and two runner units. Either path returns to triage. Starting at zero is feasible.

| Row | Current mode | Sufficient balance | Workflow | If false | If true |
|---|---|---|---|---:|---:|
| 0 | Triage | 0, 0 | Observe | 1 | 2 |
| 1 | Blocked | 2, 2 | Escalate | 0 | 0 |
| 2 | Clear | 2, 2 | Self-serve | 0 | 0 |

A run of blocked results could accumulate a huge balance of runner units. The installed controller only remembers one of three rows. Recording the cumulative inventory might be useful for accounting, but the next correct assignment does not require it.

Other useful tests are [alternating who asks first](../examples/alternate.json), [removing its initial buffer](../examples/no-reserve.json), [rotating two specialists](../examples/round-robin.json) and [a recurring leak](../examples/resource-leak.json). Thirty units of initial slack can mask a one-unit deficit for thirty jobs. The solver reports job 31 as impossible. In the two-workload example the accounts are parallel budgets on two counterfactual workload totals. That interpretation requires the same sequence of policies to be evaluated over both regimes. A team free to switch which regime applies adversarially after seeing each choice is a different game.

## Applying the result

For a product team, use a mode transition for each obligation the team is required to discharge before taking another job. Give a review outcome a cost even when it comes back negative. For an infrastructure team, debits could stand for spendable build credits or a backlog of discrete maintenance work with genuine carryover. Hard instantaneous constraints belong in workflow eligibility. Wall-clock hours, reviewer fatigue, expiring quotas and exact sliding windows do not automatically behave like these balances. The [stream model](Memory.md) shows why simply tracking a count may fail.

If a team member cannot see the outcome bit, the controller needs an additional mechanism to acquire it. If the environment can change the menu without changing the observable mode, name the uncertainty. Excluding those hidden changes is a modeling choice. If credits are capped, a proof for unbounded retention might depend on discarding no surplus, so check the real transition rule explicitly. Compare [the cost of phase information](Timing.md) for a system where the public mode stays fixed.
