# Which team would we choose if attention had no agreed price?

A responsive owner, a fast build machine and a tolerant launch schedule are three different resources. A project can have too little of one and plenty of the others. Converting them into a single currency at the beginning can remove the only feasible design from consideration.

## Preserve alternatives before setting prices

In [a small private approval task](../examples/exposure.json), both the editor and the owner must make the right decision. Readiness is privately known to the editor. Consent is privately known to the owner. Both are required. Each person can send public bits and then act using their own input and the common transcript.

The 20-case workload has 18 cases with no readiness and ten with consent. The frontier returned by the lab has just two rows.

| First speaker | Owner messages | Editor messages | Slowest path |
|---|---:|---:|---:|
| Editor | 2 | 20 | 4 |
| Owner | 20 | 10 | 4 |

The first speaker reveals their fact. A negative answer settles both local decisions. A positive answer requires the other party's view. With a maximum of three owner messages the first policy fits. A maximum of three time units on every path rules out both. This is a **complete** cost frontier within the finite model, including private action rules and encodings the author of the example never wrote down.

Now keep the same authority and vary the estimated workload. In [two regimes](../examples/two-regimes.json), charge one per bit. Either readiness or consent is scarce, with the same frequency pattern in reverse. Asking the scarcer party first uses 22 messages, compared with 30 the other way around. Neither fixed deterministic policy meets two caps of 26. If the owner can tell the team the regime at the beginning of the period, one bit selects a specialist. Whether such a bit exists is an empirical question. With no such observation, the least possible worst regret among deterministic policies is eight messages.

## What the algorithm guarantees

Let a plan cost a vector $v$ of nonnegative numbers. A vector dominates another when it costs no more anywhere and strictly less somewhere. Keep one witness per undominated vector. For every omitted plan, some retained plan is at least as good in every coordinate.

1. At a leaf the legal actions yield candidate vectors. At a question combine **all pairs** of retained child plans with a common first question. One coordinate may take the maximum of branch costs. Another may sum them over cases. Each combination rule must be monotone in each child.
2. Remove dominated entries and equivalent duplicates. A better child can always replace a worse one under these rules. [Pareto](../Delegation/Pareto.lean) and [Trade](../Delegation/Trade.lean) prove soundness, coverage, uniqueness per retained vector and preservation of every efficient vector.
3. [Accounts](../Delegation/Accounts.lean) extends this result to all successful finite trees on a static case. Every competitor can be pruned to a tree with the same answers and a sublist of each realized path. Nonnegative charges can only fall. [Board](../Delegation/Board.lean) applies this to distributed protocols with genuinely private signals. The lab returns the speaking and action rules for each retained vector.
4. Give the frontier any coordinatewise nondecreasing loss and any constraint that accepts a cheaper plan whenever it accepts a more expensive one. An optimum among retained entries is globally optimal for that query. [Risk](../Delegation/Risk.lean) includes a useful loss when all coordinates share a unit. Let $v_i^*$ be the best attainable value of account $i$ in isolation. Minimize $\max_i(v_i-v_i^*)$. The result gives the smallest shortfall against **all** specialists, with a matching obstruction to every smaller claim.

Two qualifications matter. Tied costs may hide different protocols, risks or politics. Include distinctions that matter in the accounts or the hard constraints before pruning. The regret calculation compares like units, for instance counts over alternative workloads of the same size. Comparing dollars, milliseconds and interruptions by raw subtraction requires an additional value judgment. The lab asks for an explicit common-scale flag.

For related background on what kinds of solution sets make sense under different preferences and randomization, see [Osika et al., IJCAI 2023](https://ijcai.org/proceedings/2023/755).

## When a cooperative market misses the only feasible team

Suppose a publisher needs one bit that three sources can provide correctly. A manual check uses 11 units of attention. An automatic check uses 11 units of compute. A hybrid check uses six of each. The deadline permits one query. [Run the example](../examples/price-gap.json).

| Method | Attention | Compute | Fits both caps of 6 |
|---|---:|---:|---|
| Manual | 11 | 0 | No |
| Automated | 0 | 11 | No |
| Hybrid | 6 | 6 | Yes |

At any nonnegative prices $a,b$ with positive sum, one of $11a$ and $11b$ is at most $5.5(a+b)$, strictly below the hybrid's $6(a+b)$. Even perfect agreement, perfect knowledge and perfect minimization of the bill cannot select the only feasible workflow by these prices alone.

[Linear](../Delegation/Linear.lean) and [Exchange](../Delegation/Exchange.lean) prove a sharp family. Give $k\ge2$ accounts a common cap $c\ge2$. Each specialist spends $kc-1$ in its own account and nothing elsewhere. One generalist uses $c$ in each. In the one-bit task every valid workflow must ask exactly one source. Every nonzero nonnegative linear price vector selects a specialist, including all ties for the minimum. Equal prices in **any** such $k$-account problem with at least one cap-feasible workflow guarantee that no account of a minimum-total plan exceeds $kc$. This family reaches $kc-1$. The formal prices are natural numbers, so currency units may clear a common rational denominator.

Here is the positive side of the economic analogy. Rotating the specialists evenly through a full batch consumes $kc-1$ in each account across $k$ jobs, below its allowance of $kc$. The constraint has changed. The average can work while each individual job breaks a cap. If slack can carry forward, a third question arises. Can the process afford to get through the beginning of its first batch?

[Reserve](../Delegation/Reserve.lean) gives the exact opening balance. For a list of jobs, work backward from zero. Add the next job's debit and subtract what it earns, flooring at zero. In symbols $R(j::s)=\max(0,\operatorname{spend}(j)+R(s)-\operatorname{earn}(j))$. The answer equals the least reserve that covers every prefix. For repeated copies of a cycle with excess debit $D>0$ the required reserve for $h$ cycles is $R+(h-1)D$. Otherwise one cycle's reserve suffices indefinitely.

[Pool](../Delegation/Pool.lean) proves that a repeated rotation through every specialist, in any order, works with a common opening balance $b$ in each account exactly when $s\le kc$ and $s\le b+c$, where $s$ is one specialist's cost. Generalist work at exactly the allowance never accumulates slack. Starting from zero, there is no safe first specialist job. Unequal opening balances can favor a particular order. The [two-specialist example](../examples/round-robin.json) starts with five attention units and no compute reserve. [Recurring work](Capacity.md) handles those asymmetries and contingent outcomes directly.

The practical distinction is among per-job obligations, rolling balances and averages. Decide which the project actually promises before building a market. The negative result concerns linear prices used as the entire decision rule. Hard constraints, contingent contracts, enforceable quotas, nonlinear valuations and subsidies are different mechanisms.
