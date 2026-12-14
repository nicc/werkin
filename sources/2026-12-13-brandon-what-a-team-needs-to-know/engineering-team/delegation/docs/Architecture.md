# Compiling a common decision that can survive a handoff

Two readers have different sources of information. One might be a live display and the other a recovery tool. The tools start from potentially different, fallible reports of the same situation. They then see a common sequence of events. We want them to keep giving the same permitted answer without asking for fresh access to the hidden state. Which artifacts should we install? What will be in the handoff? How many bits does each reader need? Can we change the decision rule within the discretion given by the owner?

This chapter connects [independent readings](Agreement.md), [shared errors](Provenance.md), [future behavior](Memory.md) and [finite compilation](Handoff.md). It asks for a **stationary** common policy. When the underlying state is the same, the chosen action must be the same regardless of how or when the team got there. An event can update the state. If a session identifier, age or prior announcement legitimately changes the answer, include it in the state or weaken this requirement.

## The general theorem

Let $X$ be the possible initial states, with every state possible. A common event $e$ causes the deterministic transition $T_e$. The permitted binary actions are given at each state. For each reader $i$ and state $x$, specify a nonempty set of possible initial readings $V_i(x)$. The reader gets one reading $o$ from this set and sees each subsequent event. The sender of a reading can be fallible. The transitions and the common event stream are correct by assumption.

Choose a legal policy $p:X\to\{0,1\}$ and let $F_x(u)=p(T^*_u x)$ describe its response to every finite event word. Each reader can implement this policy using a private initializer and $b$ persistent bits if and only if

1. Whenever $V_i(x)$ and $V_i(y)$ overlap for any reader, $F_x=F_y$.
2. There are at most $2^b$ distinct response functions.

These claims assume nonempty readers and states. Necessity follows by giving the same reader the same observation in both states, then identical events. Also choose one possible report per state and use the reader as a standalone monitor. Sufficiency follows by initializing to the code of **any** state compatible with the observed report. All such states have the same response function. The reader can forget the evidence after initialization. See [CommonFuture.factor](../Delegation/CommonFuture.lean) for general observations and [Architecture.reduce](../Delegation/Architecture.lean) for the finite specialization.

The surprising part for deployment is that the lower bound allows all the readers different codebooks, different memories and different update rules. **A single transition table with one state numbering, shared by everyone, attains the minimum.** Initializers can still use completely different sources. There is no extra persistent cost for disagreeing or damaged evidence in this model once it suffices to initialize. Processing that evidence can cost time, storage and attention at the point of initialization.

## Which common policies are even possible?

Without a memory cap define a link between $T^*_u x$ and $T^*_u y$ whenever one reader could have seen the same initial reading at $x$ and $y$. Use every possible future word $u$ including the empty one. Then take chains of links. No mandatory yes may reach a mandatory no. This is necessary and sufficient. Choose yes on everything reachable from a required yes and no elsewhere. [CommonFuture.possible](../Delegation/CommonFuture.lean) does not require a finite system.

Consecutive links can originate from **different event words**. Checking that every fixed word separately admits some response overlooks that one common policy must serve them all.

Consider a hidden counter from 0 to $n+2$, incrementing until saturated. The initial reading is the counter minus one, truncated at zero. It confuses just 0 and 1. Require yes at 0, no at $n+2$ and permit either in between. After $i$ ticks, the original ambiguity forces identical answers at $i$ and $i+1$, up to saturation. No individual pair ever contains both required endpoints. Yet all the equalities together are impossible.

A common state-based policy exists through deadline $d$ exactly when $d\le n$. If the answer may instead depend on how the state was reached, a single bit works forever. Initially answer yes on reading zero. After any tick, always answer no. State 1 gets different answers at different times, both legal. This is a precise reason to discuss whether sameness of present state ought to imply sameness of treatment. [DriftingChoice](../Delegation/DriftingChoice.lean) and [ClosingTime](../Delegation/ClosingTime.lean) prove the unrestricted and bounded results.

## Giving the compiler a catalog

Each artifact has an installation fee, a list of readers who may see it, a list of shared sources that could make it wrong and one clean string per state. Up to $t$ sources may be bad at initialization. A contaminated reading may report anything. Either a reliable diagnostic tells the reader the damaged sources or none are identified. Only the initial readings are subject to this model.

For each candidate policy, partition the states by their future answers. For every pair in distinct classes and every reader, there must remain an installed visible check that distinguishes the pair after removing all measurements affected by any $2t$ sources, or $t$ when identified. This is the [Boot.split](../Delegation/Boot.lean) reduction. It handles all possible corrupt values without enumerating strings. The condition concerns the whole future function. Two states that show the same answer now can make a check necessary.

Let $D$ be an installation, $a_j$ its individual fees and $b$ the common width. Minimize

$$
\sum_{j\in D}a_j+\lambda b,\qquad b\le B.
$$

Here $\lambda$ is the cost to provision *one more bit for every reader together*. Charge aggregate provisioning once. Instrument visibility is fixed. The model supplies no unauthorized new channel. Neither the program size nor the space used for initialization is part of $b$.

[BuildTeam.certified](../Delegation/BuildTeam.lean) proves the result meets the cap, uses the least width for its policy and works at exactly those total budgets at least its reported price. [BuildTeam.no_team](../Delegation/BuildTeam.lean) proves rejection means no team of this form is possible at **any** fee under the cap. Names in the [proof index](Proofs.md) use the namespace `Architecture` for both files.

[Initialize.deployed](../Delegation/Initialize.lean) proves the executable initializer produces exactly the required state code for every permissible report. It considers the candidate damaged-source sets, compares healthy visible readings and takes the first consistent state. The common table answers correctly for every finite future sequence and its state always equals a fresh encoding. A malformed or out-of-model report can accidentally match a different valid state. Failure detection outside the assumed fault model is not guaranteed.

## The experiment

Run the [main example](../examples/design.json). The hypothetical decision is whether to show a positive indication. A mark can be durable, staged or absent. The owner mandates yes on durable, no on absent and allows either on staged. Two explicit public events model the outcome of a write. Finish promotes a staged mark to durable. Interruption takes it to absent. The two endpoints do not change.

The staged state looks like one endpoint under every choice of present action. It cannot have the same future as either. Finishing separates it from absent. Interruption separates it from durable. Three maintained states are necessary, so a single persistent bit is impossible. The policy itself is a bit.

| Scenario | Setup | Bits per reader | Total at three per common bit |
|---|---:|---:|---:|
| [Trust the reports](../examples/design-clean.json) | 4 | 2 | 10 |
| [Identify the single bad source](../examples/design-tagged.json) | 9 | 2 | 15 |
| [One source may silently fail](../examples/design.json) | 15 | 2 | 21 |
| [Only the current verdict, silent failure](../examples/design-present.json) | 12 | 1 | 15 |
| [One-bit cap, public updates](../examples/design-one-bit.json) | — | — | Impossible |

At price 21, install attempt, pending ledger, durable receipt, record journal and independent replay. The live reader sees attempt. The recovery helper instead sees the pending ledger. Both see the other three. The rendering based on the same journal adds no protection against journal failure. The illustrative trials feed both readers a false journal value of absent for a staged mark. They recover the same initial code. One trial then simulates finish and another interruption, giving opposite next indications. These are different possible futures, not concurrent inconsistent updates.

The table above comes from the executable. [ClosingTime.budgets](../Delegation/ClosingTime.lean) independently formalizes a **smaller** two-instrument teaching example by kernel reduction. There, the present-only decision fits at cost five with one bit. An indefinite handoff fails at one bit and costs ten at two. The [external tests](../scripts/test_lab.py) also solve small generated problems by enumerating corrupted symbols and exploring reachable pairs directly.

## Which change deserves the next test?

Run `python3 scripts/sensitivity.py` after building the lab. It calls the Lean optimizer on 173 variants. Numbers in the output refer to the zero-based artifact indices printed under `index`. For example, pair 46 means independent replay and audit sample. A missing optimum is printed as `null`. Every single withdrawal still permits a solution. Withdrawing both 4 and 6 rules one out. The [report](../REPORT.md) gives the full interpretation in section 16.

The stress test changes the catalog or fault model **before** synthesizing again. The existing controller has no permission to silently change its assumptions in the middle of a run. If failure, discovery and redesign must occur during operation, the transition system must include them.

## What this result leaves to engineering

The search enumerates every allowed policy and artifact subset. It is intended for a contested protocol, not a full codebase. The guarantee assumes the owner has stated the real acceptable actions, artifacts can be installed jointly, the initial readers have the claimed access, the cost is additive, and public events arrive in order. There is no acquisition dialogue, resource renewal or uncertain preference *inside* this solver. Changing an artifact so it also changes what can happen requires a model with actions such as [Dynamics](Dynamics.md). A reader that may periodically query the system again poses a different optimization problem.

