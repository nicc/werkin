# Can we synthesize the cognitive architecture of an engineering team?

**Research report · 12–13 December 2026 · Lean 4.19.0**

[Study guide](docs/Lab.md) · [Research map](docs/ResearchMap.md) · [Proof index](docs/Proofs.md) · [Reproduce the work](README.md)

## The answer

**Yes, once the work description is rich enough to imply what a correct team must be able to notice, decide and remember.** For a specified class of workflows we can synthesize who reads what, who has to speak, which questions to ask a person, which artifacts to build, and what state to carry to the next decision. We can sometimes certify that no team with the proposed access, timing and resources can do the job. Depending on the model, the counterexample can be a shortest distinguishing sequence, an inclusion-minimal set of cases, or two complete alternatives consistent with the same evidence.

A product brief alone leaves this problem underdetermined. One theorem keeps the task, exact answer, available views and people fixed. Change only the relative cost of human direction. For *any* promised approximation factor, there is an instance where every fixed correct protocol exceeds that factor in one of two environments. One bit telling the team which environment it is in recovers an optimum in both. This is a mathematical reason to include the conditions of work in a description of work. [Direction](docs/Direction.md)

My strongest recommendation is to design around **the next consequential distinction**. Write down two histories that would look identical to the person or agent about to act. Specify what each would permit. Then ask who could distinguish them in time, how, and at what cost. Check that the same action works across the full group of histories the reader could confuse. If the ambiguity concerns what a user should be able to count on, produce the smallest experience that lets the owner make that choice. If it concerns what actually occurred, go to the people or instruments that could know.

This changes the usual discussion about how much context an agent needs. The relevant unit can be a missing fact, an available experiment, a new permission, a delay, a preserved piece of state, a trusted comparison, or a change to the product that makes two previously different cases safely interchangeable.

## Five results worth trying to falsify in practice

| Finding in the stated model | Consequence to investigate |
|---|---|
| Extending a six-unit review deadline to seven drops required human interruptions from six of six cases to two. | Make room for one more cheap diagnostic before asking a person. |
| A portfolio can correct the failure of one shared source even when **55 of 66** replies are wrong. An adaptive reviewer needs at most **17** checks on any path. | Inventory shared causes of error. Test the route by which a result was obtained. |
| Every pairwise table for three signals can agree while their majority count ranges from **2,500 to 7,500** in 10,000 events. | Collect the missing joint observation, or only enough of it to settle the release. |
| A two-round review of twelve flags needs **127** possible public records to answer every future all-clear question, and **208** to keep the review record itself reproducible. This difference has no universal ceiling in index bits. | Decide which artifacts must regenerate identically and which may be replaced by a smaller maintained state. |
| Each of two readers can make a permitted decision alone, while **no common permitted decision** is independently readable by both. | Check the chains of cases each reader confuses. Sometimes the missing evidence is in a third, apparently discretionary case. |

All numerical examples here use explicit finite models. **No engineering team was measured in these studies.** The research supplies hypotheses, reference implementations and tests for a real team. It does not infer a causal productivity effect, the intent of a user, or the reliability of a physical sensor.

## How to read the results

* **For ProjectR or a different user-facing product**, start with the next section, then the chapters on [agreement](docs/Agreement.md), [human interruption](docs/Synthesis.md), [handoffs](docs/Handoff.md) and [shared failure sources](docs/Provenance.md).
* **For infrastructure**, start with [bounds on totals and latency](docs/Reliability.md), [missing interactions](docs/Overlap.md), [changing the monitoring policy](docs/Migration.md) and [diagnostic order](docs/CheckOrder.md).
* **For the mathematical research program**, follow this report in order. Each chapter explains a question that survived the previous model. [The research map](docs/ResearchMap.md) accounts for every source module. The [proof index](docs/Proofs.md) links individual statements to Lean source and lists transitive logical dependencies.
* **For the quickest hands-on introduction**, build the [lab](docs/Lab.md) and compare [the six-unit deadline](examples/recovery-6.json) with [the seven-unit one](examples/recovery-7.json). Then change one assumption in the [authority](examples/private-authority.json), [agreement](examples/agreement.json), or [fault dependency](examples/roots-gap.json) example.

For the most direct answer to the synthesis question, jump to **section 16** or [the combined compiler](docs/Architecture.md). The [reference input](examples/design.json) is short enough to read and change.

The mathematical claims below point to checked definitions and proofs. Some examples are checked as concrete statements in Lean. Others are runs of verified algorithms on supplied data with separate executable tests. Each engineering proposal is an interpretation to validate. No priority claim is intended for the mathematics.

---

## 1. Start with a concrete disagreement in ProjectR

One useful boundary appeared in the ProjectR specifications themselves. At the inspected local revision, the product description associates marking with a touch, immediate feedback and preservation of the mark. The host contract puts the haptic before submission of the mark command. The architecture calls out the preservation of *accepted* marks across a crash. Audio is described as being secured in pieces. The relevant revision, sections and line numbers are in [Agreement](docs/Agreement.md).

These observations suggest a question with a much smaller audience than the whole codebase.

**When a person feels the tap response, what exactly may they rely on if the phone dies immediately?**

Four meanings are worth separating.

1. The host registered the touch.
2. The capture subsystem accepted the command.
3. The record of the mark will survive recovery.
4. The audio the person meant to mark will be there and can be played.

A person can be asked to experience two short alternatives. In one, an immediate animation acknowledges the touch and a later element conveys persistence. In another, the response is presented as the durable confirmation. A person can judge whether these imply the right promise without reading a reducer, a generated trace or a proof. An engineer or agent can then translate that promise into a set of crash points and assertions.

### The example that changed my view of the lattice

Suppose the live view distinguishes an attempted mark from no attempt. Recovery distinguishes a completed mark from no receipt. In the middle, an attempt is pending. We require confirmation on completion, forbid it on absence and allow either response while pending. This is deliberately a *hypothetical* obligation.

| History | Live view | Recovered view | Allowed |
|---|---|---|---|
| Complete | Attempt | Receipt | Yes |
| Pending | Attempt | No receipt | Either |
| Absent | No attempt | No receipt | No |

Each observer has a legal policy. Live can answer yes on any attempt. Recovery can answer yes only on a receipt. Now demand that both be able to tell independently whether the same confirmation was given. Live forces the first two decisions to coincide. Recovery forces the last two to coincide. The first and last decisions must differ. No protocol using those independent readings can meet the strengthened obligation.

[CommonDecision](Delegation/CommonDecision.lean) proves this example and the general theorem. Link two histories if any required reader cannot tell them apart. A common binary policy exists exactly when no chain of such links connects a required positive to a required negative. **Both views can distinguish the endpoints.** Testing only the endpoint pair misses the failure.

If we can split a group by making a true decision bit accessible, we can price that change. If a split is physically or institutionally unavailable, lock it. The minimum-cost solution is a weighted hypergraph cut. The lab can show two equally cheap repairs, one granting only completion and one granting attempted marks too. In the second, the recovered record would have to distinguish pending from absent. If there is no way to persist the distinction before a possible failure, this repair cannot be bought. Lock it.

The cost of a policy is the sum of the prices of groups in which that policy gives both answers. That cost is submodular. It follows that the union and intersection of the positive regions of two cheapest policies are again cheapest. For finite inputs this yields a particularly useful output for a product owner. Show the most conservative and most permissive optimal policy. Their difference is exactly where equally cheap solutions leave a real choice. The choices may be coupled. [DiscretionRange](Delegation/DiscretionRange.lean)

The related fractional model is exact at every common rational precision. Charge each ambiguous group in proportion to the spread of its members' levels. Sweeping a common threshold over those levels yields a whole binary policy costing no more than the average. [Coarea](Delegation/Coarea.lean) and [Whole](Delegation/Whole.lean) prove both directions. This is one part of the program where a continuous optimization idea survives intact. The proof uses the particular per-group pricing rule.

### What I would actually build

Add a small matrix of synthetic crash traces around command submission, acceptance, durable metadata and closure of the relevant audio piece. For each trace, keep identifiers that let a reviewer join the touch, the core event, the recovery result and the playback assertion on the same run. Render the shortest disagreeing histories in a human review surface. Keep the full trace, model, expected observations, version and replay route available to the agents running it. If the contract permits different displays at different times, encode those as separate obligations.

The example establishes a distinction worth checking. I did not run ProjectR, establish the timing of an actual write, determine which histories are reachable on device, or identify a product defect. In particular a haptic could intentionally be confirmation of input alone. The impossibility applies only if both parties must reproduce the same decision from those exact two readings.

---

## 2. What the earlier discussion got right, and what needs correcting

The original insight is that changing notation changes the computations that become easy. I would add a second effect. A notation can change *which participant can perform a computation independently, before the result is needed*. A proof trace, a screenshot and a three-word status can expose different relevant distinctions to different readers, even if one could in principle compute all three from the same underlying history.

### Nic's RFC is a starting point

[Nic’s model](https://github.com/nicc/werkin/blob/main/notes/model.md) and [RFC 002](https://github.com/nicc/werkin/blob/main/rfcs/rfc_002_what_an_artifact_can_tell_apart.md) make room for several meanings. My earlier characterization of one mandatory hub per project was too strong. I also do not read the model as requiring every human to understand every artifact. It describes a need for shared understanding between the relevant parties. The RFC distinguishes a reading that never invents a difference from a reading that preserves a needed difference. A static blank display can pass the first test. An agent’s detailed trace may go beyond the coarser meaning. Its extra distinctions are legitimate when they serve a different question, such as reconstruction after a crash.

On a common set of possible histories $X$, an observation $r:X\to R$ partitions histories by equal output. Say $a\preceq b$ if $a$ is a function of $b$. This is an order on observations up to recoding. Pairing readings gives their join. Their meet gives the most information recoverable from each independently. The chain in the ProjectR example is how that meet can lose a distinction that each observer sees in isolation.

A specification uses another order. With an interpretation in a common universe of behaviors, each requirement denotes an allowed subset. Conjunction is intersection. The join under inclusion is union. Turning the union of two implementations' behaviors into a compact useful platform-independent contract is another problem. Treating a program as a producer of behavior, a trace as an observation of it, and a rule as a constraint on it avoids several category mistakes.

A local reducer may refine a coarse chart after projection. That is a claim to establish by a simulation, trace argument or suitable conformance evidence. A map dropping fields does not by itself establish a Galois connection. Partial overlap does not by itself provide a unique, consistent way to assemble all the views. Agreement among two views can be vacuous if every possible pair of their outputs is compatible. The [interaction results](docs/Overlap.md) quantify how much disagreement can survive even very rich lower-order agreement.

### Where I would extend the RFC

Index sufficiency by a decision, its owner, the information available at decision time, and the allowed futures. Then distinguish six contracts.

| Contract | Question to write down | Typical witness of failure |
|---|---|---|
| Fidelity | Is this the promised rendering of the given meaning? | A case with the wrong label, including an incorrectly constant renderer |
| Sufficiency | Can the decider choose an authorized action on every case they might confuse? | A family with no common acceptable action |
| Production | Can the proposed speakers compute and deliver that evidence? | A private fact that no permitted sender knows in time |
| Maintenance | Can future answers be updated from what survives? | A shortest event continuation that separates supposedly identical states |
| Reproduction | Can another reader or a future refresh recover the same decision or record? | A chain of forced equalities or a discarded bit needed on refresh |
| Assurance | Could different decisions still produce identical reports after allowed errors? | Two possible fault explanations or a larger incompatible family |

An artifact can satisfy several contracts. A generated statechart may be excellent for navigation. An assertion supplied independently of the generator can make it useful for verification as well. A test mechanically derived from code still has value for stability, differential behavior, consistency of a transformation, or checking an independent invariant. The weak point is a shared wrong assumption on both sides of the purported check.

For the gardening and changing-requirement ideas in the supplied discussion, I would retain the questions they provoke. Which examples will the next agent imitate? Which constraints still express today's product promise? An executable guardrail can preserve an outdated decision exceptionally well. A rewrite can erase evidence that nobody realized was needed for migration. The timing and migration results below give concrete ways to investigate those risks. They do not license a general preference for rewriting or a fixed percentage of verification effort.

---

## 3. What would it mean to compile a team?

Consider a conventional build. The compiler needs a source language, a target language, and a statement of what translation must preserve. Give team design the same discipline.

* The **input** specifies possible histories, permitted responses, who can distinguish what and when, the effect of each experiment, and the resources that may be used. Histories can include the user's intent. If no one knows it, a judgment or experiment must make it accessible, or the response must work for every still-plausible intent.
* The **output** can be a subset of installed artifacts, a protocol for requesting readings, a division of authority, persistent state, and a schedule. Each proposed output uses an explicit language of available implementations. A richer language may admit a cheaper team.
* The **guarantee** quantifies over every required history and every allowed outcome of a move. The chosen actions are permitted, the hard resource constraints hold, and any optimum is relative to the named objective and alternatives.

The engineer designing the workflow can see a table containing all possible worlds. The person or agent executing it cannot see which row is real. For example, a designer can specify what to do in every combination of outage and consent. A release bot can branch only on the answers its role actually receives. That separation is the difference between a plausible diagram and an executable organization.

### A little formalism that travels well

Let $W$ be the histories we undertake to handle, $A$ the actions and $G(w)\subseteq A$ the permitted actions in history $w$. Let $v$ be the decision maker's view. Then the exact single-reader condition is

$$
\exists p\;\forall w,\ p(v(w))\in G(w)
\quad\Longleftrightarrow\quad
\forall z,\ \bigcap_{w:v(w)=z}G(w)\ne\varnothing .
$$

Here one can restrict $z$ to reachable views, or supply an inhabitant for unused inputs. It is useful to read the right side as an algorithm. Group cases by what the reader can tell apart. Eliminate every action some case in a group forbids. Either pick a survivor or return the group that defeated the brief. [Core](Delegation/Core.lean)

For a unique correct answer this reduces to separating every conflicting pair. When several actions are legal, three cases allowing $AB$, $BC$ and $AC$ defeat that shortcut. Each pair has a common choice. No single action works for all three. One needs the conflicting *families*. The mere presence of discretion changes a graph problem into a hypergraph problem. [Discretion](Delegation/Discretion.lean)

There is an important organizational fork here. A single reader can choose from a cell intersection. If two agents must act compatibly without exchanging observations, we must choose *functions* of their private readings, together. If they must broadcast a bit, someone has to be able to compute it. If either of them may act, a deliberately asymmetric authority rule may remove the need for a message. [Coordination](Delegation/Coordination.lean) and [Distributed](Delegation/Distributed.lean)

### From the existence of a policy to its synthesis

The [planner](Delegation/Planner.lean) works on a state $s$ that the acting team can use. It can finish with a legal leaf or select a move and succeed on both possible answers. For depth $d+1$ the recurrence is

$$
W_{d+1}(s)=\operatorname{Stop}(s)\lor
\exists q\in M(s),\ \forall a\in\{0,1\},\ W_d(T(s,q,a)).
$$

At depth zero only a stop is permitted. An unreachable answer can be sent to a trivially successful state when the semantics justify its impossibility. The search produces a tree. Soundness and completeness connect this recursion to the independent definition of a valid tree. The dual says what a failure means. For each offered first move there is a defeating reply. Trying to find one unlucky world that defeats **every possible** protocol is generally too much to ask.

For positive-duration deterministic questions about a fixed case, [Acquire](Delegation/Acquire.lean) proves that any successful affordable tree can be pruned. A question with only one reachable reply adds no information. Removing it preserves the answer on every actual case and leaves a subsequence of the questions previously asked. That justifies finite search over useful splits and preserves any nonnegative additive meter. The [scoring theorem](Delegation/Score.lean) permits objectives monotone in the two child scores. Charging once for a license used on either branch needs additional bookkeeping.

There is no master theorem claiming that all the modules in this project compose for free. Each chapter makes some extra structure explicit. The general recursion gives a place to *put* that structure. The difficult work is proving which states, actions, costs and symmetries it is sound to forget.

## 4. Where to put a person, and which tools to build

### A deadline can force unnecessary judgment

A recovery review in the [first study](docs/Synthesis.md) classifies three possible facts. There is no mark, only the mark metadata, or both the mark and the playable phrase. A fresh product judgment for this case can be strict or lenient. The two judgments disagree only on metadata alone. A machine can ask about the mark or playback for one time unit each. The person takes $H\ge1$. The questions are sequential.

On the fastest possible worst-case schedule, **every** successful policy has to start with the person. A strict partial recovery forces a question about playback as well as judgment. A lenient partial recovery forces a question about metadata as well as judgment. Any machine question asked first wastes one unit in one of those cases. The bound is $H+1$.

At $H+2$, ask about metadata first. If it is absent, reject. Otherwise try playback. If it succeeds, accept. Only the remaining cases need judgment. The latter plan minimizes interruptions on *each* case, so any mixture of case frequencies gives the same recommendation when interruptions are the objective. At $H=5$ we obtain the six versus two result. That ratio is not a prediction about actual interrupt rates. [Review](Delegation/Review.lean) and [ReviewFrontier](Delegation/ReviewFrontier.lean)

A related [regret theorem](Delegation/Regret.lean) shows that the fastest worst-case team can cost arbitrarily many times more on a weighted workload. Both the price of human review and the case mix vary in that family. This gives me a specific thing to question in a team's weekly metrics. Does a target for the slowest case force us to interrupt people on the common cases?

If the choice is stable, the sharper change is to ask once, record *which cases the answer governs*, and reuse it. That changes the premise of fresh private judgment. A risk with deploying agents is repeatedly paying to resolve something already settled. Another is carrying a decision far beyond its scope.

### Why the right artifact may be a pair of artifacts

For a fixed installed design $D$, jobs can sometimes be solved independently. Let $K(D)$ be its cost, $P_j(D)$ the permitted plans for job $j$, and $w_{jx}$ a frequency weight. The verified portfolio objective is

$$
\min_D \left(K(D)+\sum_j\min_{p\in P_j(D)}\sum_x w_{jx} C_j(p,x)\right).
$$

Every required case has to be handled on time even when its weight is zero. Every probe actually used must have its prerequisites. A reviewer can have permission to read a million-line artifact without being required to do so. If jobs queue for the same person or one changes the next, solve the coupled job or model the queue separately. [Portfolio](docs/Portfolio.md)

Consider paying five for stable scenario keys and six for replay. Each is useless alone. Checking one job by hand costs eight. At two jobs the pair wins eleven to sixteen. A rule that accepts only improvements from adding one artifact at a time can be stuck forever. **The unit of investment is sometimes the smallest complete route from evidence to action.** This is a precise sense in which good representations can compound. The same mechanism creates liabilities when a silently shared prerequisite breaks.

A second study holds the facts and people fixed. If both parties must announce the same release decision, first announce readiness and ask for consent only on ready cases. At deadline four the weighted public human charge is two. At three the contract fails. Letting the person with consent own the final release while the other party has a fixed action makes a one-unit workflow possible, with no need to *publish* consent. Private judgment still occurs. This is a proposal for an authority change to consider separately, never permission for the optimizer to grant itself that power. [Private gate](examples/private-4.json) and [changed authority](examples/private-authority.json)

### Failure should teach the designer something

The [diagnostic](Delegation/Diagnosis.lean) extracts a subset that remains impossible and becomes possible after any further deletion. That is inclusion minimality. A smaller example elsewhere in the input may exist. With time to read every static probe, a minimal conflict lies in one indistinguishable group and needs at most as many distinct cases as there are actions. Deleting each case enables a different action.

At a tight deadline a binary decision can require arbitrarily large minimal counterexamples. Include a healthy system and $n$ possible isolated failures. Each unit check covers one failure. At time $n-1$ the healthy case cannot be certified. Delete it, and always say unhealthy. Delete any failure instead, and the remaining checks fit. [Deadline](Delegation/Deadline.lean)

Try the same brief twice, first at the real deadline and then with time for a complete survey. If both fail, inspect the missing distinction or the allowed responses. If the second succeeds, look first at scheduling, caching, parallelism, or what the deadline really protects. This is a useful error message for a proposed team design.

## 5. Agent-only artifacts and the direction of a conversation

A repository can be available to everybody while the effective information at decision time is extremely uneven. A person may know the question and have no interest in decoding the trace. An agent may have the trace and no access to the question. That asymmetry is an opportunity.

### A sharp price for naming the question

Let the agent hold an arbitrary table of $n$ independent binary facts, in the sense that every bit pattern is possible. The person knows which fact is needed. With a public deterministic bit protocol and no free signal from timing or speaker selection, the exact worst-case condition for $b$ bits from the person and $c$ from the agent is

$$
n\le 2^b c.
$$

Partition the facts into blocks, let the person name one block and return its contents. Even unlimited alternation cannot improve this feasibility frontier. A stronger theorem says that **one actual run** of *any* correct dialogue must satisfy the inequality using that run's two lengths. You cannot hide all the expensive questions on the cheap-answer paths. See the [proof and its assumptions](docs/Direction.md).

For 4,096 facts, eight bits of direction reduce the necessary worst-case reply to sixteen bits. At a price of twelve per bit of direction and one per bit of response, a sixteen-bit reply remains optimal for every table size $16\cdot2^b$. The answer interface can stay fixed as the project doubles. The name of the question grows by one bit. This is evidence for trying a good vocabulary for questions before increasing the size of every handoff. A natural-language question costs more than its mathematical index.

This model also yields the negative answer about work alone. If any path asks a person for a bit, an environment in which that bit is sufficiently expensive makes the dialogue arbitrarily poor relative to sending the whole table. If it never asks, it needs the whole table in the worst case. With unit prices, a short address and one answer are far cheaper. One bit identifying the price regime can select between optima. When prices instead lie within a known multiplicative range, there is a corresponding robustness bound. [Underdetermined](Delegation/Underdetermined.lean)

### The price of an assurance claim

Contrast lookup with checking whether two independently held versions are identical. The verdict is one bit. Exact deterministic communication can still require as many bits as an entire input in the model of [Equality](Delegation/Equality.lean). A short question is possible because of the *structure of the desired function*. Short answers by themselves tell us very little.

[Communication](docs/Communication.md) compares three superficially similar claims about a compact parity signature.

1. Choose a distinct pair first. With $k$ fresh independent uniform rows, the exact fraction of matrices missing the difference is $2^{-k}$. Repeating the same row leaves the same blind spot.
2. Fix any short encoder first. Some pair collides if it encodes fewer bits than the arbitrary input. A pair chosen after seeing the encoder has a different guarantee.
3. Choose a finite suite first and fit a parity encoder to it. For $n>k$, every suite of at most $m$ unequal pairs admits $k$ rows precisely when $m+1<2^{k+1}$. Beyond that threshold some suites fit and some do not.

This is why I would annotate an agent-generated check with *when* the examples were chosen, what was fitted to those examples, and what new evidence could still contradict it. The proof is about this signature family. It supplies no failure probability for a real agent or a release workflow.


## 6. Different human and agent clocks

The initial phrase “phase difference” admits several meanings. One role may sample less frequently. Work can be based on an old capture. A particular event can be invisible between check-ins. A decoder can lose track of which cycle it is in. Each calls for a different remedy.

### When a review should happen

Take the simplest kind of judgment with real order structure. An owner will accept a recovery delay up to some threshold. Or a fixed benchmark passes up to a certain load. One comparison asks whether a proposed setting is on the right side. The model allows any integer threshold in a given range.

A batch of $b$ questions about the same threshold can produce only $b+1$ ordered outcomes. Over rounds with adaptive cut locations, the exact capacity is the product $\prod_i(b_i+1)$. For 1,024 possibilities, one review needs 1,023 comparisons. Two need 62. Five need 15. Ten need 10. Under a total worst-path budget the best batch sizes are balanced. Choosing the sizes adaptively cannot beat that limit. Choosing the *positions* adaptively is crucial. [Feedback](docs/Feedback.md)

Suppose a reviewer keeps seeing the same frozen capture. If the target can drift by $s$ before deployment and allowed error is $t$, the capacity for a nonempty starting set is zero for $s>t$. Otherwise multiply the product by $2(t-s)+1$. Additional rounds can hurt. With six comparisons, tolerance four and one unit of drift per scheduled cycle, exactly three cycles can handle 81 possibilities.

Now let each round actually take fresh measurements. Starting at the end with allowable interval width $2t+1$, each batch of $b$ comparisons followed by uncertainty of width $d$ changes the backward capacity $C$ to

$$
(b+1)\max(0,C-d).
$$

On the same four-cycle schedule the frozen plan manages 36 candidates and the best fresh plan 216. With identical disturbances the larger batches can be placed later. A delay just before the decision loses information accumulated by all preceding rounds. Scheduling a new review without refreshing its evidence can be a particularly expensive mistake.

For a stronger obligation, the team must always be within tolerance *after* drift and *before* the next readings. With one comparison per cycle and drift up to $s$ in either direction, sustainable tracking needs $t\ge2s$, even with an initially exact value. This suffices if the initial interval is short enough. The [variable-batch result](Delegation/Variable.lean) extends the impossibility to arbitrary adaptive schedules when no individual batch size can keep up. With fixed uncertainty overhead $h$ and incremental cost $c$ per comparison, the optimal positive batch sizes $j$ satisfy $c(j-1)j\le h\le cj(j+1)$. [Cadence](Delegation/Cadence.lean)

**What to try with design work.** Repeat a hidden duplicate and reverse the order of options. If answers change with context, the first discovery is that there is no single stable ordered target of this kind. A better model might separate audiences, change the task, or explicitly allow a person to learn by using the prototype. The proof should tell you which assumption to test.

## 7. Markets, shared goals and finite attention

The [Agoric open-systems paper](https://papers.agoric.com/assets/pdf/papers/markets-and-computation-agoric-open-systems.pdf) and [Spawn](https://www.waldspurger.org/carl/papers/spawn-ieee-tse-feb92.pdf) are useful precedents for computational resource allocation. The question here is narrower. If every participant is cooperative, can we use one common tariff to recover the workflow we would choose under separate hard budgets?

### A price can miss the only feasible workflow

Imagine $k\ge2$ accounts with cap $c\ge2$ each. There is a one-bit job. Each of $k$ specialists spends $kc-1$ in one account and zero elsewhere. One generalist spends $c$ in each. Only the generalist fits. Yet every nonzero nonnegative linear price vector in the model makes a specialist strictly cheaper than the generalist. Take the least-priced account. Its price times $kc-1$ is below the cost of the generalist when the minimum is positive. If the minimum is zero, the specialist is free and the generalist still costs something.

The gap is close to the worst possible for equal prices. A cap-feasible design costs at most $kc$ in total, so no account of a cheapest plan under equal prices can exceed that amount. The construction forces $kc-1$. Even perfect cooperation and truthful costs do not remove the gap. The obstacle is indivisibility and the budget contract. [Frontiers](docs/Frontiers.md)

If pooling across $k$ jobs is allowed, rotate the specialists. The average fits. Starting with no reserve may still leave no affordable first job. For a repeated rotation charging $s$ per specialist, a common starting reserve $b$ suffices exactly when both $s\le kc$ and $s\le b+c$. [Pool](Delegation/Pool.lean)

This suggests a role for prices. Let agents offer alternatives describing their prerequisites, outcomes, worst paths and resource use. Check the hard constraints first. Retain the nondominated alternatives. Use agreed prices, estimates, or a regret criterion to choose within them. Let signals about scarce review time change what agents request. If all actors share the goal and the allocator can see the bids' relevant facts, the resulting mechanism can simply be a cooperative scheduler. The work here proves no equilibrium, truth-telling incentive, or protection against manipulation by strategic bidders.

### Can the team keep working forever?

[Capacity](docs/Capacity.md) gives a stronger constructive result for recurring work. Specify a finite set of public modes, integer accounts, and a finite menu of workflows in each mode. The workflow is selected before either of two outcomes occurs. Each outcome can add allowance, incur charges and change the mode. Surpluses carry forward. Every prefix must be affordable.

The following coincide in this model.

* For every finite horizon there exists some successful plan. Different horizons may use different plans.
* One protocol works forever, with no memory bound specified.
* One **finite table** works forever. After initialization, its row and the observed outcome bit suffice to select the next row.
* A terminating search can produce such a table. Otherwise it returns a finite horizon that cannot be guaranteed.

Along any infinite path through finitely many modes and finitely many nonnegative integer accounts, some mode repeats with all balances at least as high as before. Greater balances cannot disable an earlier workflow here. A plan can return to the earlier row and forget the extra slack. The proof formalizes the ordering argument, search termination, controller construction and local verification. It promises neither a small controller nor a fast search.

For on-call work I would name the replenishing resources and define what counts as finishing a shift before estimating a rate. A plan that can only keep an incident open forever has failed a delivery obligation. Expiring credits, tired people who become slower, delayed refunds and workflows that disappear with higher balances require a new description.

## 8. An experiment can buy the right to learn later

A static decision tree safely drops a question whose answer is known. That rule becomes dangerous the instant questions change the system.

In [a capture example](docs/Dynamics.md) a failed recording can be investigated by restarting or by taking a snapshot. The snapshot always reports the same acknowledgment. It preserves a replay that resolves the problem in one more step. Restart gives two possible answers, but it also erases the fast evidence. By making archive access expensive, **every informative first move can be made arbitrarily worse than the uninformative one**. Remove archive access and those first moves cannot guarantee the answer at all.

This is why I would price an artifact partly by the future experiments it enables. A deterministic fixture, a preserved input, a stable event key or a usable reproduction environment may have little to say about the present incident. Losing one can eliminate the only route to a later decision.

For a hidden set of possibilities $B$, an action $q$ and public reply $a$, the next belief is the union of allowed successors of every case in $B$. The action must be legal in all of them. This reduction is proved against independent hidden-state executions. Iterating from no winning beliefs finds states from which delivery can be forced. Iterating from all beliefs removes those from which legality cannot be maintained. With $N$ hidden states, there are at most $2^N$ beliefs. The two fixed points need not coincide. [Experiment](Delegation/Experiment.lean), [Attractor](Delegation/Attractor.lean) and [Perpetual](Delegation/Perpetual.lean)

### An exact cost of rework

What if every higher change requires the lower work to be settled and then invalidates it all? In a deliberately severe serial model, the planner is uncertain which one component is tracked. There are $2n$ hidden worlds, $n$ commands and one acknowledgment. Completion needs exactly $2^n-1$ commands. Assign weight $2^i$ to pending component $i$. Every legal command spends exactly one unit of the total.

Install boundaries that really stop both invalidation and prerequisites crossing them. A partition into lengths $n_i$ now costs exactly $\sum_i(2^{n_i}-1)$ commands regardless of successful interleaving. Twenty components cost 1,048,575 in one block, 2,046 in two balanced blocks and 124 in four. The proof also optimizes placement with an installation charge. [Invalidation](docs/Invalidation.md)

This is almost the opposite return curve to keys plus replay. Shortening a chain makes the next split less valuable. Building a prerequisite can make the next component *more* valuable. Before arguing about the economics of documentation, find out which mechanism is operating. A boundary requires a test showing that changes on one side leave the relevant result on the other side valid.

## 9. A handoff has a future tense

Let $s$ be an internal state, $T$ the transition rule, $r$ the promised reading. For a sequence $u$ of permitted future events define

$$
F_s(u)=r(T^*(s,u)).
$$

Preserving $r(s)$ is sufficient to display the current answer. Preserving the **function** $F_s$ is the criterion for maintaining the answers with no further access to the past. Equal stored codes must imply equal functions. Conversely the functions themselves can serve as the canonical maintained states. Requiring the literal stored code to equal a fresh recomputation adds a stability condition under updates. This uses the familiar [residual construction](https://web.stanford.edu/class/archive/cs/cs103/cs103.1264/guide_to_myhill_nerode). [Memory](docs/Memory.md)

### A generated test a product person can understand

A provisional [handoff machine](examples/handoff.json) has two durable designs, a cache-only phrase, a mark without audio and two final outcomes. The six source states produce three display words. The smallest exact maintained handoff has five states. Both durable designs have identical behavior under the given events. Cache-only and durable look the same now and after every single event. The shortest distinguishing continuation is **relaunch, then play**.

This is the kind of artifact I want an agent to bring to review. It contains a specific experience the owner can judge and an explanation of why a shorter demo missed it. With $v$ current outputs and a shortest separating test of length $d$, at least $v+d$ maintained states are necessary. The theorem is sharp for every $d$. The [handoff compiler](docs/Handoff.md) constructs the transition table and shortest tests. It assumes deterministic total events, all listed initial states possible, and the specified observations. Adding “restore from backup” or “show pending” can change the answer.

### An alert with a one-bit display

A rolling gate asks whether at least $k$ of the last $n$ requests missed a target. If it receives only arrivals, the exact minimum at a nonconstant threshold is

$$
\binom{n+1}{k}\quad\text{maintained states}.
$$

Read newest to oldest until seeing $k$ misses or $n+1-k$ successes. Older bits then cease to matter. The proof builds a compact numbering and shows how every distinct retained behavior can be exposed by a future sequence. If the stream also supplies the true departing bit, $n+1$ states suffice and are necessary. Implementing that departure service from scratch requires remembering the full window in its own model. A small consumer may be benefiting from a very expensive upstream promise. [Rolling](Delegation/Rolling.lean) and [External](Delegation/External.lean)

Choosing more thresholds has diminishing marginal cost in *states*. Rounding up to whole bits breaks that law. In a seven-event window, threshold 3 alone needs 56 states. Adding 2 gives 63, adding 7 gives 60, adding both gives 67. The two individually free changes together exceed a six-bit allocation. [SharedMemory](Delegation/SharedMemory.lean)

### The size of the replacement can hide the migration cost

Start with a minimal 11th-miss monitor over 10,000 requests. A sender who still knows the whole old window may send one message immediately. The recipient sees future arrivals. The new answers have to be correct from the agreed cutover onward, on every continuation.

| Destination | Fresh bits | Extra bits for immediate cutover | Arrivals before a switch with no extra bits |
|---|---:|---:|---:|
| Tenth miss | 112 | 4 | 10 |
| Eleventh miss | 121 | 0 | 0 |
| All thresholds 1 through 11 | 121 | 10 | 10 |
| Twelfth miss | 131 | 14 | 9,989 |

The bundle would have fit into the same bit budget from the start. Immediate conversion still needs ten bits that were never encoded. Even moving to a **smaller** representation can need information that has disappeared. A one-step policy change in the other direction can cost almost a whole window of waiting. [Migration](docs/Migration.md)

The general immediate quantity is the largest number of distinct destination states inside any one old state. Different old states can reuse the same labels. The full proof reduces the rolling problem to gaps between the old thresholds, includes the futures occurring during a grace period, and computes the earliest feasible cutover. The numbers refer to optimal abstract encodings. A raw log, preexisting replay, restricted source, privacy rule or operational memory budget changes the result.

For a product change, ask three separate questions at design review. What would we need from a clean start? Which facts would a conversion require today? When can we start truthfully without them? This gives a concrete way to decide what future flexibility is worth preserving without collecting everything indefinitely.


## 10. When an infrastructure team can decide from local metrics

A useful test for a dashboard is to synthesize **two populations satisfying everything it shows**. Pick one just inside and one just outside the release budget. Hand those populations to the instrumentation owner and ask which additional observation would separate them. Sometimes the best possible evidence is already on the screen and the missing piece is an argument.

### Service counters

Take $H$ common requests and $s$ services reporting $b_i$ Boolean flags each. A request is bad if at least $k$ flags coincide. The exact test for $m$ bad requests, with valid counts and $0\le m\le H$, is

$$
km\le\sum_i\min(m,b_i),\qquad
(s+1-k)(H-m)\le\sum_i\min(H-m,H-b_i).
$$

Think of placing enough flags on the bad requests and enough clear entries on the good ones. A cyclic placement proves that both inequalities together are sufficient. Every number between the minimum and maximum is possible. A release threshold can be classified by two scans. If undecided, the implementation can construct bordering populations. [Reliability](docs/Reliability.md)

With 100 flags per service across five services and 10,000 shared requests, one flag sufficient for failure implies a range from 100 through 500. A target of 150 needs alignment evidence. At a three-of-five threshold, counts 9,000, 40, 30, 20 and 10 permit zero through fifty misses. More flags in the first service cannot supply the other two on any request.

### All the pairwise overlaps

Suppose we have *every* table formed by dropping just one of $d$ binary variables. Then any two compatible full histograms differ by a signed integer times the alternating parity pattern. Along each edge of the Boolean cube, the changes at its ends must cancel because their sum was reported. The entire ambiguity is one integer. Nonnegativity bounds that integer. With $H$ observations there can be at most $1+\lfloor H/2^{d-1}\rfloor$ possibilities for positive $d$, and the bound can be attained. [Overlap](docs/Overlap.md)

For three flags look at the four rows $000,011,101,110$ and the four rows $001,010,100,111$. Every pairwise table is the same. A majority fails on three rows in the first population and one in the second. Repeat each row 2,500 times. That gives 7,500 versus 2,500 bad cases even with perfect pairwise data.

One extra joint cell, such as the number of all-clear requests, determines the entire table. For an exact event count there is a dichotomy. Either it is invariant under the parity shift, or on these reports it takes as many extra labels as reconstructing the entire histogram. With a tolerance of 100 events, three-flag majority over 10,000 needs just five supplementary bits in the worst case, compared with twelve for the exact count. A release verdict may need even less. The extra sender must actually see the joint event. Simply adding another pairwise table will never help here.

### Serial latencies

For nonnegative integer durations on a serial path, use *sums*. A union of local overruns misses compensation by faster stages. With two complete but unpaired stage histograms $X,Y$, deadline $D$ and allowed misses $z<H$, every pairing is safe exactly when some integer split $a$ satisfies

$$
\#(X>a)+\#(Y>D-a)\le z,\quad 0\le a\le D .
$$

There is a dual rejection test. Failure of both tests yields two concrete matchings. This is related to [Makarov’s bounds on sums with fixed marginals](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=3510&wshow=paper). [Serial](Delegation/Serial.lean) returns the finite evidence.

Even when we add every locally late request ID, a cyclic shift of *on-time* durations can change zero end-to-end misses to 99 in the 10,000-request example. Better local percentiles cannot resolve the ambiguity. The observations have to preserve how much slack was present on the same request.

A third stage breaks the completeness of local splits. The ratio between the best such upper bound and the truth can grow without limit as the number of stages grows. A smaller example even defeats arbitrary additive rational prices on individual duration entries. With deadline eight, use the following histograms.

| A | B | C |
|---|---|---|
| 0, 1, 2, 3, 4, 6 | 0, 1, 2, 3, 4, 6 | 0, 1, 3, 3, 7, 8 |

For $n$ copies of each, the exact maximum is $6n-(n\bmod2)$. One copy permits five misses. Two permit twelve. Why? The mean total is nine. To miss everywhere, every sum must equal nine. Every eight at C consumes one occurrence of one from A or B. All remaining ones must be paired in triples of the form $(1,1,7)$. Their number forces $n$ even. The construction provides the matching permutations. Any valid local additive certificate must scale to the double copy, so it cannot certify five in the single copy. [Replication](Delegation/Replication.lean) and [Price](Delegation/Price.lean)

This is another limit on a price system, distinct from indivisible budgets. Here a tiny global divisibility argument captures evidence that a richer set of separate local prices cannot. A real trace with parallel work, queueing, retries or missing spans needs its own composition rule.

## 11. Timing, routing and the information in a shift change

### One missing signal

In a periodic maintenance task a worker must accumulate $n$ units of pending work and then consolidate them. With $n$ slots, the correct sequence is forced. Without an outside clock it takes $n+1$ internal states. A reliable signal at the action itself reduces that to one. An earlier signal trades timeliness for countdown memory.

Now allow **one silently lost signal, once during the entire lifetime**. For correctness at every step, the requirement returns to $n+1$ states for every lead time. The long silent interval can place the worker in every phase with incompatible future obligations. With $r+1$ consecutive notices ending at the decision and at least one surviving per cycle, the exact cost becomes $r+1$ states for labeled notices and $\min(n+1,2r+1)$ for identical ones. [Timing](docs/Timing.md)

A team that sees an empty inbox has to know whether nothing happened, the delivery failed, or the information has yet to arrive. In this model an observable gap, an explicit resend option, a guaranteed label, or tolerance for lateness would change the problem. Reporting “one summary per cycle” leaves out most of the relevant contract.

### The verdict can be the wrong thing to remember

[Relay](docs/Relay.md) combines private conversations, hidden resource balances and repeated jobs. In the worked example, triage selects one of two reviewers. A joint answer is required. The next shift must perform an independent check. The selected reviewer has just spent the capacity the next shift would need. At the handoff the scheduler sees only a single retained bit.

There are two successful one-bit encodings, equivalent under renaming. **Keep the route.** A bit recording the first verdict cannot work, although the verdict was the entire purpose of the first conversation. If the successor needs the verdict too, two bits are necessary and sufficient. [Verdict only](examples/relay-verdict.json) and [route available](examples/relay-trace.json)

This is one of the more complete synthesis results. The compiler combines private speaking rules, local decisions, a reporting source and encoder, and a controller across jobs. The key proof justifies taking the maximum charge *separately in each account among cases with the same report*. Different accounts may have different worst histories. That is exact when every fresh case can follow any of those histories. A persistent hidden state can invalidate the reduction. Alternation from an unknown phase and arbitrary repeated choice can have identical one-step possibilities and opposite sustainability judgments. [Persistence](Delegation/Persistence.lean)

### Paying for uncertainty about capacity

Two possible bills of $(1,0)$ and $(0,1)$ each cost one. If the recipient must safely allocate work before learning which occurred, the ambiguous report can require reserving two. With flexible follow-ups and full utilization, sustainable operation requires being able to reconstruct the exact bill in the [settlement model](docs/Settlement.md). Any collision wastes capacity that a finite initial reserve can only postpone.

At a later settlement date order may become irrelevant. For $d$ workers and $n$ assignments with all distributions possible, the exact number of bills is $\binom{n+d-1}{d-1}$. Four workers and 64 assignments take sixteen index bits versus 128 bits to send every assignment separately. A delay limit of four jobs and separate whole-bit reports for two workers makes four frames of three cheaper than three frames of four on twelve jobs. The optimum accounts for rounding. A header fee or an earlier due date could reverse the preference.

My practical translation is to design a handoff backward from the recipient's next scarce decision. The answer, the provenance, the unfinished work and the remaining capacity can each be the essential field in different handoffs.

## 12. What a service target secretly commits the team to

Take a six-minute visual check, two-minute relaunch and two-minute export. Any failure blocks release. All combinations are possible. Run serially and require a correct verdict for every random seed. Impose an *expected* detection-time target for each class of defect on every input where that defect is present. Expectation is over our choice of order. We do not assume defect frequencies.

Give visual ten minutes and the other two a common target. At two minutes the target is impossible. At three, every valid workflow has to start with the short checks and split their relative order evenly, up to irrelevant behavior after the verdict. At four, the original visual-first order can appear at most one sixth of the time. This share is attainable. [CheckOrder](docs/CheckOrder.md)

The proof at three minutes fits in a design review. The two short checks' single-defect detection times along a clean prefix sum to at least six. Their targets also sum to six. Wasting even a little of that prefix on anything else pushes the average above the target. At four, visual first adds twelve to the sum while only two units of slack are available.

For arbitrary positive check lengths $p_i$ and targets $D_i$, the constraint for every subset $S$ is

$$
2\sum_{i\in S}p_iD_i\ \ge\
\left(\sum_{i\in S}p_i\right)^2+\sum_{i\in S}p_i^2.
$$

Only cumulative groups ordered by target need testing. A separate worst-case deadline must cover the whole clean run. The proofs construct exact finite lotteries, identify forced phases, and quantify how much of an existing order can be retained. This lets a team ask for the *smallest operational change* consistent with a service goal. A prerequisite such as building a binary for the other checks invalidates the independence of the catalog and needs explicit scheduling constraints.

### What has to be public

The display shown to a human, the whole public conversation and the inputs available to private readers are distinct objects. Consider a deterministic public discussion with simultaneous rounds, no private channels, freely chosen message alphabets and arbitrary Boolean inputs. Two agents each know one of two checks. Both must pass. The human can see a single red or green lamp. If everyone hears the coordination, even the best sequential conversation needs three distinguishable records. Simultaneous replies need four. A trusted agent who sees both facts could get away with two.

For general all-clear, let $k$ be the fewest roles whose views jointly cover all flags. Let $d>0$ be the round budget, $k=qd+r$ with $0\le r<d$. The least possible number of distinct complete public records is

$$
1+d(2^q-1)+r2^q.
$$

The result applies to every pattern of overlapping views. Balance a minimum cover across rounds. The lower bound has to rule out clever encodings and adaptive speakers. It uses cancellation over signed input weights to extract enough senders to cover the work from any public strategy. [Publicity](docs/Publicity.md)

If the only permitted disclosure is the *first* failure in a fixed priority order, a different rule emerges. Each round advances through the longest consecutive segment seen by one actor from the current position. A greedy prefix report determines everything any compliant public strategy could already have disclosed. The bound survives unrestricted parallelism. With ten workers and 1,000 flags, two designs can both give each worker 90% visibility, put nine readers on every flag, and give every set of nine flags a common reader. One needs two rounds. The other needs 112. The difference is the alignment of access with the order of the work. [Striping](Delegation/Striping.lean)

Requiring **less** detail in the authorized release can make a public protocol impossible. A strictly binary all-clear conversation needs one actor who can see everything, however many rounds are available. The answer determines what may be revealed along the way. Moving the collaboration inside a smaller trusted boundary changes this conclusion. The record count measures distinctions. Sensitivity, token length and human attention each need their own measure.


## 13. The most useful bridge I found

Three different exercises had started producing the same numbers. One allocates a distributed review. Another compresses a rolling history. A third plans how long a later change will take. Here is the precise connection, including where it stops.

Let $f(j)$ be *any* output label determined by the number of positives among $n$ independent Boolean positions. Mark every $k$ for which $f(k-1)\ne f(k)$. Let $g$ be the longest run of unmarked positions. The length of the longest constant interval in the output table is $g+1$.

Assume one owner per flag, deterministic simultaneous public rounds, every assignment possible and an exact verdict. In a separate streaming experiment, start with an arbitrary full window and observe only incoming flags. For a change of policy, the sender of any supplemental message knows the starting window. Then

1. **Memory and conversation.** The minimum number of maintained states for all future outputs equals the minimum number of public records for the decision with unrestricted rounds.
2. **Deadline.** For nonconstant $f$, the shortest discussion attaining that number takes exactly $g+1$ rounds.
3. **Change.** Beginning with the minimal monitor, $b$ supplemental bits and $t$ arrivals suffice to recover the entire *then-current* window exactly when $b+t\ge g$.

Hence asking whether the least-disclosing public discussion can finish in $b+t+1$ rounds is equivalent to asking whether this migration can succeed. These are equivalent *feasibility questions*. There is no physical conversion of waiting time into a private message. [ThreeClocks](docs/ThreeClocks.md)

### Why this happens

If the count function changes anywhere, future events can be chosen so that the newest bit becomes decisive after all older original bits expire. The streaming state must preserve it. Once fixed, shrink the window and shift the change points if that bit was positive. Stop when the residual question is constant.

In the conversation, take the first varying message. Its sender has exactly one binary input and so has revealed that flag. The two values generate disjoint public histories. Symmetry means it does not matter which flag we take first. Restricting to the two possible values gives precisely the same recursion as the stream. At the optimum, revealing an extra flag on a branch that could already stop would add unnecessary distinctions. Long flat stretches in $f$ force serial decisions on some path. They are also where the old monitor can safely have forgotten the most history.

This was a useful constraint on the research itself. It is easy to label these disciplines “related”. Here a number derived from the work alone controls several designs because the input and observation assumptions agree exactly. Change who can see which flags, let actors coordinate privately, or replace the rolling update rule, and one must re-establish the bridge.

### Four of twelve

For a threshold of four failures among twelve checks, the rolling state count is 715. The minimal public record count is 715 too. Getting there takes nine rounds. With one, two or three rounds the optima are 4,096, 1,415 and 958. Three supplemental bits save three of eight waiting steps for a full-window migration.

The three-round policy starts with eight owners. If zero or three report failures, ask two more. If one or two do, ask three. Stop at four or above. In the last round reveal all remaining flags only when the answer is still unsettled. Fixing the two initial batch widths before seeing any answers forces at least 1,030 records, even allowing adaptive identities and early termination. That crosses the boundary from ten index bits to eleven. [TenBits](Delegation/TenBits.lean) checks the separation. The independent [test program](scripts/test_lab.py) counts 1,030 records for the fixed 8, 2, 2 calendar.

For threshold functions, [Kowshik and Kumar](https://arxiv.org/pdf/1105.1242#page=10) obtained a closely related binomial expression in a broadcast block-computation model. Here the quantities are single-instance public records, rounds and rolling memory. This report makes no claim to a literature first.

## 14. What exactly does “keep it in sync” mean?

I would distinguish three promises for a generated feature map or decision log.

* Today it supports a correct action.
* Tomorrow we can keep producing the correct actions from what survives plus observed changes.
* Tomorrow we can reproduce the same record that running the original procedure from scratch would produce.

The second can cost strictly less than the third. This matters when deciding what generated material an agent may discard.

### A general way of making a record maintainable

For each record consider the record the protocol would have produced after *every common future sequence of edits*. Separate two starting states when one of those futures would have changed what the protocol said. This is the coarsest refinement of the original reading for which updates are well defined. What is less obvious is whether the same distributed team can produce it.

Suppose every new private view after any one edit can be computed by a **single** old role given that edit. That role may differ by recipient and edit. A shift, a copy and a local transformation satisfy this. Then one can realize the refinement with the same participants and number of rounds. Each sender supplies the hypothetical replies it can locally simulate. Earlier rounds provide the necessary simulated histories. Every prefix becomes maintainable. If the original final record was already maintainable, the transformation adds no final distinctions. It can move disclosure earlier, and arbitrary computation or a large alphabet may be needed. For Boolean views, even one bit per sender per round suffices as an existence result. [Rehearsal](Delegation/Rehearsal.lean) and [SmallReplies](Delegation/SmallReplies.lean)

Now let a future live bit equal the disagreement of client and server versions held by two different owners. A central recorder can remember the current live bit and the disagreement using four states. Three separate owners speaking publicly must distinguish all eight input triples, even with unlimited rounds. Combine parts of two histories assigned to the same record. If their combinations change the required agreement, the local speakers cannot have kept those histories together. [JoinedView](Delegation/JoinedView.lean)

### A synthesis result and an unbounded price gap

For two public rounds, one owner per Boolean position in a rolling window and an arbitrary output table, optimal renewable records can be sought among just $n+1$ first-round prefix lengths. Ask the newest $b$ owners. For each answer, identify remaining coordinates whose individual change could still affect some completion. Reveal the essential coordinates and refine for future updates. This reduces the protocol forms to compare. The work table itself may still be large. [Renewal](docs/Renewal.md)

For any count-based decision and any positive round budget, a suitable one-off optimum can initialize a monitor for all future verdicts **without paying for more public distinctions**. Allow the monitor to keep only the residual information. Insist on reproducing the literal fresh review and even the two-round all-clear question has an unbounded extra cost in index bits across problem sizes.

At twelve owners, the first contract needs 127 initial public records and the second 208. The ongoing all-clear monitor then needs only thirteen states for the verdict itself. Those are three different numbers for what people call “the context needed by the task”. [Downstream](Delegation/Downstream.lean) and [RecordChoice](Delegation/RecordChoice.lean)

An audit trail can legitimately need exact replay. A routing index may need only correct future dispatch. Before adding synchronization checks, identify which consumer would be harmed by a regenerated artifact using a different route to the same answer.

## 15. How much independent evidence do we have?

The deepest mistake in counting artifacts is to count a shared failure many times. Assume every healthy check reports its true reading. When a source is bad, every check depending on it can report any value. Assume at most $t$ faulty sources. This is a worst-case model, with no failure probabilities.

For each pair of cases requiring different answers, delete the checks touched by any set of at most $2t$ sources. A surviving check must distinguish the pair. This is necessary and sufficient for recovering the answer under silent errors. If reliable diagnostics identify the bad sources, replace $2t$ by $t$. Rival explanations of one transcript may blame different sources. When the sources are identified, both explanations have to agree on which evidence to ignore. [Provenance](docs/Provenance.md)

With discretion, test compatible families of explanations for a common acceptable action. The [portfolio implementation](Delegation/Assurance.lean) for unique decisions finds the cheapest checks covering the necessary demands. If the whole catalog is insufficient, [MissingCheck](Delegation/MissingCheck.lean) returns a concrete gap. An empty source list for a check asserts immunity to the modeled errors, a claim deserving especially careful review.

### Why a tiny minority can be decisive

Give each check the ability to bypass exactly two named sources out of $n$, depending on all others. Assume at most one faulty source. A fixed checklist must include every pair. Otherwise two opposite verdicts can blame the two members of an omitted pair. Conversely a complete set permits correction. Under a given suspect, all checks bypassing it must be truthful. A candidate of the opposite verdict runs into the check bypassing both the candidate and the real suspect.

At twelve sources there are 66 checks. Let the eleven bypassing the suspect report true and the other 55 report false. **True is mathematically forced** under these assumptions. The truthful fraction can shrink toward zero. And for more than four sources, every pair of checks still shares at least one possible cause of error. Requiring pairwise disjoint sources would reject this perfectly adequate collection. [Minority](Delegation/Minority.lean) and [SharedCauses](Delegation/SharedCauses.lean)

Adaptive review can choose a pair whose answer eliminates a remaining explanation. For $n\ge3$ the exact worst-path count is $n+\lfloor n/2\rfloor-1$, hence seventeen at twelve. The lower bound even holds when all corrupted answers were chosen consistently before the dialogue. The installed menu and the number of checks run are different design quantities. [RobustReview](Delegation/RobustReview.lean) and [ConsistentAnswers](Delegation/ConsistentAnswers.lean)

For a real app I would list the source of expected behavior, the fixture, the runtime instrumentation, the replay adapter, and the pairing key. For a service I would include the clock, cohort filter and sampling decision. Test a claimed bypass by deliberately changing that one dependency in a synthetic environment. If every route depends on the same wrong definition of success, independent execution of every route can still certify the wrong product.


## 16. A combined compiler for a team

I wanted a stronger answer than separate theorems about observations, durability, and source errors. So the last study puts them into **one executable optimization problem**. Here is its input.

* All possible starting states, an action permission for each, and a deterministic transition for every common event.
* A set of readers who will each receive one private handoff. They cannot trade messages afterward. Each sees the subsequent public events in order.
* A catalog of artifacts, who may see each one, its fee, its healthy values and the sources on which those readings depend.
* A maximum number of bad sources initially, whether the reader is told which failed, a hard limit on persistent bits per reader and a cost for provisioning those bits.

The output is a set of installed artifacts, a prescription for each reader, an agreed choice wherever the work allowed discretion, and a common finite transition table. The initializer itself is executable. It infers a code from the reader's private, possibly corrupted data and never needs the hidden state at runtime. [Architecture](docs/Architecture.md) gives the full construction.

### The synthesis theorem

Let $V_i(x)$ be all initial reports reader $i$ might see in state $x$. For a candidate policy $p$, use its responses $F_x$ to all common event sequences. Independent readers with $b$ bits apiece exist **if and only if**

* for every reader $i$, any overlap between $V_i(x)$ and $V_i(y)$ implies $F_x=F_y$, and
* there are at most $2^b$ distinct functions $F_x$.

The lower bound allows different private codebooks, initialization routines and update systems. The construction attains it with **one shared state numbering and update table**. Any initial state consistent with a reader's evidence gives the same code. Once initialized, no permanent memory premium is needed to remember the errors, the evidence, the reader's identity or how the conclusion was reached. This depends on faults occurring at initialization and a reliable common stream thereafter. Initial decoding itself can be expensive.

There is a further structural result when $p$ has yet to be chosen. Draw an equality link between the destinations reached by applying any common event sequence to two initially confusable states. Take chains of links. A common state-dependent binary policy exists with unrestricted memory exactly when no chain connects a compulsory yes to a compulsory no. **The links in the chain can come from entirely different future sequences.** The proof in [CommonFuture](Delegation/CommonFuture.lean) allows infinite state spaces. The finite compiler optimizes under the memory cap as well.

For example, a counter starts somewhere between 0 and $n+2$ and advances to saturation. An initial observation confuses just 0 and 1. Require yes at 0, no at $n+2$, either elsewhere. Each tick moves the one ambiguous pair forward by one position. A single policy on the counter works through horizon $d$ precisely when $d\le n$. At $n+1$, every neighboring pair is forced equal somewhere in the history. No amount of memory can help. If the same state may receive a different permissible answer depending on how it was reached, *one bit works forever*. Give the ambiguous pair yes at initialization. Give everyone no after a tick. [DriftingChoice](Delegation/DriftingChoice.lean) and [ClosingTime](Delegation/ClosingTime.lean)

This is a reason to ask who cares whether the same present state implies the same treatment. A receipt representing a past commitment may legitimately depend on history. A pure classification of current eligibility may have to be reproducible. Neither is a safe default to impose silently.

### What comes out on the mark example

The [synthetic brief](examples/design.json) has a durable, staged and absent mark. At the endpoints the indication must be positive and negative respectively. The owner permits either for staged. A public finish event promotes staged to durable. An interruption takes staged to absent. The two endpoints remain fixed. No choice of current label for staged lets it merge with either endpoint, because of those two different futures.

| Changed assumption | Optimal installation charge | Persistent bits per reader | Total |
|---|---:|---:|---:|
| Clean handoff | 4 | 2 | 10 |
| One bad source, reliably identified | 9 | 2 | 15 |
| One bad source, silent | 15 | 2 | 21 |
| Silent, current decision only | 12 | 1 | 15 |
| Silent, future decisions with a one-bit cap | — | — | Impossible |

The units are illustrative. Adding one bit across both readers costs three. At total 21 the live indicator gets the attempt signal, the helper gets a pending ledger and both get a durable receipt, journal and independent replay. A second rendering from the same journal does not buy a new route around that journal's failure. With reliable identification the optimal set costs six less. That figure is a break-even budget for a diagnostic **inside this model**, before considering any failure of the diagnostic itself.

The [optimality theorem](Delegation/BuildTeam.lean) compares the returned design with *every* permitted installation, every legal policy and arbitrary initializers and local finite-memory implementations. [Initialize](Delegation/Initialize.lean) proves that the actual decoding and transitions recover the prescribed results for every permissible handoff and event word. The table is output from running that algorithm. [ClosingTime](Delegation/ClosingTime.lean) also kernel-checks a smaller two-instrument calculation directly, where the optimum grows from five to ten.

This is the strongest constructive answer I have to the initial question. It goes from a description of work and available access to a runnable organization of evidence and decisions. It cannot decide the legitimacy of the promise, the real physics of a crash, which observations a human can reliably distinguish, or whether an instrument has the independence assigned to it.

### What would I protect first?

The price of producing a reading and the price of losing it differ. I ran the [sensitivity experiment](scripts/sensitivity.py) on the combined design. It re-solves the work in Lean on 173 variants, including every subset of the seven offered artifacts. The Python driver changes the input and summarizes the executions. Only 31 of the 128 catalogs admit a team. Seven are inclusion-minimal. The cheapest installation is unique, although a particular rule for the discretionary case need not be.

| Instrument made unavailable | Original setup fee | Cheapest total after removal | Increase |
|---|---:|---:|---:|
| Attempt signal | 1 | 27 | 6 |
| Pending ledger | 2 | 27 | 6 |
| Durable receipt | 2 | 27 | 6 |
| Record journal | 4 | 22 | 1 |
| Independent replay | 6 | 26 | 5 |
| Journal rendering | 5 | 21 | 0 |
| Audit sample | 11 | 21 | 0 |

The one-unit signal is more expensive to lose than the six-unit replay. Losing both the attempt signal and pending ledger costs the same as losing either alone. The replacement uses a different complete route. Losing both the journal and its rendering raises the cost to 28. Losing replay and the normally unused audit sample together makes the task impossible. **Zero marginal contribution to today's optimum says little about the value of an option after the next failure.** Withdrawing an instrument from the catalog is different from corrupting its output silently. The planner knows about a withdrawal and may redesign before the next job.

Next I added one extra possible shared source of error to each of the 21 pairs of instruments, retaining their existing dependencies. Seven of the changes make the original installed menu insufficient even if the policy can change. The largest penalty comes from tying the independent replay to one of attempt, pending ledger or durable receipt. The cheapest recovery costs 26. Jointly contaminating the two complementary private signals has no effect on the optimum in this example. They serve different readers. Shared risk matters through the **distinctions each reader still needs to make**.

Finally, hypothetically opening the attempt signal to both readers lowers the optimum to 19. Opening the pending ledger to both lowers it to 20. These are upper limits on how much a change of access could save here, subject to explicit approval and physical feasibility. Two silent source failures defeat even the full catalog. A strong first investigation would therefore examine whether the replay and the three low-cost checks actually depend on the same assumption.

## 17. How I would put this into practice

### A narrow pilot on a product team

Choose one promise with a known ambiguity. For ProjectR I would begin with what the feedback after a mark signifies. Use a controlled synthetic recording. Identify the build, cut point and intended phrase. Keep the metadata record and the playable content as separate observations. Ask the owner to judge the two shortest experiences where the intended confirmation differs. Include a “neither” option, since the proposed vocabulary may itself be wrong.

Then do the following on the same histories.

1. Ask a person who owns the promise to specify which actions are required, forbidden or left open. Capture the basis for the decision and where it expires.
2. Ask an agent to produce a table of events, the observations available to the live and recovered views, and the derivation of each expected answer. A second review should look for the same assumption quietly supplying both evidence and expectation.
3. Run [agreement](examples/agreement.json) on the proposed readings. Run [context](examples/handoff.json) for shortest tests and [design](examples/design.json) for the independent maintained decision. The examples represent different hypothetical contracts. Translate the chosen one into a consistent brief before using any output operationally.
4. Replay both predicted agreements and predicted disagreements on the actual implementation. A missing event, timing distinction or inaccessible sensor refutes the model. A disagreement with a confirmed product promise is a candidate implementation defect.
5. Run the proposed workflow in shadow beside the current process. Measure missed promises on held-out scenarios, owner interruptions per case type, time to a reproducible trace, and how often the proposed report had to be reopened. A one-time human judgment and a recurring human interruption belong in separate columns.

I would treat discovery as an outcome. If the person changes their mind after seeing a replay, version the obligation and preserve the case that changed it. A model that exposed the wrong question has already provided value.

### A narrow pilot on an infrastructure team

Choose one serial path or a precisely defined group of flags. Fix the cohort, observation unit, missing-value semantics and release decision. On a permitted test dataset temporarily preserve the aligned reference. Make a second copy containing only today's counters and tables. Hold back the join when running the proposed decision procedure.

1. Compute the feasible range and ask for two extremal reconstructions. Have a service owner inspect whether they violate real process constraints, such as a stage that never executes on a failed predecessor.
2. Compare the range with the hidden reference for the same window. Any reference outside the proved range signals a problem with modeling, data translation or measurement. Investigate it before making a release recommendation.
3. Add a single candidate reading. In the three-flag example an all-clear joint count can be sufficient. On the latency path a genuinely end-to-end duration may be much simpler than preserving every intermediate join.
4. Record the share of windows that still need alignment, false clearances, false blocks, bytes written, review latency and time to diagnose a hidden disagreement. Keep validation windows and failure families outside the fitting process.
5. Before dropping the old instrument, run the proposed migration against representative histories, including a changed threshold. Decide in advance whether an uncertain window blocks release, asks for more evidence, or uses a different temporary policy.

The [pilot worksheet](docs/Pilot.md) is designed to be filled in once per contested decision. I would begin with the smallest instrument that makes a prediction a team member can disprove. There is little reason to model the whole company to decide what happens at one handoff.

### What to prune in an agent-heavy repository

For every durable artifact, identify its consumer, the action it enables, the part of the promise it owns, how it is refreshed and the evidence that could contradict it. Try removing it from the agent's context while preserving the rest of the workflow. Then try removing its production entirely. These tests answer different questions. An artifact the agent never opens can still be the source of its best test.

Keep the human route short. It should expose the promise, a choice, an important counterexample and the consequences of changing the answer. Keep the detailed machine route precise enough for a fresh agent to replay, check versions and challenge assumptions. Record what was actually loaded, how the evidence was produced and why the policy applies here. A human need not read the whole route. Someone must be accountable for the boundary where a machine-produced result becomes an authorized action.

## 18. What failed, what survived, and what remains open

| Tempting simplification | What broke it | What I would keep |
|---|---|---|
| One canonical representation for everything | Different readers can each act legally yet lack a common reproducible answer. | State the exact shared obligation and who needs it. |
| Count overlapping documents as corroboration | One bad source can invalidate many readings. | Check whether rival explanations still fit after common failures. |
| Prune every uninformative step | A snapshot can have a known reply and preserve the only affordable later experiment. | Prove the state is static before pruning. |
| Use one scalar value for all resources | A unique feasible design can lose under every linear tariff. | Hard constraints and nondominated plans first. |
| Use a single average time for feedback | Repeated interpretations of stale data have different capacities from fresh measurements. | Name the observation time, decision time and expiry. |
| Solve today and regenerate the rest later | Current verdict, future verdicts, fresh record and conversion each have different costs. | Choose a maintenance and migration contract explicitly. |
| Optimize every local view, then compose | Marginals, authority and hidden balances all lose consequential correlations. | Return global counterexamples before investing in more instrumentation. |
| Decide whether each future separately can be handled | Consecutive equalities at different times can rule out any one consistent policy. | State which parts of the answer have to be independent of history. |

There are important open problems, and I would order the next research by how much it could change an actual decision.

**First, learn the observation model.** Today the engineer supplies a deterministic view or an explicit fault envelope. A real agent selects what to retrieve. Two runs with the same files can make different mistakes. Fit candidate view models using held-out task pairs and test for systematic blind spots. The theorem I would want next bounds the decision loss when a learned representation occasionally collapses a required distinction. That would require a stated data-generating assumption or a robust error budget.

**Second, synthesize when to reacquire evidence.** The combined solver takes one initial reading. The dynamic planner permits interventions. Merging them with role-specific observations, intermittent access, asynchronous replies and persistent hidden regimes is a real extension, not an option flag. A useful restricted case is a single paid opportunity to synchronize during a shift. Ask which histories make that opportunity necessary, and whether its value can be captured by a small sufficient statistic.

**Third, distinguish delivery from preference discovery.** The formal studies normally assume specified acceptable actions. A jig may help people discover the acceptable set or change the product itself. Model pilot alternatives as actions that change both beliefs and preferences, and require a human to decide which changes are legitimate. An optimized questionnaire can concentrate attention on a disputed case, but it cannot establish what a user deserves.

**Fourth, scale by preserving disagreements.** The reference solvers deliberately enumerate finite alternatives. A practical compiler will need compositional reductions, symbolic constraints or specialized optimization. For a proposed decomposition I would demand a proof that every consequential pair or family of indistinguishable histories still has a representative. Test whether a summary adequate for one job remains adequate after the next job is attached.

**Fifth, measure the value of redesigning the work.** The largest benefit in several studies comes from changing a promise, the observation boundary, the right to act or the frequency of refresh. Those changes alter the feasible set. They belong in explicit proposals for owners, priced against improving the implementation under the old contract.

## 19. What was checked

The project began with five Lean modules and 21 named results on delegation. The original open target was to turn a condition for sufficient observations into a costed adaptive plan. The [research map](docs/ResearchMap.md) tracks how the studies grew from there, including the counterexamples that forced revisions. The library now contains **2,093 named statements in 307 modules**, including those 21 and many supporting lemmas. That is 2,072 additional statements. It is not a count of novel theorems.

The standard-library-only project uses Lean 4.19.0. A clean build and the [audit](Audit.lean) inspected the dependencies of 5,987 theorem declarations including generated auxiliaries. The only logical axioms encountered were `propext`, `Classical.choice` and `Quot.sound`. The [check script](scripts/check.py) checks source registration, declarations and transitive axiom dependencies, rejects warnings and common proof escapes, and generates the [proof index](docs/Proofs.md). Classical existence arguments and executable implementations are identified separately in the chapters.

The [lab](docs/Lab.md) provides 26 study types and 73 example inputs. The [executable tests](scripts/test_lab.py) cover 22,000 valid inputs including the examples and reject 43 invalid ones. The [certificate tests](scripts/test_certify.py) replay nine full portfolio or private-team plans or impossibility claims in Lean and reject four altered results. That certificate path applies to those two input kinds. The other studies rely on their library theorems and executable checks. The test counts are deterministic checks on constructed inputs, with no claim to statistical coverage of real teams.

I did not verify fresh claims about social-media posts. The gardening and changing-requirement themes here come from the supplied discussion. The references embedded in the report and chapters identify related published work and the RFC. A systematic search to establish novelty remains outside the scope of this investigation.

The JSON boundary, native executable, rendering, test generators and this explanatory report are ordinary software and prose. Lean checks mathematical propositions over the typed definitions. It does not certify the faithfulness of a real-world brief, physical observations, a UI, or a product decision. [Build and reproduction instructions](README.md) include the clean audit and test commands.

## My conclusion

I would describe the work of an engineering lead as deciding which distinctions the team is responsible for preserving, **and who is allowed to forget the rest**.

The most interesting output of a team compiler is often a refusal with evidence. Here are two experiences this workflow cannot distinguish. Here is a sequence of events that will expose the difference. Here is the cost of acquiring the missing evidence. Here is the smaller promise under which it really would be safe to forget. Sometimes the owner can use that information to make a better product decision. Sometimes it leads directly to an engineering change.

That is where human and agent roles can be genuinely different. A human can make a consequential judgment from one short experience. An agent can hold the detailed machinery that identifies it, reproduces it and checks its consequences across thousands of cases. The shared object is the promise they are jointly responsible for keeping.

