# What an artifact needs to remember

A team has just seen one incident in the last three requests. In one history it was the newest request. In another it was the oldest. For an alert at two incidents the two histories give the same current count and the same green light. One more incident makes the first history red and leaves the second green.

The count suffices for today's answer. If the next message gives only the incoming event, that count is inadequate as the **maintained** representation. [Alert.sufficient_now_insufficient_later](../Delegation/Alert.lean) checks the two histories.

## Three questions behind a single reading

Let $s$ be the private state, $e$ an edit or incoming observation, $T(s,e)$ the next state, and $r(s)$ the answer the team needs. Extend $T$ to finite sequences by folding the edits in arrival order. Form the response function

$$
F_s(u)=r(T^*(s,u)).
$$

Two states are equivalent for maintenance when these functions agree on every future sequence, including the empty one. This is the familiar residual idea behind [Myhill–Nerode equivalence](https://web.stanford.edu/class/archive/cs/cs103/cs103.1264/guide_to_myhill_nerode), expressed here for deterministic output machines.

1. A display for this moment may identify any two states with the same $r$.
2. A summary used to initialize a continuously operating monitor must preserve all distinctions between different $F_s$. For a nonempty domain this is also sufficient for some decoder and update algorithm. One may choose a representative for each reachable summary and simulate the next step from it.
3. Sometimes the team requires that incremental updates produce **exactly** the same stored code as a fresh computation. Then equal summaries must also lead to equal summaries under each common next edit. This is stronger than giving the right observable answers.

[Memory](../Delegation/Memory.lean) proves these criteria. The residual itself is canonical and factors through any accurate implementation. Some existence proofs use choice. [Numbering](../Delegation/Numbering.lean) turns a dense numbering of the residual classes into a concrete finite-state code and matching lower bounds.

In terms of [RFC 002 §1](https://github.com/nicc/werkin/blob/main/rfcs/rfc_002_what_an_artifact_can_tell_apart.md), take the join of the observations induced by all allowed future continuations. A developer can keep a small human interface while an agent maintains a richer object underneath. To challenge a proposed compression, bring two histories it merges and a legal continuation where the required response diverges. This gives an executable regression case.

## One rolling alarm

Take a full window of $n$ Boolean observations. Every event supplies a new bit and drops the oldest. At every step, including the initial one, signal whether at least $k$ of the most recent $n$ observations were incidents. Assume exact deterministic answers, any initial window, any common future stream and no other source of information. Charge persistent information only. In particular a transient decode, computation and the static program have no charge in this measure.

The minimum number of states for $1≤k≤n$ is

$$
\binom{n+1}{k}.
$$

The minimum persistent bit count is its base-two logarithm rounded up. A one-bit output may need almost the whole window, as with the threshold of 51 out of 100, which takes 98 bits.

**Construction.** Read the window from newest toward oldest. Once $k$ incidents or $n+1-k$ nonincidents have appeared, any older positions can be filled with the opposite value. The resulting word has $k$ or $k-1$ ones. One extra leading flag makes every representative a word with exactly $k$ ones. [Combinations](../Delegation/Combinations.lean) gives an executable lexicographic rank and inverse. [Alert](../Delegation/Alert.lean) decodes, shifts, and re-encodes and proves the stored code agrees with a fresh encoding after every event.

**Necessity.** After $t$ arrivals the original window contributes only its newest $n-t$ bits. Any number $u$ between zero and $t$ of new incidents is possible. [Rolling](../Delegation/Rolling.lean) proves that comparing all such threshold decisions is equivalent to comparing arbitrary future answer sequences. If the newest bits differ, append $n-1$ bits containing exactly $k-1$ incidents. If they agree, reduce the question recursively, adjusting the threshold. [Band](../Delegation/Band.lean) proves that different representatives always have different futures. So no alternative memory layout or update algorithm can merge them.

## The interface moves the cost

Consider the 11th miss in a full 10,000-request window, a strict exceedance of a budget of ten.

| Responsibility | Exact persistent bits | Assumption |
|---|---:|---|
| Stand-alone threshold monitor | 121 | Receives arrivals only |
| Monitor fed both arriving and departing bits | 14 | Departures are valid and provided externally |
| Stand-alone source of exact departures | 10,000 | Must produce the departing bit from arrivals alone |

The second row follows from an exact $n+1$-state result at **every** nonconstant threshold. Updating a count suffices. For the lower bound choose one initial window per count. Below threshold put zeros oldest. Above or at threshold put ones oldest. For two counts on the same side one can feed a shared sequence of legal departures and arrivals that puts them on opposite sides. Different inputs on opposite sides already disagree. The construction respects the constraint that an outgoing bit must actually be the oldest bit. [Eviction](../Delegation/Eviction.lean) and [External](../Delegation/External.lean) prove it.

For the third row, a common sequence of fresh zeros exposes every original bit in order. The source cannot merge any two original windows. [Queue](../Delegation/Queue.lean) proves the exact price. These are separate interface models. Adding their bit counts presupposes a deployment that stores both states separately. A preexisting log may supply departures cheaply. Building a new exact departure service solely for the sake of the small monitor can be wasteful.

## Choosing which future policies to support

Suppose the owner may ask at any time for the current answer at any threshold in a set $K$. The monitor must preserve enough state for all of them even before it knows which will be used. [Thresholds](../Delegation/Thresholds.lean) constructs a joint code. If no threshold lies between one and the window size, one state suffices. Otherwise the newest bit must be retained. Conditional on a zero, continue with the same thresholds on the shorter window. Conditional on a one, lower each threshold by one. Sum the capacities of the two branches.

There is a faster calculation. Start with one state and let $p=0$. Visit the requested nonconstant thresholds in **increasing** order. On adding $k>p$, increase the count by

$$
\binom{n+1}{k}-\binom{n+1-k+p}{p},
$$

then set $p=k$. [Additional](../Delegation/Additional.lean) proves the increment only needs the previous largest threshold. [PolicySpace](../Delegation/PolicySpace.lean) implements the sweep by recursion over a descending input list. [Storage](../Delegation/Storage.lean) proves the bit rounding and the shared count result for departure-aware monitors. The closed form computes the optimal size. It does not claim a high-throughput implementation of updates on large windows.

Two conclusions are worth testing with an actual project.

* In the 10,000-request example, preparing for every threshold from 1 through 11 costs the same 121 persistent bits as preparing only for 11. Preparing for every threshold in the window costs 10,000 bits. Neither a blanket ban nor a blanket preference for flexibility follows.
* The state count is submodular in the requested thresholds. Each prefix of newer bits has to branch exactly when at least one threshold still needs it. This coverage effect gives diminishing marginal costs. **Whole bits can reverse the conclusion.** In a seven-event window, threshold 3 needs 56 states. Adding 2 yields 63. Adding 7 instead yields 60. All three need 67. Either addition alone is free in a six-bit allocation. Both together break it. [SharedMemory](../Delegation/SharedMemory.lean) proves both the general inequality and the exception after rounding.

Try [several policies on one stream](../examples/alerts.json), [the seven-event example](../examples/gray.json) or [majority](../examples/majority-rolling.json) in [the lab](Lab.md). The lab's independent tests obtain the minimal partition by refining raw windows through both successor events for every nonempty threshold set through seven events.

For a user-facing analogue, consider a rule for showing recovery help after repeated failures among a user's recent attempts. A screen recording may show the correct help state right now. A tool that lets an agent replay *the next attempt after different histories* tests a stronger contract. Whether that rule is good UX remains a question for product discovery. A count is a valid abstraction only for a product that actually uses a count.
