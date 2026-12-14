# What must a refreshed artifact reproduce?

A software team computes a release verdict from private checks. It wants to avoid running the review again on each arrival. This can mean at least two things.

* **Preserve future verdicts.** Initialize a different representation from the review. It must answer correctly after every future sequence of events.
* **Reproduce the review record.** The next event and the old record alone must yield the exact public record that a fresh review of the changed state would have generated. An observer can compare the two records directly.

This difference can cost an arbitrarily large number of index bits. It can also determine whether a proposed division of work is feasible at all.

## A general construction for distributed work

A hidden state $x$ changes by a publicly observed event $e$ to $T_e x$. Each role $i$ has a private reading $v_i(x)$. In each synchronous round everyone can use their private view and prior public replies. Communication is deterministic and cost here means the distinctions contained in the public record. Let $p_{\le t}(x)$ stand for its first $t$ rounds.

Call a record **stable** if equal records remain equal after applying any common next event. This is exactly what is needed for a well-defined update on reachable records. On a nonempty system this is also [the canonical update criterion](../Delegation/Memory.lean).

For every role and event, suppose there is a *single* old role whose reading determines the new reading, given the event. The supplier can change with event and recipient. Copies, shifts, local transformations and replacing a private bit by a known arrival all qualify. Now refine a protocol by comparing what it would have said under every hypothetical future. The new record identifies $x$ and $y$ through round $t$ exactly when

$$
p_{\le t}(T_w x)=p_{\le t}(T_w y)\quad\text{for every finite event string }w.
$$

[Rehearsal](../Delegation/Rehearsal.lean) proves four things.

1. This refinement can be implemented by the **same roles in the same number of rounds**. Each role supplies the hypothetical replies it can simulate. Earlier public replies contain the corresponding simulated past.
2. Every prefix is stable. Append an event to the front of each possible continuation.
3. Every stable way to retain the original information must distinguish at least these pairs. The new record is coarsest in the information order. It minimizes every cost that increases under refinement.
4. If the original *final* record is already stable, the transformation makes every prefix stable with exactly the same final distinctions. It may move a disclosure earlier, which can matter under a separate embargo.

The family of futures can be infinite. For Boolean private readings, [SmallReplies](../Delegation/SmallReplies.lean) proves that one bit per sender per round still suffices. Within a fixed earlier history, mark whether the sender's response could also have come from a false reading. The mark distinguishes precisely the possible responses. This is an existence proof. An efficient way of computing such marks for an arbitrary infinite system does not follow. Even when the final record is unchanged, the number of operations or messages may grow.

### A change in who owns a comparison

Suppose a public status is the current live bit. Two other roles privately know whether the client and service use the old or new schema. After a transition the live bit becomes the **disagreement** of their two versions. The central summary with the exact information needed for now and later is the pair (current status, disagreement). All four values are possible.

[JoinedView](../Delegation/JoinedView.lean) proves that any exact public initialization by the three separate roles must distinguish *all eight* inputs, regardless of rounds. Suppose agreement in the old versions and agreement in the new versions shared a record. Splicing one role from each history would preserve all the messages by induction on rounds, yet give a disagreement. The same argument applies within the mismatch cases. One simultaneous round revealing all three flags attains the bound.

A component authorized to see both versions can compute the disagreement privately. Alternatively, make the comparison result an explicit event when the switch occurs. Both changes alter the model. Extra discussion between the existing public roles cannot do the same job with the desired disclosure. This is a distinction between an artifact as a sufficient statistic and a team capable of producing it.

## Synthesizing two-round reviews

Consider $n$ Boolean flags with separate owners. Position zero is newest. A new public bit arrives at zero and all old flags move one step toward expiration. The required answer $F$ can be **any function of the window**, including one sensitive to order.

To search all possible stable two-round protocols with unbounded message alphabets, it suffices to examine $n+1$ choices.

1. Pick $b$ from zero through $n$ and reveal the $b$ newest flags.
2. Within this prefix, a flag is essential if changing it alone could change $F$ on *some* completion of the prefix. Reveal exactly the essential remaining flags in round two.
3. Apply the general construction above to this protocol. Equivalently distinguish two windows whenever one of these two rounds would distinguish them after *any* future arrivals.

**Why this suffices.** Normalize the prefixes of any candidate using the general construction. Its first round now reveals an initial segment. If the bit at position $i$ is visible, equal records after a common shift force equality at $i-1$ before the shift. Iterate. The second simultaneous round must reveal every essential bit within a first-round cell. If an essential owner could hide its bit, two completions differing only there would have the same transcript despite different answers. Conversely change inessential coordinates one at a time and the result stays fixed. Finally stability forces the full refinement in step three. The matching construction uses one-bit replies.

[Renewal](../Delegation/Renewal.lean) proves the prefix fact. [Decisive](../Delegation/Decisive.lean) proves the rule about essential bits. [TwoRounds](../Delegation/TwoRounds.lean) proves both directions, including the reduction in the information order. A general truth table may still have exponentially many entries. The reduction is in the number of protocol forms, with no claim that arbitrary work descriptions have short representations.

## Exact price for all-clear

In the first $b$ flags, let $i$ be the index of the newest failure and set $i=b$ if there is none. The earliest a common arrival sequence could clear that prefix is $b-i$ steps. At that time everything left of the old window could be inspected by round two. Therefore keep the first

$$
L(x)=\max\{b,\ n-(b-i)\}
$$

flags, including the first batch. This record suffices under every future. The second round reveals $L(x)-b$ more flags. [Expiry](../Delegation/Expiry.lean) proves that equality of these prefixes is exactly the required equivalence.

Set $r=n-b$. Counting possible retained prefixes gives

$$
P(r,b)=2^{\max(b,r)}+\min(b,r)\,2^{\max(r-1,0)}.
$$

When the newest flag is clear, recurse with one fewer first-round position. When it is a failure, a fixed number of additional flags must be distinguished. This yields $P(r,0)=2^r$ and $P(r,b+1)=P(r,b)+2^{\max(b,r-1)}$. [PrefixPrices](../Delegation/PrefixPrices.lean) and [Refresh](../Delegation/Refresh.lean) prove the lower and upper counts and solve the recurrence. [RefreshPlan](../Delegation/RefreshPlan.lean) chooses the first $b$ for which $P(n-b,b)$ stops decreasing, by a single monotone comparison per step. It returns the smaller width in a tie.

| Owners | Minimum records for future verdicts | Minimum records for a fresh record | First batch for fresh record | Index bits, verdicts → fresh |
|---:|---:|---:|---:|---:|
| 6 | 15 | 20 | 3 | 4 → 5 |
| 12 | 127 | 208 | 7 | 7 → 8 |
| 64 | 8,589,934,591 | 33,285,996,544 | 34 | 33 → 35 |

[ReuseCost](../Delegation/ReuseCost.lean) checks the numbers and proves an unbounded gap. For $n=2m$ the one-off count is $2^{m+1}-1$. For each desired gap, choose $m$ large enough. An unbalanced split pays for a large power of two. An almost balanced split pays for many copies of a slightly smaller power. Either one exceeds the chosen multiple of the one-off count.

### Why discarding the old format helps

[Downstream](../Delegation/Downstream.lean) proves that at every positive round budget and for **any decision based only on the count**, an optimal one-off discussion can also initialize a correct streaming answer. Ask in newest-first order, using the [optimal adaptive widths](ThreeClocks.md). Its public record refines the minimal rolling state. A monitor can decode that state and throw away any extra detail. This costs no extra initial public distinctions. That is an existence result for a well-chosen optimal protocol. An arbitrary policy with the same record count can forget a different detail.

[RecordChoice](../Delegation/RecordChoice.lean) puts both costs on the same all-clear task. For every $t$, there is a size and an index width $k$ that works for every future verdict while even $k+t$ bits fail for exact record reproduction. The bound compares **initialization records**. The ongoing all-clear monitor itself can use only $n+1$ states, tracking the age of the newest failure.

### Inspect a run

Run [refresh](../examples/refresh.json). With 12 flags and width seven, the first failure is at index six. Eleven flags are needed. The last bit expires on the next update so the program discards it immediately. The arrival of a clear flag can make the retained record grow to twelve, even while the verdict stays red. A new failure at the head can shrink it to seven. [ReplayWindow](../Delegation/ReplayWindow.lean) proves that updates from the retained prefix alone agree with a complete re-encoding for every arrival sequence. The displayed list deliberately shows the retained raw values. A compact 208-value enumeration would need eight bits. The JSON list is not a packed encoding.

For engineering, ask which observers can compare the regenerated evidence, and why. A dashboard may only need future alerts. A review tool showing its work under every edit may genuinely need the stronger guarantee. An audit log of what actually happened has a third contract, preserving the old record, which neither update condition captures by itself.
