# When the message arrives is part of what it says

Consider a worker that can put off one unit of maintenance, or consolidate exactly $n$ accumulated units at once. Pending work and free slots are two conserved accounts. Deferral transfers one slot to pending. Consolidation transfers $n$ pending units back to free slots. There is one job type. Every step must take an affordable action. No external clock, balance reading or unscheduled no-op is available.

In this toy model, more storage cannot eliminate the need for a clock. If there are $C$ slots in total and the deterministic worker has $m$ states, an indefinitely successful worker exists exactly when

$$
C\ge n\quad\text{and}\quad m\ge n+1.
$$

[Compaction](../Delegation/Compaction.lean) constructs a wheel of $n+1$ states. With fewer than $n$ slots a consolidation can never occur and deferral eventually runs out. [Phase](../Delegation/Phase.lean) gives the more surprising lower bound. On the same constant observation sequence, revisiting a controller state produces identical future actions. A nonzero difference in pending work over that loop would accumulate without bound in one direction. Thus the net transfer must be zero. A loop with a consolidation needs at least $n$ deferrals. A shorter nonempty loop cannot balance. This remains true for any extra **finite** capacity.

For the rest of the study take exactly $n$ slots. The action is forced at every phase, and one cycle lasts $n+1$ steps. The worker knows its starting phase. Introduce an external observer that can send signals before the worker decides. The following are minimum numbers of internal **states**. For fixed-width persistent bits round the base-two logarithm up. The sensor, channel, program and any state at the signal source are outside this memory charge.

## A pulse with a fixed lead time

A positive pulse arrives $q$ steps before consolidation. The other readings in the cycle are zero. Begin on the pulse. Write $p=n-q$.

$$
m_{\rm reliable}=\begin{cases}
q & p<q,\\
q+1 & p\ge q.
\end{cases}
$$

A pulse at the decision lets the worker act directly, using one state. For earlier pulses the worker counts down. If the silent tail after consolidation is shorter than the countdown, the same states can be reused without firing a second time before the next marker. Otherwise an extra waiting state is needed. Two merged countdown positions would reach the decision on different steps of an identical silent continuation. [Beacon](../Delegation/Beacon.lean), [Offset](../Delegation/Offset.lean) and [Pulse](../Delegation/Pulse.lean) show that the bound is tight, relate the target sequence to the maintenance process and check the infinite stream.

With $n=64$, identical signal volume gives the following answers.

| Lead $q$ | Worker states | Fixed bits |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 | 2 | 1 |
| 32 | 33 | 6 |
| 64 | 64 | 6 |

## A single silent loss

Suppose just one positive pulse may fail silently, even once over the lifetime of the service. Every step still has to be correct. [Dropout](../Delegation/Dropout.lean) proves that the required states jump back to $n+1$ at **every** lead. The gap between two surviving pulses contains a long silent word. For any two of its first $n+1$ positions there is a common number of further zeros that makes one position a consolidation and the other a deferral. A full counter ignoring the pulses achieves the bound.

This is a zero-error obligation. It does not predict the average consequence of a rare missed notification. A detectable channel fault, a resynchronization action or an acceptable delay would change the problem.

## Repair with redundant notices

Send $r+1$ notices in consecutive slots, beginning $r$ steps before consolidation and ending at the deadline, where $0\le r\le n$. Any nonempty subset may be delivered in each cycle, and a different subset may survive next time. Begin at the first scheduled notice slot. Compare two interfaces under exactly this loss pattern.

| Surviving message tells the worker | Minimum worker states |
|---|---:|
| The exact number of steps left | $r+1$ |
| Only that a notice arrived | $\min(n+1,2r+1)$ |

**With labels.** Stay idle until a notice arrives. A notice saying zero triggers the action. A notice saying $d>0$ starts a countdown. Ignore the absence of later notices. To prove necessity, deliver only the first notice. Every position along the countdown has a different required response to silence. The state before any notice must also handle a run where the last notice alone arrives. These $r+1$ situations cannot be merged. [Notice](../Delegation/Notice.lean) and [Repair](../Delegation/Repair.lean) verify the controller across arbitrarily many cycles.

**With identical pulses.** A cyclic waiting counter can infer the possible lead from the pulse's position, then switch to a separate countdown. The cycle needs $r+1$ positions and the countdown needs $r$. A plain $n+1$-state counter is better for long notice windows. The lower bound has two cases. Delay the next surviving pulse until the last possible slot. Along the resulting stretch of $n$ zeros, a controller with fewer than $n+1$ states must revisit some state. From then on, continued zeros never trigger consolidation. The $r+1$ possible pulse positions need different states since the same next pulse demands different times to act. None can double as a countdown state that must eventually fire in silence. [Blink](../Delegation/Blink.lean), [LabelCost](../Delegation/LabelCost.lean), [Unmarked](../Delegation/Unmarked.lean) and [Signals](../Delegation/Signals.lean) prove both bounds and the executable transitions.

A subtle conclusion follows. A lead-time label saves **at most one bit of worker memory** with this transmission schedule. Moving from one unreliable pulse to the redundant schedule can save arbitrarily many. Labels still affect the code, the cost of transmitting them and the difficulty of keeping transmitter and receiver synchronized.

For $n=64$ and one loss, two notices in the last two slots need two states with labels or three without. A lone pulse at cleanup needs one state when reliable and 65 if even one may be missed. Try [these values](../examples/signals.json) or inspect [the full transition tables](../examples/notice.json) in the [lab](Lab.md).

## What to try on a real team

* For an agent returning to a product task, compare a standing instruction, a fresh reminder at the decision point and a reminder backed by a durable pending flag. Model whether an ignored reminder leaves a visible absence or disappears silently.
* For an infrastructure worker, make it explicit whether an event is delivered before scheduling or after scheduling. Replay an omitted event, then replay two notices that say the same thing and two that identify remaining time.
* Charge the sender. A beautifully simple worker may be relying on an expensive stateful observer. The [rolling monitor](Memory.md) gives an exact example of this cost transfer.

None of these memory bounds is a measurement of human working memory or token use. The maintenance process is periodic by construction. Real queues usually require the [recurring game](Capacity.md), evidence about their arrival patterns, or a fresh model.
