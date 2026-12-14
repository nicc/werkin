# How much does it cost to change what the team remembers?

A team has an impeccably maintained, minimal summary. The owner changes one rule. Can an agent convert the summary into the one the new rule needs? The answer depends on **which histories the old summary merged**. The difference between the two file sizes is a poor estimate.

## A concrete surprise

Each bit is a miss or a success. Take the last 10,000 requests, interpreted as a full ordered window, and keep the exact minimal [rolling monitor](Memory.md) for the 11th miss. A team wants a different monitor. A sender with access to the original window can give a **single** fixed-width message now. A receiver has the old code, that message and all subsequent arrivals. Their deadline is expressed in arrivals. The new monitor must be correct on every possible continuation from the deadline onward.

| New requirement | Fresh persistent bits | Extra handoff bits for an immediate switch | Earliest switch with no handoff |
|---|---:|---:|---:|
| 11th miss | 121 | 0 | 0 |
| 10th miss | 112 | 4 | 10 |
| Every threshold from 1 through 11 | 121 | 10 | 10 |
| 12th miss | 131 | 14 | 9,989 |
| All thresholds | 10,000 | 9,989 | 9,989 |

The most striking row for product engineering is the bundle. If the team had included the ten other questions from the beginning, a carefully designed encoding could fit them into the same 121 bits. With the minimal 11-only code already deployed, it takes up to ten bits of **historical evidence** to support them immediately. Unused numeric labels do not help when the encoder never recorded which history actually occurred. With no history anywhere, that evidence is irretrievable until the old events expire.

The 12th-miss example has a precise waiting curve. With $b$ bits and $t$ arrivals the criterion is

$$
1+\max(0,9989-t)\le 2^b.
$$

Thirteen bits first suffice at 1,798 arrivals. One bit first suffices at 9,988. Every extra arrival can save **at most** one bit. Many arrivals save none. Try [the switch](../examples/migrate.json) and [the bundle](../examples/migrate-bundle.json) in [the lab](Lab.md).

## Why the maximum gap matters

Mark the old thresholds $K$ on 1 through $n$. The unmarked runs are gaps. Write a gap as $p+1,\ldots,p+g$.

* While even one old threshold is active, the newest observation must be recoverable from its exact code. Strip that observation and decrease the cutoffs by its value. Continue until no old cutoff is active.
* At this point the remaining $g$ observations can be completely arbitrary, with the *same* old code. Conversely every missing run of length $g$ can realize such a family by choosing an appropriate newer prefix. [Gap](../Delegation/Gap.lean) proves both directions for the longest run.
* If the destination is arbitrary future use of the full window, the longest gap $G$ gives the exact criterion $b+t\ge G$. Send the first still-needed old bits that the recipient cannot reconstruct. For necessity, let the hidden bits vary independently and give everybody identical new events. [Migration](../Delegation/Migration.lean) proves this against all senders and receivers in the model.
* With at most $m$ old thresholds, the smallest possible worst gap is $\lfloor n/(m+1)\rfloor$. [Spacing](../Delegation/Spacing.lean) constructs an optimal placement. Eleven well-spaced cutoffs on 10,000 observations give 833. Eleven cutoffs clustered at 1 through 11 give 9,989. This optimizes flexibility **per cutoff**. The spaced version can require many more bits in steady state, and the product may actually need the clustered cutoffs.

For a particular destination set $L$ the exact immediate number of possible messages is the largest number of distinct target states within any one old state. The sender may reuse labels across old states because the receiver knows which state it has. [Retool](../Delegation/Retool.lean) constructs both the encoder and an ambiguous family attaining the lower bound. [Intervals](../Delegation/Intervals.lean) reduces this maximum to one subproblem per old gap. Restrict $L$ to the gap, subtract $p$, and compute its ordinary [state capacity](Memory.md) on $g$ observations. Take the maximum including one, then round its logarithm up for bits. [Bridge](../Delegation/Bridge.lean) proves a binomial algorithm for this.

For example, an 11-observation monitor of threshold 6 can switch to threshold 3, threshold 9 or **both** for 20 labels in each case. Both destinations together still cost five bits. The two difficult gaps cannot be active in the same old state. This reuse is a reason to design the interface for several consumers jointly. [Upgrade](../Delegation/Upgrade.lean) checks the numbers and shows that supporting every threshold preserves the entire raw window.

## Time changes the question

The sender chooses the message **before** seeing the next $t$ events. Waiting removes the oldest $t$ observations but leaves the number of incoming misses anywhere between zero and $t$. Thus on the surviving part, each destination threshold $j$ asks for *every* cutoff in $[j-t,j]$. Apply the same transformation to the old cutoffs. [Grace](../Delegation/Grace.lean) proves this rule by stripping the last arrival and considering both possible bits. [Staged](../Delegation/Staged.lean) proves the two-way reduction and the one-bit bound. The reverse implication pads shorter windows with a common old bit, so the lower bound still applies when the original sender knows the longer window.

Equivalently, keep each original gap, replace its size by $\max(0,g-t)$, expand the new cutoffs as above, shift by $p$, and charge their joint capacity on this shorter window. The maximum still suffices. [Slack](../Delegation/Slack.lean) proves the formula and the closed form for any new threshold at either edge of a gap. [Recode](../Delegation/Recode.lean) gives the executable calculation. [Arrival](../Delegation/Arrival.lean) proves the earliest date by monotone search.

[Retirement](../Delegation/Retirement.lean) gives a simple answer when there is no supplemental channel. Wait out the longest old gap **containing any newly needed cutoff**. Moving a single step can therefore mean nearly a whole window on one side of the existing policy and very little on the other.

## What to do with this

Ask whoever proposes a replacement artifact to specify three independent quantities. How much state would it need from a clean start? What evidence is missing for an immediate conversion? When could it operate without that evidence? Pin a release to the appropriate condition. In a UI, try a policy for repeated failures among the last $n$ attempts. In infrastructure, try a rolling alert. Elsewhere use the more general [handoff model](Handoff.md) with realistic events, observables and transition semantics.

The exact numbers assume a canonical old code, an unrestricted source of the initial history when a message is available, free computation, no bound on transient receiver memory and a worst-case requirement. A nonminimal implementation might retain extra detail. A real log may already allow replay. A sender with a different, incomplete view may need more communication or fail altogether. No result licenses collecting history that should be erased. A different retention rule, reset, grace period or less exact decision can be the right product choice.
