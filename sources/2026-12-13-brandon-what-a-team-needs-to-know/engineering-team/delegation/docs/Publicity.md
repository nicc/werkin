# Which details have to become public?

Suppose a mobile client agent and a service agent can each check one condition for undo. Both have to pass. The human wants a single green or red status. Can all public coordination consist of exactly that distinction?

With no other shared evidence, the answer in the following model is **no**. If the agents work sequentially, the best they can do is three records. The first agent can block, the second can block after the first clears, or both can clear. With one simultaneous round, all four combinations are distinguishable. Giving a trusted component access to both facts permits just two records. A human could see one red or green lamp in *all* these arrangements. The rest of the information has to go somewhere.

Run [the split brief](../examples/public-split.json) and compare the questions it answers.

## The model and what it measures

A run assigns each of $n$ checks a Boolean flag, true for failure. Every combination is possible. Each actor sees a fixed subset, freely remembers it and knows all earlier public messages. Within one round actors speak simultaneously. There is no bound on parallelism or message alphabet. No one learns another actor's message from the same round in time to act on it. Strategies are deterministic and the whole protocol, including who announces what and when, is public. Early termination can be padded with silence. No private exchange, shared secret, correlated external observation or central reader is assumed. A new private computation spanning multiple views changes the given architecture.

A public record is one complete possible transcript. Two inputs with indistinguishable records must have the same required answer. In the strict version we require the converse too. Thus the public record and the answer induce the same partition of inputs. In the relaxed version we count how many distinct records a correct discussion needs. This is a count of distinctions, **not** a count of sentences, expected bits, probability of harm, or a workload measure. A record could be long or formatted poorly. With the same number of records, one strategy might disclose a far more sensitive detail.

This connects [Halpern and Moses on distributed versus common knowledge](https://arxiv.org/abs/cs/0006009) to the distinction between ideal and realized partitions in [Feigenbaum et al. on privacy approximation](https://www.cs.yale.edu/homes/schapira/ec142-feigenbaum.pdf#page=6). Their ratios compare cell sizes. The objective here counts cells and explicitly prices rounds. The results below refer to this model alone.

## 1. Strictly the first failure

We want the earliest blocked check, or a single all-clear indication. Everything afterward must be immaterial to the **whole** discussion. Number checks from 0. For a starting position $k$, let $R(k)$ be the largest endpoint $e$ such that a single actor can inspect every flag from $k$ through $e-1$. Set $R(k)=k$ if nobody can inspect flag $k$. Define $u_0=0$ and $u_{t+1}=R(u_t)$.

**The exact test** is $u_d=n$. Commit in advance to a speaker who reaches the chosen endpoint at each step. Report the first failure in that segment or its clearance. On failure all later messages are predetermined. Every report is computable by its sender. [Walk](../Delegation/Walk.lean) terminates with a shortest route or the first check no one sees, [Leads](../Delegation/Leads.lean) selects actual speakers, and [Publication](../Delegation/Publication.lean) proves the iff for arbitrary message types.

There is a stronger finding. After any $t$ rounds the greedy prefix report determines **everything any permissible policy could have told the room by then**. It is a greatest attainable public distinction under the first-failure rule, even among policies not required to finish by then. This is a literal order on observations, with one observation above another when the latter is a function of it.

**Why the lower bound survives parallelism.** Suppose all inputs passing the first $k$ checks have the same public history. Put $e=R(k)<n$. Take any two runs passing the first $e$ checks. For a particular speaker there is some flag $j$ from $k$ through $e$ they cannot see. Insert a failure there in both runs. This leaves that speaker's private input and the old public history unchanged. In the modified runs the first failure is exactly $j$. Strict disclosure forces the same message. Hence that speaker was already sending the same message in the original runs. Use a different missing flag for every speaker. The entire next round is still unable to distinguish the two runs. See [Discreet](../Delegation/Discreet.lean).

### A workload produces a staffing rule

With unlimited independent workers but at most $r$ private flags per worker, the deadline $d$ is attainable exactly when $n≤dr$. Give consecutive segments to the workers. Under this criterion the minimum maximum exposure at positive $d$ is the ceiling of $n/d$. [Segments](../Delegation/Segments.lean) allows arbitrarily many overlapping workers in the converse.

Overlap statistics alone can be remarkably misleading. Take $r+1$ workers and $(r+1)m$ flags. Omit exactly one worker per flag.

| Arrangement | Which worker misses flag j? | Minimum rounds, for positive r and m |
|---|---|---:|
| Grouped | integer quotient of j by m | 2 |
| Striped | remainder of j modulo r+1 | ceiling of (r+1)m/r |

Both have $r$ readers per flag, $rm$ flags per reader and a common reader for *every* set of at most $r$ flags. For $r=9$, $m=100$, that is 90% individual coverage, with **two versus 112 rounds**. Even a ten-way collaboration that covers every set of nine checks can have a long sequential dependency. [Redundancy](../Delegation/Redundancy.lean) proves the counts. [Striping](../Delegation/Striping.lean) proves the deadlines and the joint visibility claim.

The priority order is part of the work. This experiment holds the order fixed while changing access. Reordering which failure a customer sees can alter the product contract.

## 2. What if we remove detail from the answer?

Let each component consist of a disjoint nonempty set of checks. A component fails if any member fails. Suppose the permitted public distinction is **any given function of the component flags**. Drop every actor's partial views of a component, giving that actor its result only when they can see the entire component. The resulting smaller problem has exactly the same realizability at each deadline. Translation preserves the message alphabet and can recover the original messages.

Why? Any actor who sees part of a component can be shown all passing visible checks, with any necessary failure hidden on unseen checks. Do this separately for every partially visible component. This gives that actor a compatible concrete realization of each abstract input. All realizations of the same abstract input must have the same whole public record. **The realization can be different for each actor.** This is what makes the reduction work even when every flag is visible to someone. [Sections](../Delegation/Sections.lean) proves the general condition. [Bundles](../Delegation/Bundles.lean) constructs the realizations and applies them to stage reports.

Consequently, if there is one component, the red-or-green decision, precisely two public records are possible at any positive deadline **iff some one actor can see everything**. No amount of back-and-forth fixes this. The grouped team above can name the first failure privately in two rounds and can never make the public discussion strictly binary. See [Coarsening](../Delegation/Coarsening.lean). The apparent paradox disappears when one notices that the answer is also the disclosure allowance. Erasing the final report after the conversation does not erase what the room already saw.

This tells us which interface matters for agents. A private checker may inspect extensive code, traces or detailed specifications. If that checker can compute the required predicate alone, a human can receive only the predicate. If the inputs are fragmented and the wider room must witness the coordination, shrinking the last message may buy nothing. The model says nothing adverse about doing the exchange inside a smaller boundary and projecting a simpler display to the human.

## 3. How much extra disclosure is inevitable?

Keep the yes-or-no decision. Now allow any extra public information and minimize the number of complete records. Suppose all flags are covered. Let $k$ be the smallest number of actors whose union sees every flag. For $d>0$ write $k=qd+r$ with $0≤r<d$. The minimum is

$$
T(d,k)=1+d(2^q-1)+r2^q.
$$

This holds **for every pattern of overlap**. A minimum cover need not be easy to find. Once found, the *same* cover suffices for every positive deadline. Split it into $r$ groups of size $q+1$ and $d-r$ of size $q$, omitting empty groups. Each active worker reports a single bit indicating whether anything they see has failed. Stop after the first failing group. A group of size $b$ adds at most $2^b-1$ non-green patterns. There is one all-clear record.

For twelve separate owners the optimal record counts are as follows. [AlignedScopes](../Delegation/AlignedScopes.lean) checks all five numbers as exact minima.

| Rounds available | Group sizes | Minimum records |
|---:|---|---:|
| 1 | 12 | 4,096 |
| 2 | 6, 6 | 127 |
| 3 | 4, 4, 4 | 46 |
| 4 | 3, 3, 3, 3 | 29 |
| 12 | twelve singletons | 13 |

The **exact marginal cost** of increasing the smallest cover from $k$ to $k+1$ is $2^{⌊k/d⌋}$ records. Compare an extra reviewer who only duplicates a check with an extra responsibility that forces a new reviewer into every cover. Only the latter changes this optimum. [PublicMargin](../Delegation/PublicMargin.lean) also verifies that the two thousand-flag examples have identical binary frontiers. Either has $k=2$, so four records suffice in one round and three suffice with two or more rounds.

### How the proof developed

1. **Independent positions.** If no single actor sees two of a chosen collection, a single-flag failure that first changes a public message at round $t$ has a witness speaker. On inputs supported in the collection that speaker can be made to see either its all-pass view or the one-flag change. If $b$ such failures first change the record together, the $2^b$ joint combinations become distinguishable. Charge all nonempty changes where they first diverge from all-clear. [Scatter](../Delegation/Scatter.lean), [Burst](../Delegation/Burst.lean) and [BranchCount](../Delegation/BranchCount.lean) prove this without assuming a fixed schedule.
2. **Matching cover.** If the independent positions are as numerous as a smallest cover, the upper and lower bounds coincide. When each view is an interval, the left endpoints of the greedy first-failure segments form such a set. For arbitrary overlaps that argument really can fail. With three flags and views AB, BC and AC, no two flags are independent. Every cover needs two workers.
3. **Signed mass removes the gap.** Give a run with $j$ failures weight $(-1)^j$. On all-clear, the public record isolates the only all-pass assignment, so its total signed mass is one. A predicate ignoring one flag has zero signed mass by pairing assignments that differ only on that flag. The problem becomes extracting a predicate of few workers whose mass is nonzero. See [Cancellation](../Delegation/Cancellation.lean).
4. **One-round extraction.** In a finite collection of weighted worlds, suppose a full vector of messages identifies a cell of nonzero mass. If the total mass is already nonzero, select no coordinates. Otherwise two distinct message vectors have nonzero masses. Split by one coordinate on which they differ and recurse on both sides. Keep the side using fewer selected coordinates and add the splitting coordinate. Both sides supplied distinct vectors. Thus a predicate of $b$ chosen message coordinates with nonzero mass comes with at least $2^b$ realized joint messages. [CellMass](../Delegation/CellMass.lean) and [Extraction](../Delegation/Extraction.lean) prove this for arbitrary finite signed data and unrestricted message alphabets.
5. **Work backward.** On a fixed earlier public history, each chosen message depends only on its sender's view. Extend that function of the selected views to the other inputs, arbitrarily but consistently. Multiply the weights by its indicator. The earlier history now has nonzero mass. Continue backward to round zero. The resulting predicate of the selected actors' views must see every flag, by cancellation. Those actors therefore cover the work. Each round with $b$ selected coordinates supplied at least $2^b-1$ distinct departures from the continuing conversation. Departures at different rounds remain distinct. [Cells](../Delegation/Cells.lean) and [Conversation](../Delegation/Conversation.lean) keep the realized inputs as proof witnesses.
6. **Equalize.** For fixed total number of selected actors a supporting line to $2^b-1$ proves that equalizing the batches minimizes the sum. [Equalize](../Delegation/Equalize.lean) proves the integer inequality. [Poll](../Delegation/Poll.lean) and [Records](../Delegation/Records.lean) build the matching policy. The general result is [Publicity.cover_law in the First namespace](../Delegation/Publicity.lean). The solver in [PublicCover](../Delegation/PublicCover.lean) searches subsets and [PublicFast](../Delegation/PublicFast.lean) tries a matching certificate first.

The more general lower bound only needs **one** public record with nonzero alternating mass. That property is useful beyond the all-clear example. Matching constructions for other decisions need their own proofs.

## Try it on a real decision

Draw the actual observer boundary. Label checks with facts that could vary independently. Mark who can inspect each, including machine-only checkers. Identify whether the audience may know only the verdict, the first blocked component, the first check, or unrestricted supporting evidence. Those choices yield different optimization problems. Run the [public study](Lab.md) on the current layout and one proposed redistribution. Test actual messages on paired inputs that have the same permissible answer. Include side effects such as a skipped review or the identity of the escalated owner if those are observable. Correlated inputs, silent shared storage, nondeterminism, paid computation and probabilistic guarantees require a revised model.
