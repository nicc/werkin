# Who has to read the artifact?

Imagine an agent owns a large trace. A person knows which question matters to a decision. The agent can answer a named question, but it has no prior access to the person's selection. Must the person read the trace?

Here is a precise version. There are $n$ binary answers $x_0,\ldots,x_{n-1}$. The agent knows $x$. The person privately knows an index $i$, and must ultimately return $x_i$. All input combinations are possible. No one has to reconstruct the whole trace. A deterministic protocol can let either participant send a bit in each step. The transcript determines who speaks next. Local computation and the initial codebook are free. There is no communication by timing or by secretly choosing the next speaker.

This is the **index problem**. Real questions can be correlated, restricted by permissions, noisy or unanswerable from the trace. The independence needed here is combinatorial. Every bit pattern must be possible. No probability distribution is assumed.

## The exact two-way frontier

If the person can transmit at most $b$ bits and the agent at most $c$ on any actual run, a correct protocol exists exactly when

$$
n ≤ 2^b c.
$$

Split the answers into blocks of $c$. Send the block number using $b$ bits. The agent returns the whole selected block. The person extracts one bit privately. Each additional bit of direction approximately halves the required response until it reaches one. The minimum response is rounded **up**.

For a 4,096-fact trace, the proved best response sizes are 4,096, 256, 16 and 1 when the person's respective limits are 0, 4, 8 and 12 bits. See [Index](../Delegation/Index.lean) for the executable protocol and proof.

Why can no more interactive dialogue do better? For each possible trace, simulate every hypothetical stream of the person's $b$ bits. Store the agent's responses in a table of at most $2^b c$ bits, padding as needed. If two traces give the same table, a person with any fixed question gets the same answer on both. Different traces have some coordinate that disagrees. All $2^n$ traces therefore need different tables. [Direction](../Delegation/Direction.lean) and [Codebook](../Delegation/Codebook.lean) establish the reduction and encoding details.

This is a statement about the information the person needs to receive. It makes no assumption that the person can read the agent's implementation, detailed spec, trace schema or proof. Establishing that the reported answer is reliable is a separate obligation. Free local computation is a strong idealization.

## A stronger claim about a single hard run

Separate directional maxima can overstate the load. Perhaps the runs requiring long questions are exactly those with short answers. Let $b(x,i)$ and $c(x,i)$ be the two actual lengths on one run. For every correct protocol with at least one fact, **some run** satisfies

$$
n ≤ 2^{b(x,i)}c(x,i).
$$

For the proof, imagine every run satisfies $2^b c≤m$. Allocate $m$ storage bits to the agent's strategy. When the person speaks, reserve half the available space for each possible continuation. When the agent speaks, store its one bit and keep only the chosen continuation with the remaining space. The $2^b c$ bound decreases sufficiently in either branch. A working strategy of this size would again distinguish all traces. Thus $m<n$ is impossible.

[The single-run result](../Delegation/Bottleneck.lean) has an unusual consequence. The two-block construction can copy **both** message lengths from one actual run of any successful protocol. It therefore preserves any uniform yes/no constraint on those two counts. The constraint can be nonlinear or discontinuous. It may even forbid some *shorter* messages. This replacement need not preserve average cost, trace-dependent restrictions, secrecy, the content of the original disclosure or the number of turns.

## A constant answer width for a growing project

Charge $h$ for each bit of direction and $a$ for each bit of response. For $n=2^{b+k}$ consider $b$ bits of direction and a $2^k$-bit answer. This is globally optimal for worst-case total cost exactly when

$$
(k=0\ \text{or}\ a2^k ≤ 2h)
\quad\text{and}\quad
(b=0\ \text{or}\ h ≤ a2^k).
$$

Compare the price of the next direction bit with the saving from halving the response. The reverse comparison asks if doubling the response would save enough on direction. Those two local checks suffice against arbitrary interactive protocols by the hard-run bound. For $h=12$, $a=1$, the optimal answer can stay at 16 bits for **every** database of size $16·2^b$. Doubling the database adds one bit to the question. See [Block](../Delegation/Block.lean), which also implements an optimizer for a supplied maximum reply length at each permitted question length.

The engineering hypothesis is that a stable inspection interface and a better way to name the question may scale more gracefully than a growing fixed handoff. Measure how hard naming the question actually is. Bits are model units and cannot be exchanged directly for minutes, tokens or paragraphs.

## Can work alone determine the architecture?

[Underdetermined](../Delegation/Underdetermined.lean) fixes the data, access, set of people, answer function and correctness standard. Only the relative cost of direction changes. For every positive integer $K$ there is a single lookup task and two possible prices such that **every** accurate fixed protocol costs more than $K$ times an attainable alternative in one of the two environments.

* If a protocol ever needs a bit from the person, set the direction price to $Kn+1$. Sending all $n$ answers costs only $n$.
* If it never needs such a bit, some run requires $n$ bits in response. With unit prices a direct index and one answer cost just $\log_2 n+1$ for a power of two. Choose $n$ sufficiently large.

One externally supplied bit identifying which price applies selects an exact optimum for both. This bit is knowledge *about the operating environment*. The substantive work can be identical and the best direction of communication can reverse.

There is also continuity. If the planning price is a lower bound on the actual price and the latter is at most $r$ times the former, an optimum for the planning price is within factor $r$ of optimal for the actual price. The theorem assumes that all other prices and all feasible protocols stay fixed.

In practice, decide which owner can act, who knows what they care about, how often a policy can be reused and how much attention it consumes to express it. If these quantities vary, include a way to learn them or select the protocol conditionally. A static reporting template is one choice among many.
