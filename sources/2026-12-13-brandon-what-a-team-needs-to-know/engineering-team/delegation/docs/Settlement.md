# How much capacity is a report worth?

A report can change how much work a team can safely accept even if it never changes the verdict on the current job. This chapter prices that effect in units of follow-up capacity. [Relay](Relay.md) gives a private-team example with indivisible reviews. Here the follow-up tasks can each go to any account and all balances are credited at the beginning of a cycle. The formula below relies on that flexibility.

## One cycle and an exact price

There are $k$ accounts. In each cycle they receive a fixed nonnegative integer credit vector $a$. The controller chooses a reporting scheme $s$ from a nonempty menu. A fresh hidden event $w$ incurs a bill $p_s(w)$, which can include the reporting expense. The only public result is $z_s(w)$. The team must now assign exactly $F$ additional units of work. It may use any nonnegative integer allocation of total $F$. Unspent credit carries forward, separately by account. The team cannot see the actual balances. It remembers its own past choices and the public reports.

Assume every hidden bill fits in the new credit **coordinate by coordinate**. For a possible report $z$, reserve

$$
u_s(z)_i=\max_{w\,\colon\,z_s(w)=z}p_s(w)_i.
$$

Write $|v|=\sum_i v_i$. The key number is

$$
R=\min_s\max_z |u_s(z)|.
$$

The maxima inside a sum can come from different events. If the only two bills are $(1,0)$ and $(0,1)$, each costs one. An ambiguous report forces a reservation of two. A report separating the bills needs only one. This is a cost of uncertainty about *where* capacity remains. Resources are never transferred between accounts.

**For any distribution of starting balances $x$, exactly $H$ cycles can be guaranteed if and only if**

$$
|x| \ge H\max(0,F+R-|a|).
$$

Here “exactly $H$” asks if a schedule can finish the requested horizon. It might also work longer. Equivalently, indefinite operation is possible exactly when $F+R\le |a|$. If it is possible with any finite stock and arbitrary public memory, then it is possible from zero with a fixed report scheme and a fixed allocation per report. A single cycle from zero is a complete test for this class. This last equivalence is much stronger than a generic finite-memory result.

### Proof idea and limitations

1. [Settlement.charge_step](../Delegation/Settlement.lean) proves a lower bound against an adaptive team. Follow a report value with a large reservation. For each account, keep a potentially different execution attaining its conservative balance. They have the same public state. Each can be extended with a fresh event that maximizes that particular account's bill while producing the chosen report. Total guaranteed balance falls by at least the positive deficit. Iterate.
2. [Balances.fill](../Delegation/Balances.lean) and [Settlement.allocated](../Delegation/Allocation.lean) give the matching construction. Maintain conservative balances. Reserve the coordinate maxima, allocate the flexible units greedily, carry forward what remains. At a sustainable rate [Settlement.forever](../Delegation/Allocation.lean) can ignore past surplus entirely.
3. [Settlement.exists_sharp](../Delegation/Corners.lean) proves existence and uniqueness of the value even for infinite sets of reporters and events, provided there is at least one of each. Bounded integer maxima are attained. That existential proof uses classical selection. The finite constructions below compute their encoders explicitly.
4. [Settlement.at_capacity](../Delegation/Recovery.lean) gives the extreme case. Suppose every bill plus the mandatory follow-ups consumes the entire credit in total. A sustainable scheme exists **iff some scheme lets the recipient reconstruct the precise bill from the report**. At zero opening stock, the bill is the credit minus the allocation the recipient chose. This is a decoder. Conversely a decoder allocates the complement. Any unavoidable collision between different bills loses at least one unit on some public path per cycle, so stock $B$ fails within $B+1$ cycles.

The condition on individual bills is essential for the positive construction. Indivisible tasks with specialist restrictions, bills larger than a single cycle's credit, persisting latent state, partial refunds, delayed funds and hard caps on stored credit all need more modeling. The [recurring planner](Capacity.md) and [release example](Relay.md) cover some of those cases. The same short formula cannot be transferred to all of them.

## Three mechanisms, three prices

### One compulsory payer

Each account receives $r$ units and one of $k>0$ accounts pays the entire compulsory charge $r$. Any payer and verdict may co-occur. A sender can use $c>0$ public messages. The optimal maximum group size is $\lceil k/c\rceil$. Number workers from zero and report the worker number modulo $c$. The largest group gives a lower bound for any encoding, even one that can inspect the verdict too.

$$
R=r\lceil k/c\rceil,\qquad F_{\max}=r(k-\lceil k/c\rceil).
$$

If the sender sees only the verdict, $R=kr$, however large the message. See [Buckets](../Delegation/Buckets.lean), [Routing.stock, capacity, verdict and no_verdict](../Delegation/Routing.lean). In [the eight-worker case](../examples/router.json), two bits support six flexible assignments per cycle indefinitely. A verdict-only source needs 600 opening units to sustain the same rate for 100 cycles.

### Two workers and a split bill

Both workers get $n$ units. Each of $n$ compulsory tasks independently can charge either worker one unit in the sense that every sequence is permitted. For $c$ report values the exact answer is

$$
R=n+\lfloor n/c\rfloor,\qquad F_{\max}=n-\lfloor n/c\rfloor.
$$

The first worker's cost is some integer $i$ in $[0,n]$. A cell containing $i$ and $j\ge i$ reserves at least $j+(n-i)$. Among $c+1$ equally spaced examples some two messages coincide. Consecutive blocks of $\lfloor n/c\rfloor+1$ possible counts meet the bound. [Span](../Delegation/Span.lean) allows the sender to inspect the complete ordered log. In [the 64-task case](../examples/handoff-slack.json), four bits permit 60 follow-ups per cycle. Asking for 61 requires one extra unit of stock per cycle. Full utilization requires 65 distinct messages, hence seven bits.

### Many workers and deferred settlement

With $d\ge1$ workers, each receives $n$ credits. There are $n$ compulsory assignments and $(d-1)n$ flexible ones, all scheduled after a single report. Every histogram of the compulsory assignments occurs. At full utilization the charge-recovery theorem requires all histograms to have different codes. The number of messages is exactly

$$
C_d(n)={n+d-1\choose d-1}.
$$

[Stars](../Delegation/Stars.lean) converts a histogram into zeros for work and ones separating accounts. [Combinations](../Delegation/Combinations.lean) ranks the resulting fixed-weight word. [Batch.exact](../Delegation/Batch.lean) proves that $b$ bits suffice precisely when $C_d(n)\le 2^b$. The construction decodes the bill and each worker receives their remaining capacity in follow-ups. For [four workers and 64 tasks](../examples/batch-four.json) the alphabet has 47,905 elements. Sixteen bits suffice where 64 individual two-bit reports would take 128. The batch sender still needs access to counts, and any action due earlier than settlement changes the problem.

## Why waiting the full time can cost more

Suppose settlement must happen at least once every $L$ assignments. The controller chooses each next frame length and its fixed-width encoding **before** seeing that frame. The next frame may depend on the entire public history. A frame has to allocate all of its follow-ups before starting the next. Frame length and message timing cannot be used as extra private channels. Let $D_d(n)=\lceil\log_2 C_d(n)\rceil$. With empty accounts the exact minimum worst-case number of bits for $N$ assignments obeys

$$
B(0)=0,\qquad B(N)=\min_{1\le n\le\min(L,N)} D_d(n)+B(N-n).
$$

This is true even against adaptive programs with arbitrary report functions on the full private log. [Frames.extract](../Delegation/Frames.lean) finds a single path through any such program. Whenever the encoder spends too few bits, there is a report that consumes at least one unit of guaranteed balance. Thus even with initial stock $x$ an adaptive program using $b$ bits satisfies $B(N)\le b+|x|(L+d-1)$. A fixed stock can yield a finite advantage. It does not change the asymptotic rate for fixed $L,d$. [Framing](../Delegation/Framing.lean) constructs the matching program at zero stock. [Schedule](../Delegation/Schedule.lean) computes the optimum by dynamic programming and proves the returned schedule realizes it.

For two workers and $L=2^r$ with $r\ge1$, a frame of $L-1$ assignments requires $r$ bits. A full frame requires $r+1$. [Frames.efficient](../Delegation/Staircase.lean) proves any multiple of $L-1$ assignments is optimally handled by that many equal frames of length $L-1$. For $r\ge2$ the savings over consistently full frames grow without bound on common multiples. In [the example](../examples/batch-early.json), twelve jobs with limit four require eight bits in four frames of three. Three frames of four cost nine. This is a consequence of **separate whole-bit reports**. It assumes no fixed header fee per message. A different wire format or a fixed human cost per interruption changes the objective.

## Using the results

Start from a handoff where someone is forced to reserve resources “just in case.” List mutually possible charges for each report. Sum their per-account maxima and compare with the total of the actual largest bill. That gap tells you what uncertainty is costing under the stated policy. Test a new discriminator, a delay that lets counts replace order, and some extra capacity. Check who sees the bill, whether delayed assignments really are interchangeable and whether the data source is allowed to reveal the cost. A routing bit can encode something sensitive even if it omits the verdict.
