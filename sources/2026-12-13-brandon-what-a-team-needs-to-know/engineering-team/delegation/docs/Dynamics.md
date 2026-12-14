# An experiment can change what will be knowable

A mobile recording failed. Restarting the app immediately distinguishes a failed boot from a successful one. A failed boot establishes loss in this example. A successful boot is compatible with loss and with intact audio. Restart also erases the fast diagnostic evidence. Taking a snapshot has a completely predictable acknowledgment. A replay on that snapshot reveals whether the audio survived.

[Capture](../Delegation/Capture.lean) proves the minimum worst-case time is two. Every legal first command with two reachable replies requires at least $k+2$ units in the worst case if archive retrieval costs $k+1$. That lower bound is attained. Without an archive no such first command can ever guarantee the answer. Compare the [two-unit](../examples/snapshot.json) and [hundred-unit](../examples/restart.json) graph briefs.

The static solver removes questions that cannot separate any of the currently possible scenarios. There it is a proved optimization. Here it would remove the only fast solution. When reviewing an artifact, ask what evidence it preserves and which later experiments it enables. A debugger, a replay hook, a correlation key or a signed decision can matter before it conveys any new outcome.

## Hidden state, public history

A command $q$ in hidden world $w$ gives a public bit $b$ and leaves one of the worlds in $T(w,q,b)$. The set may be empty for one reply. Empty on both replies means the move is illegal. The decision procedure must account for every permitted successor. Let $B$ be the set of possible worlds. A public bit updates it by

$$
B' = \bigcup_{w\in B} T(w,q,b).
$$

The team chooses one move that is legal for every member of $B$. It can finish with a particular action when every member permits it. The choice of move may vary with the observed history. No one can observe which successor inside $B'$ actually occurred. Include private facts, evidence retention, time and past commitments in the state whenever they affect future outcomes. The state must capture all such dependencies for this reduction to preserve the problem.

[Experiment](../Delegation/Experiment.lean) first gives independent execution semantics for a run in one actual hidden state. It proves that searching the public sets is sound and complete for finite policies, even though a public tree contains syntactic branches for impossible replies. [Runbook](../Delegation/Runbook.lean) optimizes the worst elapsed time. All durations are positive, known for each move and independent of which reply occurs. If times themselves reveal information or affect hidden transitions, encode that explicitly.

## Delivery and survival

One operation on families of beliefs asks whether there is a permitted final action or a legal command with both successor beliefs in the family. Impossible observations are harmless. Start from the empty family and repeat. The procedure adds all sets from which the team can force a finite finish. Start instead from all sets and repeat. The procedure removes sets where the team cannot maintain legality. In the second calculation one may continue indefinitely, or legally finish.

For $N$ enumerated hidden states, at most $2^N$ distinct beliefs exist. [Iteration](../Delegation/Iteration.lean), [Attractor](../Delegation/Attractor.lean) and [Belief](../Delegation/Belief.lean) prove stabilization from both directions. The results apply to a list representation with duplicates. [Perpetual](../Delegation/Perpetual.lean) and [Safeguard](../Delegation/Safeguard.lean) prove a stronger operational conclusion. If any controller using arbitrary public history can keep the work safe for $2^N$ steps, the computed controller using just the current belief can do so forever. It may stop legally. This is a theorem about every allowed history, far stronger than observing one successful long test run.

For delivery, an optimal tree exists with height strictly less than $2^N$ whenever a finite solution exists. That bound counts commands even if their durations are very different. [Horizon](../Delegation/Horizon.lean) proves it by considering the cheapest possible remaining time. After an optimal first move, both remaining problems have strictly smaller optimal times. The current belief can therefore be removed from the set of problems still needing representation on that path. A closed losing family gives an alternative impossibility certificate. Every move has a reply that keeps the work inside the losing family.

[Memo](../Delegation/Memo.lean) and [Strategy](../Delegation/Strategy.lean) prove that reusing computed rows and stopping on an unchanged table preserves the answers. [Stateful](../Delegation/Stateful.lean) connects those results to the typed graph input. The implementation enumerates subsets and uses simple linear lookups. It is intended for small, disputed decisions.

## A concrete service decision

In [waiting](../examples/wait.json) a status request may report success or pending. It can legally remain pending forever. The service can keep polling without breaking its local rule and cannot force a bounded answer. Allowing [failover](../examples/failover.json) to force either commit or rollback gives a minimum of seven units against a six-unit deadline. The perpetual controller can still prefer polling. Allow [silent loss](../examples/dead-end.json) under the pending reply and even the perpetual guarantee fails.

A release team should decide whether it is buying safety, a guaranteed resolution time or high-probability progress under a justified stochastic model. These theorems cover the first two under adversarial outcomes. Fairness, eventual message delivery, discounted outcomes and probabilistic success require their own assumptions. These examples use a shared observation stream. [Private roles](Portfolio.md) analyze a separate messaging model.

The broader research context includes [common information and prescriptions in decentralized stochastic control](https://arxiv.org/abs/1209.1695) and [limits on belief strategies for other objectives in partial-observation games](https://arxiv.org/abs/1107.2141). The precise hypotheses in the Lean files govern the claims here.
