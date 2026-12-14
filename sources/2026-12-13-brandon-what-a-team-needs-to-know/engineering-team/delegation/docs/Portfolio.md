# What can be synthesized from a work description?

Start with a release gate. The editor sees readiness, the owner sees consent, and both must show the same decision. Release requires both bits. Readiness costs one time unit to publish and consent costs three. Suppose two out of twenty cases are ready. Charge one unit of human effort for each public consent bit.

The [private-role study](../examples/private-4.json) returns the following runbook. The editor announces readiness. If unready, both hold. Otherwise the owner publishes consent. Both use the resulting decision. At a deadline of four, the weighted human cost of two is optimal. At three no protocol can comply. Allowing only the owner to release, while the editor's action stays fixed, admits a one-unit procedure with zero human **communication** charge. The owner still thinks and acts. Changing authority is a product or governance decision.

[Studies](../Delegation/Studies.lean) checks these outcomes by reduction and proves the impossibility and optimality statements using [Crew](../Delegation/Crew.lean). The proof quantifies over finite deterministic public-bit protocols for the stated views and permissions. Private side channels and simultaneous exchanges with a different timing model would change the question.

## Choosing long-lived artifacts together

For each candidate installed design $D$, let $K(D)$ be its setup charge. For job $j$, let $P_j(D)$ be all adaptive plans that act acceptably on every listed case, use only installed readings and stay within the deadline. The cost of one such plan on case $x$ is $C_j(p,x)$. The synthesis problem is

$$
\min_D \left[ K(D) + \sum_j \min_{p\in P_j(D)}
\sum_x w_{jx} C_j(p,x) \right].
$$

An empty feasible set makes the design infeasible. [Optimization](../Delegation/Optimization.lean) proves the composition rule for minimizers. [Portfolio](../Delegation/Portfolio.lean) applies it to adaptive plans. [Brief](../Delegation/Brief.lean) enumerates every subset of named artifacts and proves that every actually executed probe has all its prerequisites. No blanket requirement forces a reader to open every file. A shared prerequisite creates coupling even if the runbooks never communicate.

This separation holds because jobs are independent once the design is fixed. It can fail if the first job changes the answer to the second, the jobs compete for reviewers, or a single read serves both. In such cases the coupling belongs in a joint task.

### An example of complementarity

Buying stable scenario keys costs five units and buying a replay adapter costs six. Both are required to replay. Inspection costs four per case, with two cases per job. One job costs eight by hand and eleven with the pair. For two jobs, sixteen by hand loses to eleven with both. Buying either component by itself never improves a decision in this example. A policy that accepts only immediately profitable single changes would leave the pair unbuilt. Run [one job](../examples/shared-1.json) and [two jobs](../examples/shared-2.json).

When reviewing a proposed artifact, include the smallest set of prerequisites that would make it useful. When deleting one, ask which still-used checks silently rely on it. Repeated jobs can justify an investment even if no single job can.

## When the compiler says no

The failure procedure deletes cases that can be removed while preserving infeasibility. [Conflict.task_core](../Delegation/Conflict.lean) guarantees an unsolvable remainder every proper subset of which is solvable. It makes no promise of minimum cardinality. The allowed actions may be sets, so two-by-two overlap can miss a real conflict. Three cases allowing exactly two of three actions, each excluding a different one, illustrate why.

**With time to read everything.** Two cases are indistinguishable if every available probe gives the same answer. A finite static task with a nonempty action type and complete catalogs has a solution with some deadline exactly when every observational class admits a common action. One survey of every probe suffices. The diagnostic reruns at the sum of probe times. In a minimal conflict at that deadline, every case looks identical and the number of distinct cases is at most the action count. Removing each case permits an action that this case alone excludes. Those witnesses must be different. See [Diagnosis](../Delegation/Diagnosis.lean). In the private protocol reduction the actions are entire local prescription tables, potentially a much larger alphabet.

**With a tight deadline.** Consider a healthy system and $n$ single-site faults. Each unit test covers just one site. Report healthy or unhealthy. On a healthy run every test is necessary, because skipping one preserves its single-fault alternative. At $n-1$ time units every proper subset of these $n+1$ cases is soluble. If healthy is missing, always report unhealthy. If one fault is missing, scan the remaining sites. [Deadline.all_needed](../Delegation/Deadline.lean) proves the statement for every positive $n$. One more unit suffices.

An observation failure calls for a new distinction or permission. A time failure can call for a faster route, a changed deadline, a batched test or a different division of work. Looking only for one visually compelling pair of incidents can miss a team-wide capacity failure.
