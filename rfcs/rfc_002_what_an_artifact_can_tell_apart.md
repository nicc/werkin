# RFC 002: What an artifact can tell apart

Status: Discussion
Date: 2026-12-12

### Related

- [model.md](../notes/model.md): an-artifact-makes-some-computations-cheap, meaning-and-readings, few-meanings-or-many, drift-is-the-game
- bd: werkin-a1n (equality across readings)

## Summary

The model says three questions can be asked of an artifact: what it can tell apart, what it costs to use, and whether it says what matters. It says a reading has drifted when it shows a difference the meaning does not contain, and that this test is not enough.

This RFC is the exact version of those statements. It exists so that the model can stay in plain language and point here. Nothing in the model depends on the notation. If a statement here and a sentence in the model disagree, one of them is wrong and it is worth finding out which.

Only part of the subject has a formal account. What an artifact can tell apart does. What it costs does not, and what matters is a different kind of object. Sections 2 and 3 say why.

## 1. Observations

Let $X$ be the set of ways the thing could be. For software, take its possible executions.

An **observation** is a function $r : X \to R$. A trace, a screen recording, a database snapshot and a chart drawn from the code are observations.

**What it can tell apart.** An observation cannot distinguish $x$ from $y$ when $r(x) = r(y)$. Write $x \sim_r y$. This is an equivalence relation, and it cuts $X$ into classes. Everything computed from $r$ alone is constant on each class.

**More and less informative.** $B$ is at least as informative as $A$, written $A \preceq B$, when $A = f \circ B$ for some function $f$. Equivalently, whenever $B$ cannot tell two things apart, neither can $A$.

This orders observations up to equivalence, and the result is a lattice: Shannon's lattice of information.

- **Join.** The pair $x \mapsto (A(x), B(x))$. It tells apart whatever either one tells apart.
- **Meet.** The most informative observation that can be computed from $A$ alone and also from $B$ alone. It is weaker than "what both can tell apart". Two things that $A$ and $B$ each distinguish are still merged in the meet if some third thing looks like the first to $A$ and like the second to $B$.
- **Incomparable.** Most pairs. A screen recording and a database snapshot each see what the other cannot.

## 2. What the lattice does not say: cost

Two observations with the same classes are informationally equivalent. They can still differ without limit in what an inference costs. 2,310 and 2 × 3 × 5 × 7 × 11 are the standard small case. Larkin and Simon call the second property computational equivalence.

Cost is not a property of the artifact alone. It is a property of the artifact, the question and whoever is computing. A drawn statechart is cheap for a person looking for a dead end. A model checker gets nothing from the drawing and wants the transition relation.

This RFC offers no formal account of cost. It records that the lattice is silent on it, so "more informative" never implies "more useful".

## 3. What the lattice does not say: what matters

An observation shows. It does not say which differences matter or which behaviour is wanted. Those are stated by a **specification**, which is a different kind of object: a set $S \subseteq X$ of acceptable ways for the thing to be. Specifications are ordered by refinement, $S' \subseteq S$, which is a second lattice and not the one above.

Code is a third kind. It does not observe executions. It produces them: an implementation determines a set $I \subseteq X$. The implementation satisfies the specification when $I \subseteq S$.

So the artifacts in a project are not all observations, and an earlier draft of the model was wrong to treat them so. There are at least three kinds, and many artifacts are more than one:

| Kind | In these terms | Examples |
|---|---|---|
| Observes | a function on $X$ | trace, recording, generated chart, inspector |
| Constrains | a subset of $X$ | invariant, law, promise, type |
| Produces | a subset of $X$, as what actually happens | the code |

A test both observes and constrains. A hand-drawn statechart constrains. The same chart generated from the code observes.

## 4. A meaning in these terms

A meaning has two parts.

- **An abstraction** $m : X \to M$, onto a set $M$ simpler than the thing. It says when two things are the same: $x$ and $y$ are the same when $m(x) = m(y)$.
- **A constraint** stated in $M$: which values are allowed and which laws hold. In Elliott's form the laws include how each operation on the thing must act on its meaning, $m(\mathrm{op}(x)) = \mathrm{op}_M(m(x))$.

The first part is an observation, so it sits in the lattice of section 1. The second is a specification. A meaning written as prose invariants has the second part and leaves the first implicit.

That an implementation satisfies a meaning stated at a different level of detail has to be established. The standard device is a refinement mapping (Abadi and Lamport): show that $m$ carries every execution the code produces to something the constraint allows. It does not follow from the code being more detailed.

## 5. When a reading is faithful

Let $r : X \to R$ be a reading that observes. Two conditions, and the model's drift test is only the first.

1. **It shows nothing the meaning does not contain.** There is some $f$ with $r = f \circ m$. Equivalently, things with the same meaning look the same in the reading. This is generative-morphology's rule: "an observation that can tell apart two values with the same meaning is a bug in the abstraction".
2. **What it shows is right.** A reading has its own statement of what it should show for each meaning, a function $f_0 : M \to R$. The reading is right when $r = f_0 \circ m$: not some $f$, but that one.

Condition 1 alone is weak. A reading that draws every value as a blank page satisfies it, with $f$ constant. An earlier draft of the model called condition 1 "faithful", which overclaimed.

There is also a third question, which is not a condition of faithfulness: **does it show enough?** A reading may merge things with different meanings. That is forgetting on purpose, and it is fine when the merged differences do not matter to the computation the reading is for. Whether they matter is a question about the use, not about the reading.

## 6. Comparing two readings

*A proposal for werkin-a1n, not settled.*

Two readings $r_1 = f_1 \circ m$ and $r_2 = f_2 \circ m$ usually land in different sets, so their outputs cannot be compared directly. They are compared through $M$. An output $a$ of the first and an output $b$ of the second **agree** when some single meaning value could have produced both: there is a $v \in M$ with $f_1(v) = a$ and $f_2(v) = b$. They **disagree** when there is none.

This matches the model's sentence that the meaning settles which of two disagreeing readings is wrong: compute $m(x)$, and see which of $f_1(m(x)) = a$ and $f_2(m(x)) = b$ fails.

It also shows what cannot be detected. Two readings that both forget the same difference will agree with each other while both being wrong about it. Agreement between independent readings is evidence only about what at least one of them keeps.

## 7. Several meanings

*A sketch.*

With several meanings there are several abstractions $m_i : X \to M_i$, each with its own constraint. Together they tell apart what their join does.

Two meanings contradict when no way for the thing to be satisfies both constraints. That cannot happen when the two are independent: every value of one is compatible with every value of the other. Any dependence between them is an overlap, and an overlap is where the two constraints can be inconsistent. So "overlaps are stated" in the model means: wherever a value of one meaning restricts the values of another, say so and say which wins.

A shared meet is not the right test for overlap. Two meanings can determine nothing in common and still be dependent.

## 8. What is not being claimed

- A collection of files in a repository does not form a lattice by being a collection.
- An abstraction function is not automatically one half of a Galois connection.
- A detailed artifact does not automatically refine a less detailed one.
- $X$ is treated as fixed. In a project whose product is still being invented it is not: the thing is partly made through its readings, and a reading can change what is wanted. The account holds at one moment and says nothing about how $X$ moves.

## What acceptance would change

Nothing new in the notes. The plain-language statements are already in [model.md](../notes/model.md). On acceptance this RFC is marked Accepted and stays as the place they point to. If section 6 is accepted, the sentence in drift-is-the-game about comparing readings is rewritten from it and werkin-a1n is closed.

## Open questions

1. Is the three-kinds table (observes, constrains, produces) worth a sentence in the model, or is it detail that belongs only here?
2. Is section 6 the right shape for equality across readings?
3. Is there a usable account of cost, even an informal one, or is "it depends on who computes" as far as it goes?

## References

- Shannon, "The lattice theory of information" (1953).
- Hunt, Sands and Stucki, "Reconciling Shannon and Scott with a Lattice of Computable Information", POPL 2023, arXiv 2211.10099.
- Larkin and Simon, "Why a Diagram is (Sometimes) Worth Ten Thousand Words" (1987).
- Abadi and Lamport, "The Existence of Refinement Mappings" (1991).
- Elliott, "Denotational design with type class morphisms" (2009).
