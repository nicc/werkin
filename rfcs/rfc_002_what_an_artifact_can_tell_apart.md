# RFC 002: What an artifact can tell apart

Status: Discussion
Date: 2026-12-12

### Related

- [model.md](../notes/model.md): an-artifact-makes-some-computations-cheap, meaning-and-readings, few-meanings-or-many, drift-is-the-game
- [prior-art.md](../notes/prior-art.md): what each source cited here says
- bd: werkin-lde (this RFC), werkin-a1n (equality across readings)

## Summary

The model says three questions can be asked of an artifact: what it can tell apart, what it costs to use, and whether it says what matters. It says a reading that is meant to show the meaning has drifted, or the meaning is missing something, when the reading shows a difference the meaning does not contain. It says that test is necessary and not sufficient.

This RFC is the exact version of those statements. It exists so that the model can stay in plain language and point here. Nothing in the model depends on the notation. If a statement here and a sentence in the model disagree, one of them is wrong and it is worth finding out which.

Only part of the subject has a formal account. What an artifact can tell apart does. What it costs does not, and what matters is a different kind of object. Sections 2 and 3 say why.

## 1. Observations

Let $X$ be the set of ways the thing could be. For software, take its possible executions.

An **observation** is a function $r : X \to R$. A trace, a screen recording, a database snapshot and a chart drawn from the code are observations.

**What it can tell apart.** An observation cannot distinguish $x$ from $y$ when $r(x) = r(y)$. Write $x \sim_r y$. This is an equivalence relation, and it cuts $X$ into classes. Everything computed from $r$ alone is constant on each class.

**More and less informative.** $B$ is at least as informative as $A$, written $A \preceq B$, when $A = f \circ B$ for some function $f$. Equivalently, whenever $B$ cannot tell two things apart, neither can $A$. Here $f$ is any function at all, whether or not anyone could compute it.

This orders observations up to equivalence, and the result is a lattice: the lattice of equivalence relations on $X$. Landauer and Redmond named it the lattice of information. It is the non-probabilistic form of Shannon's, and Hunt, Sands and Stucki set it out in their section 2.

- **Join.** The pair $x \mapsto (A(x), B(x))$. It tells apart whatever either one tells apart.
- **Meet.** The most informative observation that can be computed from $A$ alone and also from $B$ alone. It is weaker than "what both can tell apart". Two things that $A$ and $B$ each distinguish are still merged in the meet if some third thing looks like the first to $A$ and like the second to $B$. The merging can run through a chain of any length. An answer that two readers must each reach from their own observation, without exchanging anything, has to be a function of the meet ([RFC 003](rfc_003_who_needs_which_distinction.md) section 2).
- **Incomparable.** Most pairs. A screen recording and a database snapshot each see what the other cannot.

## 2. What the lattice does not say: cost

Two observations with the same classes are informationally equivalent. They can still differ without limit in what an inference costs. 2,310 and 2 × 3 × 5 × 7 × 11 are a small example. The distinction between informational and computational equivalence is Simon's, worked out in Larkin and Simon.

The lattice is silent on cost because of how its order is defined. $A \preceq B$ allows any $f$, so it describes what a reader with free and unlimited computation could tell apart. Both sources say this. Shannon notes that getting one encoding from another "may require an involved computation", and that a different set of allowed translations gives a different lattice. Hunt, Sands and Stucki wrote their paper because equal classes are not equal information for an observer who has to compute.

So the first question limits the second and does not settle it. What an artifact cannot tell apart, no computation on it will. What it can tell apart in principle, a given reader may still be unable to.

Cost is not a property of the artifact alone. It is a property of the artifact, the question and whoever is computing, including what they have learned. A drawn statechart is cheap for a person looking for a dead end. A model checker gets nothing from the drawing and wants the transition relation.

This RFC offers no formal account of cost.

## 3. What the lattice does not say: what matters

An observation shows. It does not say which differences matter or which behaviour is wanted. Those are stated by a **specification**, which is a different kind of object: a set $S \subseteq X$ of acceptable ways for the thing to be. Specifications are ordered by refinement, $S' \subseteq S$, which is a second lattice and not the one above.

Code is the same kind of object in a different role. It does not observe executions. It produces them: an implementation determines a set $I \subseteq X$. The implementation satisfies the specification when $I \subseteq S$. Lamport puts it that a specification and a system description are both just formulas, at different levels.

Containment alone is weak in the same way the blank page is in section 5. If the specification only forbids things, code that does nothing satisfies $I \subseteq S$. A specification also has to say that something happens.

| Role | In these terms | Examples |
|---|---|---|
| Observes | a function on $X$ | trace, recording, generated chart, inspector |
| Constrains | a subset of $X$, as what is allowed | invariant, law, promise, type |
| Produces | a subset of $X$, as what actually happens | the code |

A test both observes and constrains. A hand-drawn statechart constrains. The same chart generated from the code observes.

## 4. A meaning in these terms

A meaning has two parts.

- **An abstraction** $m : X \to M$, onto a set $M$ simpler than the thing. It says when two things are the same: $x$ and $y$ are the same when $m(x) = m(y)$.
- **A constraint** stated in $M$: which values are allowed.

The first part is an observation, so it sits in the lattice of section 1. The second is a specification. A meaning written as prose invariants has the second part and leaves the first implicit, so it does not define sameness in general.

Two accounts of a meaning lie behind this, and they differ on where $m$ lives.

- **Elliott.** $X$ is the values of one type. The meaning function $m$ is given with the type and is how sameness is defined. Each operation is specified by what it does to meanings, $m(\mathrm{op}(x)) = \mathrm{op}_M(m(x))$. Laws are not stated separately. They follow from that.
- **Lamport.** $X$ is behaviours of a system. The specification is the constraint. The mapping from an implementation's states to the specification's is not part of the specification. It is supplied for each implementation, as the witness that it conforms.

That an implementation satisfies a meaning stated at a different level has to be shown, and it does not follow from the code being more detailed. Two cautions from Abadi and Lamport. For a correct implementation the mapping may not exist until the code is made to record what the meaning refers to, such as its own history. And in practice the relation is rarely proved. It is checked on finite cases.

## 5. When a reading is faithful

This section is about a reading that is meant to show the meaning: one derived from it, such as a diagram, a table of cases or a panel driven by it. Let $r : X \to R$ be such a reading.

1. **It shows nothing the meaning does not contain.** There is some $f$ with $r = f \circ m$. In the order of section 1 this is $r \preceq m$. Things with the same meaning look the same in the reading. This is generative-morphology's rule: "an observation that can tell apart two values with the same meaning is a bug in the abstraction".
2. **What it shows is right.** A reading has its own statement of what it should show for each meaning, a function $f_0 : M \to R$. The reading is right when $r = f_0 \circ m$: not some $f$, but that one.

Condition 2 implies condition 1. Condition 1 is the half that can be tested without knowing $f_0$, which is why it is useful as a test. Alone it is weak: a reading that draws every value as a blank page satisfies it, with $f$ constant.

**When condition 1 fails**, there are two possibilities and the test does not choose between them. The reading has drifted, or the meaning is missing a difference that matters. In Elliott's examples the fix is as often to change the meaning.

**Where the test does not apply.** A reading the meaning is abstracted from sits above it, not below. The code, a trace and the running thing all tell apart more than the meaning does, and nothing is wrong. Take $X = \{a, b, c\}$ with $m$ merging $a$ and $b$: the trace that reports every element fails condition 1 by design.

There is a third question, which is not a condition of faithfulness: **does it show enough?** A reading may merge things with different meanings. That is forgetting on purpose, and it is fine when the merged differences do not matter to the computation the reading is for. The exact form, for a reading used to make a decision, is in [RFC 003](rfc_003_who_needs_which_distinction.md) section 1.

## 6. Comparing two readings

*A proposal for werkin-a1n, not settled.*

Two readings $r_1 = f_1 \circ m$ and $r_2 = f_2 \circ m$ usually land in different sets, so their outputs cannot be compared directly. They are compared through $M$. An output $a$ of the first and an output $b$ of the second **agree** when some single meaning value could have produced both: there is a $v \in M$ with $f_1(v) = a$ and $f_2(v) = b$. They **disagree** when there is none.

This matches the model's sentence that the meaning settles which of two disagreeing readings is wrong: compute $m(x)$, and see which of $f_1(m(x)) = a$ and $f_2(m(x)) = b$ fails.

It also shows what agreement is worth. Agreement is evidence only about what the two readings constrain jointly. If every output of one is compatible with every output of the other, they agree always and their agreeing says nothing. A difference that only one of them keeps is checked by neither.

So when the model says a check can stop at "agreement between two readings made by separate routes", the routes have to be separate in how they were produced and still overlap in what they show.

## 7. Several meanings

*A sketch.*

With several meanings there are several abstractions $m_i : X \to M_i$, each with its own constraint. Together they tell apart what their join does.

A set of meanings is consistent when some way for the thing to be satisfies all of their constraints. This is Zave and Jackson's definition, and it has a price: every meaning has to be given an interpretation in one common $X$. For meanings in different sign systems that is assumed here, not given. The ViewPoints work declines to assume it and relates specifications by rules between pairs.

Assume each constraint can be satisfied alone. Two meanings cannot contradict when they are independent: every value of one is compatible with every value of the other. Any dependence between them is an overlap, and an overlap is where the two constraints can be inconsistent. So "overlaps" in the model means: wherever what one meaning says limits what another can say.

This does not extend from two to three. Take two bits $x$ and $y$ and their sum mod 2, $z$. Any two of the three are independent. The constraints $x = 1$, $y = 1$, $z = 1$ are satisfiable in pairs and not together. So an overlap can involve three meanings with no two of them overlapping, and checking pairs does not find it.

A shared meet is not the right test for overlap either. Two meanings can determine nothing in common and still be dependent.

## 8. What is not being claimed

- A collection of files in a repository does not form a lattice by being a collection.
- An abstraction function between two bare sets is not automatically one half of a Galois connection.
- A detailed artifact does not automatically refine a less detailed one.
- The meet of two parties' observations is not their common ground ([RFC 003](rfc_003_who_needs_which_distinction.md) section 2).
- $X$ is treated as the same for every party. What a party already knows is one more observation on it. How a party came to be informed is not part of $X$ here, and the standard accounts of knowledge among several parties say it should be.
- $X$ is treated as fixed. In a project whose product is still being invented it is not: the thing is partly made through its readings, and a reading can change what is wanted. The account holds at one moment and says nothing about how $X$ moves.

## What this did for the model

This RFC is in Discussion, so these say what it would do.

- **Confirmed.** an-artifact-makes-some-computations-cheap: the three questions are separate, and they are linked in one direction (sections 1 to 3).
- **Confirmed.** drift-is-the-game: a reading derived from the meaning should not show a difference the meaning does not make (section 5).
- **Limited.** drift-is-the-game: that test applies only to readings derived from the meaning, and passing it is not enough (section 5).
- **Not used.** The order on observations, with its join and meet (section 1). The table of roles (section 4). Several meanings as a join (section 7).
- **Not used yet.** Comparing two readings with each other (section 6). If it is taken up, the sentence in drift-is-the-game about comparing readings is rewritten from it and werkin-a1n is closed.

## Open questions

1. Is the roles table (observes, constrains, produces) worth a sentence in the model, or is it detail that belongs only here?
2. Is section 6 the right shape for equality across readings?
3. Is there a usable account of cost? Clark and Brennan's list of who pays which cost in a medium is the nearest informal one.
4. Section 4 keeps both accounts of where the abstraction lives. Does the model need to choose?

## References

- Brandon Kase, a reply to an early version of the model (2026), kept in [sources](../sources/2026-12-12-brandon-representation-as-a-computational-tool.md). The starting point of this RFC: the lattice of information as the fitting structure, and the separation of information, cost and specification.
- Shannon, "The lattice theory of information" (1953).
- Landauer and Redmond, "A lattice of information" (1993). Cited through Hunt, Sands and Stucki; not read.
- Hunt, Sands and Stucki, "Reconciling Shannon and Scott with a Lattice of Computable Information", POPL 2023, arXiv 2211.10099.
- Larkin and Simon, "Why a Diagram is (Sometimes) Worth Ten Thousand Words" (1987).
- Abadi and Lamport, "The Existence of Refinement Mappings" (1991).
- Lamport, *Specifying Systems* (2002).
- Elliott, "Denotational design with type class morphisms" (2009).
- Zave and Jackson, "Conjunction as Composition" (1993).
