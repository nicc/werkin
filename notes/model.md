# The model

A model of how parties who think differently, people or agents, work on the same thing. It is one current statement, rewritten in place when the thinking changes; git keeps the history.

Claims are agreed by Nic unless marked **proposed** or **open**. An open claim cites the bd issue that tracks it. Each claim has a slug heading, which is how the other notes link to it. Terms are in [GLOSSARY.md](../GLOSSARY.md). The starting material is in [sources/](../sources/).

## The intent

Two parties who think differently cannot hand each other what is in their heads. They work through artifacts both can read. Each artifact makes some kinds of thinking cheap and others expensive, so much of the work is moving a problem into the artifact where the thinking it needs is cheap.

One of those artifacts is the meaning: a plain statement of what the thing is. Between people it could stay in their heads. With agents it has to be written down, and once it is written down, more can be computed from it.

The model is a few building blocks that work together. None of them comes first.

## In brief

**proposed**, adapted from Brandon's synthesis.

> Engineering is choosing, building and relating artifacts so that the questions that matter become cheap to ask, answer and act on.
>
> Each artifact keeps some distinctions, forgets others on purpose, and makes some kinds of reasoning cheap.
>
> As the thing changes, the work is finding which artifacts are missing, which have become misleading, which relationships deserve enforcing, and which knowledge should outlive the implementation.

And for now: as artifacts get cheaper to produce, recognising which one would unlock a problem is worth more.

## Building blocks

### a-sign-not-the-thing

**An artifact is a sign for the thing. It is not the thing and will not become it.**

Nic's reference is Bergson: the lived thing is an infinity, and a symbolic representation is an asymptotic approximation to it. Making an artifact complete is not the aim. Every artifact, the code included, leaves most of the thing out.

**proposed.** The value of an artifact comes as much from what it forgets on purpose as from what it expresses. A model of a recording app's navigation that ignores the marks a user makes can be searched for dead ends; one that also held every mark, timestamp and transcript segment could not. What it leaves out also limits what may be concluded from it.

### an-artifact-makes-some-computations-cheap

**An artifact makes certain computations cheap. Choosing one is choosing which.**

2,310 and 2 × 3 × 5 × 7 × 11 hold the same information. One answers "is it more than 2,000?" at a glance and the other answers "is it divisible by seven?". Larkin and Simon call this informational equivalence without computational equivalence.

*Computation* is meant widely. Checking is one computation. So are perceiving that a transition is awkward, feeling whether an animation is right, searching for a counterexample, executing, and noticing that the wrong problem is being solved. People, agents, programs and mathematics each do some of them cheaply.

What follows:

- **An artifact can be worth having with no new information in it.** A diagram derived entirely from the code is worth drawing if it makes a needed computation cheap.
- **Moving a problem into another artifact is moving it into another context.** A different artifact means a different computation on the problem and a different mentality about it. That is what an artifact is for.

### what-an-artifact-can-tell-apart

**proposed. What an artifact can tell apart can be stated exactly, and it is only one of three things that make an artifact useful.**

Take the set $X$ of ways the thing could be; for software, its possible executions. An artifact is an observation $r : X \to R$. What it can tell apart is the equivalence it induces: $x \sim_r y$ exactly when $r(x) = r(y)$.

One artifact $B$ is at least as informative as another $A$ when $A = f \circ B$ for some $f$: every difference $A$ sees, $B$ sees too. Ordered this way, observations form a lattice, Shannon's lattice of information. The join of two combines what each can tell apart; the meet keeps what both can. Many pairs are incomparable. A screen recording and a database snapshot each see what the other cannot.

The lattice answers only the first of three questions.

| | Question |
|---|---|
| Information | Which distinctions can this artifact make? |
| Cost | What does it cost to make them, or to draw an inference from them? |
| Relevance | Which distinctions matter for the work? |

A full execution trace sits above a statechart in the lattice and is far worse for finding a dead end. Choosing an artifact is choosing on all three.

**The meaning in these terms.** The meaning is an observation $m : X \to M$ too, chosen so that it tells apart exactly what matters. Two things are the same when their meanings are. A reading $r$ is faithful when it factors through the meaning: $r = f \circ m$ for some $f$. A reading that does not factor through it shows a difference the meaning does not contain. That is generative-morphology's test for drift, and it may be the shape of the open question on equality across readings (werkin-a1n). That a reading factors has to be established, by construction or by an argument such as a refinement mapping. It does not follow from the reading being more detailed.

### contexts-artifact-ceremony

**Work between parties has three parts: the contexts they bring, the artifacts they share, and the ceremonies that move artifacts between them.**

A *context* is what a party brings: intent, experience, and the computations it can do cheaply. An *artifact* is something more than one context can read; each projects its own meaning onto it and it stays coherent for all of them. A *ceremony* is how an artifact moves between contexts and how the gap between its readers is repaired. Sprint planning is a ceremony, and so is a turn of conversation with an agent.

The artifacts the parties share are their *common ground*: the space where they can meet meaningfully. Meeting meaningfully means making the right trade-offs: what each artifact loses, and what it costs each side to write and to read.

A user story is one example. The product owner writes it in terms of intent, the engineer reads it for an implementation, and one text holds both. That the same structure describes sprint planning and prompting an agent is the reason to think it is structural.

**proposed.** Contexts are where the computations live. A person can feel whether a design is right; an agent can hold the whole codebase at once; a model checker can search every state. An artifact is chosen for the context that will compute on it.

### one-meaning-several-readings

**Among the artifacts in the common ground, one is the *meaning*. The others are *readings* of it.**

The meaning is the central model of the project: the simplest statement of what the thing is, with no reference to how it is built. A reading is any other artifact a party can read and point at: a labelled diagram, a spec, a lint rule, a test, a jig, the code. When two readings disagree, the meaning settles which is wrong. The meaning and its readings are all artifacts, and each makes different computations cheap.

The idea is Conal Elliott's denotational design, as used in generative-morphology (its RFC 001 and principle 7). There the meaning is a mathematical object simpler than the code, and drawing, scheduling, inspecting and counting are each a reading of it.

**Being the meaning is a role, not a substance.** In mathematics the meaning is stated in something that is not an implementation. An e-commerce model is stated in words and diagrams, and those are symbolic too. What makes a statement the meaning is that it is the simplest one, refers to no implementation, and wins when readings disagree. Nic's projects do this in words: "specs are canonical", and a reading aid that says "where the two disagree, the RFC is right and this file is stale". So the media form a gradient of how much can be computed from them: mathematics with laws, then invariants with tests, then worked examples, then definitions in prose.

**proposed.** A project may have more than one meaning, each authoritative for different questions. For a mark in a recording app, the product principle says why a mark exists, the recorded data says when someone tapped, and the person listening says whether the resulting moment caught what mattered. No one artifact need be authoritative for all three.

### every-project-chooses-a-meaning

**Every project should state its meaning as an explicit artifact, whether or not its domain has an algebra.**

Between people, the meaning could stay in heads. People communicated through readings, the meaning emerged through the process, and that worked because people remember and the process was slow. With agents neither holds. Some collaborators have no heads that persist, and the ceremony is too fast for a meaning to emerge from it. Naur's objection to relying on any stated model is that the theory of a program lives in the heads of the people who built it. That was a description of how teams worked; with agents it is the gap. Whatever part of the meaning is not stated is rebuilt, differently, each time.

A stated meaning is also worth more than a tacit one because more can be computed from it. Readings can be derived from it, checked against it, and compared with each other through it.

**What a stated meaning gives without laws.** Three things: a definition of when two things are the same, a place to settle which of two disagreeing readings is wrong, and a test for drift ([drift-is-the-game](#drift-is-the-game)). mpc-stumbler shows this weaker form working. It was set up from generative-morphology's documents and has no algebra. The section on meaning and laws was dropped and the idea was kept as invariants, each with a test beside it: "Stumble at 0 plays exactly the unstumbled groove"; "the output does not depend on block size". An algebra makes a meaning cheaper to compute with and is not required.

### finding-and-using-meaning

**Computations on readings are how a meaning is found, and a stated meaning is what makes further computations possible. The two run together.**

The meaning is often not available first. generative-morphology started without its algebra and got it on a second pass through the same design. synesthetica found its visual language by climbing from Unicode to SVG to Canvas to WebGL. The low fidelity was deliberate and it helped: a rough reading cannot be judged on its surface, so attention stays on what it says. That is a reading chosen for the computation of finding a meaning, not for being cheap to build. A jig, where Nic dials in defaults, distributions and ranges in a browser, is another reading of this kind: it is for finding out what is wanted. What makes a good one is in [RFC 001](../rfcs/rfc_001_what_makes_a_good_jig.md) (werkin-afw).

Once a meaning is stated, the direction reverses: readings are derived from it and checked against it. generative-morphology's principle "Meaning before representation" is a rule for that phase.

A project is not in one phase or the other. At any moment part of its meaning is settled and computed from, part is being found through rough readings, and part has not been noticed yet. Working with agents means moving between these constantly, and the model is meant to describe each.

### drift-is-the-game

**The meaning and its readings move apart from what they stand for and from each other. Handling that is the work, not a problem waiting for a final answer.**

Drift is the default state: the lived thing keeps moving and the symbols stay still. The question is how cheaply it can be noticed and repaired, not how to prevent it. Noticing drift is a computation like any other, so it needs artifacts that make it cheap: enforce readings structurally with tools, and shape the meaning so that it lends itself to checking.

Drift has two directions, and each is noticed by a different context.

- **Intent against meaning.** Does the meaning still say what I want? Only a person can check this, through readings made for perception: a chart, a prototype, a jig, the running thing.
- **Meaning against readings.** Is each reading faithful? Machines check this where the form of the reading allows: types, static analysis, fitness functions, property tests.

What follows:

- **A test for drift.** A reading that shows a difference the meaning does not contain has drifted ([what-an-artifact-can-tell-apart](#what-an-artifact-can-tell-apart)). This is generative-morphology's rule applied here: "an observation that can tell apart two values with the same meaning is a bug in the abstraction." Nic notes that it comes down to equality comparisons across readings, which has not been worked out (**open**, werkin-a1n).
- **The cost of a check belongs to the meaning and the reading together.** The meaning says what there is to check: what counts as equal, which laws hold. The form of a reading sets what the check costs. generative-morphology keeps its structures as plain data, not functions, because data "can be compared, generated by fast-check, and shown in an inspector". Behaviour-driven development is the cautionary case: its check on the person's side was reading prose specifications, which is expensive and dull, so people stopped.
- **The regress stops somewhere.** The check on a reading is itself a reading that could be wrong. It stops at a reference reading shaped so closely like the meaning that checking it is trivial, at agreement between two independent readings, or at a person looking. This is why a reading made for a person has to be faithful: if it can show something the meaning does not determine, what the person feels in it says nothing about the meaning. **proposed.** A derived reading can still check what it was derived from. A statechart generated from code can expose a flaw in that code, because the person looking brings an independent expectation. The independence is in the judgment, not in the reading.
- **Drift is also a signal.** Sometimes the implementation is right and the meaning is stale. The meaning is then changed on purpose, and the readings follow it again. A reading never overrules it silently.
- **proposed.** An artifact can show what should be checked, not only check it. In one of Brandon's projects a model checker found several violations of stated promises, but a state with no way out was seen on a chart of the same model. Nobody had thought to ask the checker. The chart led to a new promise, and the model gained a check.

### agents-change-the-ceremony

**With an agent the structure is the same as it was between people. The ceremony is different.**

Between people, the different mindsets a problem needs (design, review, specialist views) are split across heads, so the work is sequenced and the sequence is orchestrated. An agent can hold more of those at once, so less of the linear process is needed. What changed is the cost of ceremony, which is now close to zero and continuous. Fast ceremony is the second reason the meaning has to be stated ([every-project-chooses-a-meaning](#every-project-chooses-a-meaning)).

**proposed.** Agents also make artifacts cheap to produce. A reading can be made for the question being asked now, looked at for thirty seconds and thrown away. The durable investment is then often the ability to produce a reading again, not the reading: stable ids that let readings refer to the same things, deterministic replay, structured data, reusable generators, recorded examples. Whether to keep an artifact depends on how stable the knowledge in it is and how costly it would be to recover, not on its medium. A spec can hold yesterday's misunderstanding as firmly as code can.

Two parts of this are not worked out.

- **Consensus is a casualty, and that cuts both ways** (**open**, werkin-ynj). Consensus can be ineffective and time-consuming, so losing the need for it is partly a gain. But shared intent, and a check that intent is still shared, is important, and ceremonies between people supplied it.
- **The two readers are not alike** (**open**, werkin-gus). For a person the artifact supplements their context. For an agent it more or less is the context, rebuilt each time.

## Using the blocks

### the-first-conversation

**The first conversation in a project is about which computations it will need to be cheap, because the answer shapes what is built.**

Part of that answer is the *checking strategy*: a project's answers to three questions. They are not alternatives; a project needs an answer to each. The answers below are the ones Nic's projects have used. Whether the list is complete, and what decides each answer, is **open** (werkin-sh2).

1. **How is the meaning found?** By developing a language through low-fidelity readings ([finding-and-using-meaning](#finding-and-using-meaning)).
2. **How are readings checked against the meaning by machine?** By structure. Can the problem be expressed in a structure that is easy to verify? Can it be an algebra? Are there laws, and will they be property-tested?
3. **How is the meaning checked against intent by a person?** With readings a person can perceive and play with, where the check is often aesthetic; in Nic's projects, usually a jig. Anything operated by hand is hard to use on something real-time while also producing its input, so it is paired with a way to replay input.

Several practices that are costly to add later are preconditions of an answer and not independent choices. Replay needs determinism. Laws need a stated meaning. Pointing at a structure needs stable ids. So the early practices follow from this conversation.

**proposed.** The same questions recur through a project, not only at its start, and can be asked of any piece of work: What can I not see? What artifact would make it obvious? What does that artifact leave out? How will I know when it disagrees with the thing or with another artifact? Should it be kept, regenerated, or thrown away?

### the-knowledge-is-the-source

**The knowledge is the source. These notes are an implementation of it.**

In the model's own terms the notes are one reading, which a graph or something visual could sit beside or replace. What a new project receives is derived from the knowledge and not kept as a separate set of templates beside it, so there is one thing to drift and not two. Detail in [outputs.md](outputs.md).

## Prior art

References the model draws on or resembles. None has been read closely for this project yet.

| Reference | Bears on |
|---|---|
| Larkin and Simon, "Why a Diagram is (Sometimes) Worth Ten Thousand Words" (1987) | [an-artifact-makes-some-computations-cheap](#an-artifact-makes-some-computations-cheap): informational against computational equivalence. Source of the framing. |
| Shannon's lattice of information; a modern treatment in arXiv 2211.10099 | Ordering artifacts by the distinctions they can make. Says nothing about cost or use, which is why it is not enough alone. |
| Finkelstein et al., ViewPoints (1994) | Overlapping, partial, sometimes contradictory specifications in different notations. |
| Abadi and Lamport, refinement mappings (1991) | That a detailed reading refines a meaning has to be established by a mapping, not assumed. |
| Star and Griesemer, boundary objects (1989) | [contexts-artifact-ceremony](#contexts-artifact-ceremony): artifacts flexible enough for each community, robust enough to keep one identity. |
| Galison, trading zones | The pidgin that forms between contexts. |
| Clark, common ground | [contexts-artifact-ceremony](#contexts-artifact-ceremony): the source of the name. |
| Bergson, lived versus symbolic | [a-sign-not-the-thing](#a-sign-not-the-thing). Nic's reference. |
| Peirce, the sign triad; Korzybski, map and territory | One sign, several interpretants. |
| Cheng Lou, a higher-dimensional object seen through rotating projections | [a-sign-not-the-thing](#a-sign-not-the-thing). Brandon's amendment: the object is partly constructed through its projections, and changing a projection can change it. |
| Elliott, denotational design | [one-meaning-several-readings](#one-meaning-several-readings). In use in generative-morphology. |
| Evans, domain-driven design | [every-project-chooses-a-meaning](#every-project-chooses-a-meaning): the domain model as the non-algebraic case. |
| Naur, "Programming as Theory Building" | [every-project-chooses-a-meaning](#every-project-chooses-a-meaning): the theory lives in heads. |
| Alloy, TLA+, Quint | Lightweight formal models as meanings, and as artifacts that make search cheap. |
| Specification by Example, BDD | [drift-is-the-game](#drift-is-the-game): the cautionary case. |
| Lenses (bidirectional transformations), compiler IRs | Formal versions of two artifacts kept consistent. |
| Ford, Parsons, Kua, fitness functions | Architecture as executable checks. |
| Victor, explorable explanations, "Up and Down the Ladder of Abstraction" | Readings for discovery; the fidelity ladder in [finding-and-using-meaning](#finding-and-using-meaning). |
| Schön, *The Reflective Practitioner* | "Conversation with the materials". |

## Open threads

`bd ready` is the current list. As of this revision: what makes a good jig (werkin-afw, RFC 001); what remains of the first conversation (werkin-sh2); consensus (werkin-ynj); asymmetry (werkin-gus); equality across readings (werkin-a1n).
