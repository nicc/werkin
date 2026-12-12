# The model

A model of how parties who think differently, people or agents, work on the same thing. It is one current statement, rewritten in place when the thinking changes. Changes are reviewed in pull requests and git keeps the history.

Each block has a slug heading, which is how the other notes link to it. Terms are in [GLOSSARY.md](../GLOSSARY.md). A question that is still open cites the bd issue that tracks it. The starting material is in [sources/](../sources/).

## The intent

Two parties who think differently cannot hand each other what is in their heads. They work through artifacts both can read. Between people, much of what the work meant could stay in heads and settle slowly. With agents it cannot: some collaborators remember nothing between sessions, and the work moves too fast for an understanding to settle unaided.

The model is for working in that condition. It is a set of blocks that describe what is going on at any moment, not a procedure. In six lines:

1. An artifact is a sign for the thing, never the thing.
2. Each artifact makes some computations cheap and others expensive.
3. Parties differ in what they compute cheaply, so they work through artifacts they share.
4. Some shared artifacts are given the role of meaning: they say what the thing is and settle disagreements. The rest are readings.
5. Meaning is found by computing on readings, and once written down it lets more be computed.
6. All of it drifts, and noticing drift is one more computation.

## The blocks

### a-sign-not-the-thing

**An artifact is a sign for the thing. It is not the thing and will not become it.**

The reference is Bergson: the lived thing is an infinity, and a symbolic representation approaches it without arriving. So completeness is not the aim. Every artifact, the code included, leaves most of the thing out.

What an artifact leaves out is part of its value. A navigation model of a recording app that ignores the marks a user makes can be searched for dead ends. One that also held every mark, timestamp and transcript segment could not. What it leaves out also limits what may be concluded from it.

### an-artifact-makes-some-computations-cheap

**An artifact makes some computations cheap. Choosing an artifact is choosing which.**

2,310 and 2 × 3 × 5 × 7 × 11 hold the same information. One answers "is it more than 2,000?" at a glance; the other answers "is it divisible by seven?". Larkin and Simon call this informational equivalence without computational equivalence.

*Computation* is meant widely. Checking is one. So are perceiving that a transition is awkward, feeling whether an animation is right, searching for a counterexample, executing, and noticing that the wrong problem is being solved.

So an artifact can be worth making with no new information in it. A chart drawn entirely from the code earns its place if it makes a needed computation cheap.

Three questions can be asked of any artifact, and their answers are independent.

| Question | What it turns on |
|---|---|
| What can it tell apart? | Two states that look the same in an artifact cannot be distinguished by anything computed from it. |
| What does it cost to use? | The same information can be cheap in one form and expensive in another, and the cost depends on who is computing. |
| Does it say what matters? | Showing more does not say which differences matter or what should happen. That has to be stated. |

A full execution trace tells apart more than a statechart and is far worse for finding a dead end. The exact version of this is in [RFC 002](../rfcs/rfc_002_what_an_artifact_can_tell_apart.md).

### contexts-artifact-ceremony

**Parties differ in what they can compute cheaply, so they work through artifacts they share.**

A *context* is what a party brings: intent, experience, and the computations it does cheaply. A person can feel whether a design is right. An agent can read a whole codebase in one pass. A model checker can search every state. An artifact is chosen for the context that will compute on it. Moving a problem into another artifact moves it into another context: a different computation on it, and a different mentality about it.

The space where contexts meet meaningfully is the *common ground*, and shared artifacts are what it is made of. Meeting meaningfully means making the right trade-offs: what each artifact loses, and what it costs each side to write and to read. A user story is an example. The product owner writes it in terms of intent, the engineer reads it for an implementation, and one text holds both.

A *ceremony* is how an artifact moves between contexts and how the gap between its readers is repaired. Sprint planning is one. A turn of conversation with an agent is another. The same three parts describe both, which is the reason to think the structure is general.

### meaning-and-readings

**Some shared artifacts are given the role of *meaning*. The rest are *readings*.**

A meaning answers the third question above. It says what the thing is, which differences matter and what should happen. It is the simplest such statement, it refers to no implementation, and when two readings disagree it settles which is wrong. A reading is any other artifact: a labelled diagram, a spec, a test, a lint rule, a prototype, the code. Meaning and readings are all artifacts, and each makes different computations cheap.

The idea is Conal Elliott's denotational design, as used in generative-morphology (its RFC 001 and principle 7). There the meaning is a mathematical object simpler than the code, and drawing, scheduling, inspecting and counting are each a reading of it.

**Being a meaning is a role, not a substance.** In mathematics a meaning is stated in something that is not an implementation. An e-commerce model is stated in words and diagrams, and those are symbolic too. What makes either one a meaning is the role it plays. Projects already do this in plain words: "specs are canonical"; "where the two disagree, the RFC is right and this file is stale".

**An algebra helps and is not required.** The media form a gradient of how much can be computed from them: mathematics with laws, then invariants with tests, then worked examples, then definitions in prose. Even at the prose end a stated meaning gives a definition of when two things are the same, a place to settle a disagreement, and a test for drift. mpc-stumbler has no algebra. Its meaning is a list of invariants, each with a test beside it: "Stumble at 0 plays exactly the unstumbled groove"; "the output does not depend on block size".

### few-meanings-or-many

**A project can have more than one meaning. How many is a trade-off.**

Take a mark in a recording app. A product principle says why marks exist. The recorded data says when someone tapped. A grouping rule says which marks belong to one moment. The person listening says whether the moment caught what mattered. No single artifact is authoritative for all four.

- **Too few.** One statement is written in one sign system, and every sign system has limits. A statechart cannot say how a gesture should feel, and prose cannot be searched for dead ends. Whatever the one meaning cannot say, the readings end up deciding, and nothing checks them.
- **Too many.** Several meanings triangulate the thing better. But meaning spread over many artifacts is easy to overlook, nobody holds all of it, and two meanings that overlap can contradict each other with nothing above them to settle it. An agent meets this first, because it knows only the ones it was pointed at.

What keeps several workable:

- **One authority per question.** Each meaning says what it is authoritative for. What has to be kept is one place that settles any given question, not one meaning.
- **Overlaps are stated.** Where two meanings speak about the same thing, one is named as winning or the two are reconciled.
- **A short index** says which meaning answers what, small enough to read at the start of every session.
- **An artifact that is authoritative for nothing is a reading**, however useful it is.

The nearest existing practice is domain-driven design's bounded contexts with a context map.

### the-meaning-has-to-be-written-down

**Between people the meaning could stay in heads. With agents it has to be an artifact.**

People communicated through readings and let the meaning emerge through the process. That worked because people remember and the process was slow. Naur described it: the theory of a program lives in the heads of those who built it. With agents neither condition holds. Some collaborators have no memory between sessions, and the ceremony is too fast for an understanding to settle unaided. Whatever part of the meaning is not written down is rebuilt, differently, each time.

Writing it down is not the same as knowing it first. A meaning is still found gradually ([finding-and-using-meaning](#finding-and-using-meaning)). What changes is that it cannot stay tacit while it is being found. Each piece is written down when it is found, rough and provisional if need be, and revised as it moves.

A written meaning is also worth more than a tacit one, because more can be computed from it. Readings can be derived from it, checked against it and compared through it.

### finding-and-using-meaning

**Meaning is found by computing on readings, and a written meaning lets more be computed. The two run together.**

The loop: make a reading, compute on it (often by looking), notice something, write it into the meaning, then derive and check from there. Four forms it has taken:

- **Rough readings, to find a language.** synesthetica found its visual language by climbing from Unicode to SVG to Canvas to WebGL. The low fidelity was deliberate. A rough reading cannot be judged on its surface, so attention stays on what it says. The purpose was to find a language, not to save effort.
- **A second pass.** generative-morphology started without its algebra and got it on a second pass through the same design.
- **A reading that shows what to ask.** In one project a model checker found several violations of stated promises, but a state with no way out was seen on a chart drawn from the same model. Nobody had thought to ask the checker. The chart led to a new promise, and the model gained a check.
- **A reading to play with.** A jig is a panel in the browser for dialling in values by feel. It is for finding out what is wanted, including the part that will never go into words ([RFC 001](../rfcs/rfc_001_what_makes_a_good_jig.md), werkin-afw).

A reading can also change what is wanted, not only reveal it. The thing is partly made through its readings.

At any moment a project holds meaning in three states: written down and computed from, being found through readings, and not yet noticed. Working with agents means moving between them many times an hour. generative-morphology's "Meaning before representation" is a rule for the first state, not a rule about the order of a whole project.

### drift-is-the-game

**Artifacts move apart from the thing and from each other. The work is noticing it cheaply, not preventing it.**

Drift is the default state: the lived thing keeps moving and the symbols stay still. Noticing it is a computation like any other, so it needs artifacts that make it cheap.

It has two directions, and each is noticed by a different context.

- **Intent against meaning.** Does the meaning still say what is wanted? Only a person can tell, through readings made for perception: a chart, a prototype, a jig, the running thing.
- **Meaning against readings.** Does each reading say what the meaning says? Machines check this where the form of the reading allows: types, static analysis, fitness functions, property tests.

What follows:

- **Either side can be wrong.** The meaning settles a disagreement between two readings. It does not settle one between itself and what is wanted. When a reading shows that the meaning is stale, the meaning is changed on purpose and the readings follow it again. A reading never overrules it silently.
- **A test for drift.** A reading that shows a difference the meaning does not contain has drifted. generative-morphology's version: "an observation that can tell apart two values with the same meaning is a bug in the abstraction". It matters most for a reading made for a person, because what they feel in it then says nothing about the meaning. The test is necessary and not sufficient: a reading that shows nothing passes it, so a reading also has to show what the meaning says it should ([RFC 002](../rfcs/rfc_002_what_an_artifact_can_tell_apart.md)). Comparing readings with each other is open (werkin-a1n).
- **The cost of a check belongs to the meaning and the reading together.** The meaning says what there is to check, and the form of the reading sets what checking costs. generative-morphology keeps its structures as plain data because data "can be compared, generated by fast-check, and shown in an inspector". Behaviour-driven development is the cautionary case: its check on the person's side was reading prose specifications, which is dull, so people stopped.
- **The regress stops somewhere.** A check is itself a reading that could be wrong. It stops at a reference reading shaped so closely like the meaning that checking it is trivial, at agreement between two independent readings, or at a person looking.
- **Independence can be in the judgment.** A statechart generated from code can expose a flaw in that code, because the person looking brings their own expectation to it.

### agents-change-the-ceremony

**With an agent the parts are the same as between people. The ceremony and the cost of an artifact are different.**

Between people, the mindsets a problem needs (design, review, specialist views) are split across heads, so the work is sequenced and the sequence is orchestrated. An agent holds more of them at once, so less of the line is needed. Reviews and specialist passes still happen, mostly inside the agent's turn. Ceremony is now close to free and continuous.

Artifacts are cheap too. A reading can be made for the question being asked now, looked at for thirty seconds and thrown away. Three things follow.

- **The durable investment is often the ability to produce a reading again**, not the reading: stable ids that let readings refer to the same things, deterministic replay, structured data, reusable generators, recorded examples.
- **Whether to keep an artifact depends on how stable the knowledge in it is** and what it would cost to recover, not on its medium. A spec can hold yesterday's misunderstanding as firmly as code can.
- **Recognising which artifact would unlock a problem is worth more** than being able to produce it.

Two parts are not worked out.

- **Consensus is a casualty, and that cuts both ways** (werkin-ynj). Consensus can be slow and ineffective, so losing the need for it is partly a gain. But shared intent, and a check that it is still shared, matters, and ceremonies between people supplied it.
- **The two readers are not alike** (werkin-gus). For a person an artifact supplements their context. For an agent it more or less is the context, rebuilt each time.

## Using the blocks

### the-first-conversation

**A project's first conversation is about which computations it needs to be cheap, because the answer shapes what is built.**

Three questions have come up in every project so far, and a project needs an answer to each. Together the answers are its *checking strategy*. What decides them, and whether the list is complete, is open (werkin-sh2).

1. **How will the meaning be found?** For design-led work, by developing a language through low-fidelity readings ([finding-and-using-meaning](#finding-and-using-meaning)).
2. **How will a machine check readings against the meaning?** By structure. Can the problem be put in a form that is easy to verify? Can it be an algebra? Are there laws, and will they be property-tested?
3. **How will a person check the meaning against what they want?** With readings to perceive and play with, often a jig. Where the thing responds to live input, a person cannot play it and adjust it at once, so input is recorded and replayed.

Several practices that are costly to add later are preconditions of an answer, not independent choices. Replay needs determinism. Laws need a written meaning. Pointing at a structure needs stable ids. So the early practices follow from this conversation.

The same conversation recurs at every size of work, as five questions. What can I not see? What artifact would make it obvious? What does that artifact leave out? How will I know when it disagrees with the thing or with another artifact? Should it be kept, regenerated or thrown away?

### the-knowledge-is-the-source

**The knowledge is the source. These notes are one reading of it.**

A graph or something visual could sit beside the notes or replace them. What a new project receives is derived from the knowledge and not kept as a separate set of templates beside it, so there is one thing to drift and not two. Detail in [outputs.md](outputs.md).

## Prior art

References the model draws on or resembles. None has been read closely for this project yet.

| Reference | Bears on |
|---|---|
| Bergson, lived versus symbolic | [a-sign-not-the-thing](#a-sign-not-the-thing). |
| Peirce, the sign triad; Korzybski, map and territory | One sign, several interpretants. |
| Cheng Lou, a higher-dimensional object seen through rotating projections | [a-sign-not-the-thing](#a-sign-not-the-thing). Amended here: the object is partly made through its projections. |
| Larkin and Simon, "Why a Diagram is (Sometimes) Worth Ten Thousand Words" (1987) | [an-artifact-makes-some-computations-cheap](#an-artifact-makes-some-computations-cheap): informational against computational equivalence. |
| Shannon, the lattice of information; Hunt, Sands and Stucki (POPL 2023) | Ordering artifacts by what they can tell apart. [RFC 002](../rfcs/rfc_002_what_an_artifact_can_tell_apart.md). |
| Abadi and Lamport, refinement mappings (1991) | That a detailed reading satisfies a meaning has to be established by a mapping, not assumed. |
| Star and Griesemer, boundary objects (1989) | [contexts-artifact-ceremony](#contexts-artifact-ceremony): artifacts flexible enough for each community, robust enough to keep one identity. |
| Galison, trading zones | The pidgin that forms between contexts. |
| Clark, common ground | [contexts-artifact-ceremony](#contexts-artifact-ceremony): the source of the name. |
| Elliott, denotational design | [meaning-and-readings](#meaning-and-readings). In use in generative-morphology. |
| Alloy, TLA+, Quint | Lightweight formal models as meanings, and as artifacts that make search cheap. |
| Evans, domain-driven design | [few-meanings-or-many](#few-meanings-or-many): bounded contexts and the context map. Also the domain model as a meaning with no algebra. |
| Finkelstein et al., ViewPoints (1994) | [few-meanings-or-many](#few-meanings-or-many): overlapping, partial, sometimes contradictory specifications in different notations. |
| Naur, "Programming as Theory Building" | [the-meaning-has-to-be-written-down](#the-meaning-has-to-be-written-down): the theory lives in heads. |
| Victor, explorable explanations, "Up and Down the Ladder of Abstraction" | [finding-and-using-meaning](#finding-and-using-meaning): readings for discovery. |
| Schön, *The Reflective Practitioner* | [finding-and-using-meaning](#finding-and-using-meaning): "conversation with the materials". |
| Specification by Example, BDD | [drift-is-the-game](#drift-is-the-game): the cautionary case. |
| Lenses (bidirectional transformations), compiler IRs | Formal versions of two artifacts kept consistent. |
| Ford, Parsons, Kua, fitness functions | Architecture as executable checks. |

## Open threads

`bd ready` is the current list. As of this revision: what makes a good jig (werkin-afw, RFC 001); the formal account (RFC 002) and equality across readings (werkin-a1n); what remains of the first conversation (werkin-sh2); consensus (werkin-ynj); asymmetry (werkin-gus).
