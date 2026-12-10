# The model

A model of how parties who think differently, people or agents, work on the same thing. It is one current statement, rewritten in place when the thinking changes; git keeps the history.

Claims are agreed by Nic unless marked **proposed** or **open**. An open claim cites the bd issue that tracks it. Each claim has a slug heading, which is how the other notes link to it. Terms are in [GLOSSARY.md](../GLOSSARY.md). The starting material is [sources/2026-12-10-harnessing-transcript.md](../sources/2026-12-10-harnessing-transcript.md).

## The idea

Two parties who think differently cannot hand each other what is in their heads. They work through something both can read. That thing is never the thing it stands for, so it goes out of date, and most of the practical work is deciding how that will be noticed.

## In one paragraph

Work between parties who bring different contexts goes through common ground: a space where they can meet meaningfully. In it they choose a meaning, a central model that is distinct from anything built from it, and everything else is a reading of that meaning: a diagram, a spec, a test, a jig, the code. Nothing symbolic holds the lived thing, so the meaning and its readings drift from what they stand for and from each other. The practical work is choosing, early, how that drift will be checked, because the choice shapes what gets built and in what order. With an agent the structure is the same as it was between people but the ceremony is different: cheaper, continuous, less linear, and without the consensus that used to come with it.

## The setting

### contexts-artifact-ceremony

**Work between parties has three parts: the contexts they bring, an artifact both can read, and a ceremony that moves it between them.**

A *context* is what a party brings: intent, experience, a way of computing on the problem. An *artifact* is something more than one context can read. A *ceremony* is how the artifact moves between them. The product-owner and engineer relationship is one instance: the participants in a ceremony stand for context spaces, and the ceremony exists to move information between them through an artifact.

That this describes both sprint planning and prompting an agent is the reason to think it is structural.

### common-ground

**The space between the parties where they can meet meaningfully is the *common ground*.**

Each side puts its context into a form the other can read, and something is lost on the way. Meeting meaningfully means making the right trade-offs: what is lost, and what it costs each side to write and to read. One user story for it, seen through the artifact: to be able to speak in terms of human intent and to read in terms of implementation, with both remaining coherent. It is an example, not the definition.

### a-sign-not-the-thing

**An artifact is a sign for the thing. It is not the thing and will not become it.**

It has to hold meaning in each context separately. Nic's reference is Bergson: the lived thing is an infinity, and a symbolic representation is an asymptotic approximation to it. Making the artifact complete is not the aim.

What the artifact is for: moving the problem into a different context space, which means a different computation on it and a different mentality about how to approach it.

## The meaning and its readings

### one-meaning-several-readings

**In the common ground the parties state one *meaning*. Everything else is a *reading* of it.**

The meaning is the central model of the project: the simplest statement of what the thing is, with no reference to how it is built. A reading is anything derived from the meaning that a party can read and point at: a labelled diagram, a spec, a lint rule, a test, the code. When two readings disagree, the meaning settles which is wrong.

The idea is Conal Elliott's denotational design, as used in generative-morphology (its RFC 001 and principle 7). There the meaning is a mathematical object simpler than the code, and drawing, scheduling, inspecting and counting are each a reading of it. Labelled diagrams and a plain-words account of the laws are readings made for the person.

Readings differ in who they are for. Some are for a machine to run and some are for a person to look at. A *jig* is the reading a person plays with ([jig-is-narrow](#jig-is-narrow)).

### every-project-chooses-a-meaning

**Every project should choose a model to play that central role, whether or not its domain has an algebra.**

The idea comes from mathematics, so it could be taken to apply only where the domain can be stated as an algebra with laws. It applies more widely. An algebra makes the meaning more checkable and is not required.

**What a stated meaning gives without laws.** Three things: a definition of when two things are the same, a place to settle which of two disagreeing readings is wrong, and a test for drift ([drift-is-the-game](#drift-is-the-game)). mpc-stumbler shows this weaker form working. It was set up from generative-morphology's documents and has no algebra. The section on meaning and laws was dropped and the idea was kept as invariants, each with a test beside it: "Stumble at 0 plays exactly the unstumbled groove"; "the output does not depend on block size".

**Being the meaning is a role, not a substance.** In mathematics the meaning is distinct from every reading because it is stated in something that is not an implementation. An e-commerce model is stated in words and diagrams, and those are symbolic too. What makes a statement the meaning is that it is the simplest one, refers to no implementation, and wins when readings disagree. Nic's projects already do this in words: "specs are canonical", and a reading aid that says "where the two disagree, the RFC is right and this file is stale". So the media form a gradient of checkability and not two kinds: mathematics with laws, then invariants with tests, then worked examples, then definitions in prose. Behaviour-driven development tried to make the last of these executable; why that failed is under [drift-is-the-game](#drift-is-the-game).

**The meaning is often not available first.** generative-morphology started without its algebra and got it on a second pass through the same design. synesthetica found its visual language by climbing from Unicode to SVG to Canvas to WebGL. generative-morphology's principle "Meaning before representation" is a rule for once there is a meaning. Before that, cheap low-fidelity readings are how it is found ([the-checking-strategy-comes-first](#the-checking-strategy-comes-first)).

**Agents make it more necessary.** Naur's objection to relying on any stated model is that the theory of a program lives in the heads of the people who built it, and no artifact captures it. A team can lean on that. An agent has no head that persists between sessions, so whatever part of the theory is not stated is rebuilt, differently, each time ([agents-change-the-ceremony](#agents-change-the-ceremony)).

## Drift and checking

### drift-is-the-game

**The meaning and its readings move apart from what they stand for. Handling that is the work, not a problem waiting for a final answer.**

Drift is the default state: the lived thing keeps moving and the symbols stay still. The question is how cheaply each side can notice and repair it, not how to prevent it. Two things are done about it: enforce the readings structurally with tools, and design the model so that it lends itself to verification.

Drift has two directions, and each needs its own checker.

- **Intent against meaning.** Does the meaning still say what I want? Only a person can check this, through readings made for perception. A jig is how that check is made cheap.
- **Meaning against readings.** Is each reading faithful? Machines check this where the form of the reading allows: types, static analysis, fitness functions, property tests.

What follows:

- **A test for drift.** A reading that shows a difference the meaning does not contain has drifted. This is generative-morphology's rule applied here: "an observation that can tell apart two values with the same meaning is a bug in the abstraction." Nic notes that it comes down to equality comparisons across readings, which has not been worked out (**open**, werkin-a1n).
- **Readings are chosen for how cheaply they can be checked, not only for what they can express.** Behaviour-driven development is the cautionary case. Its check on the person's side was reading prose specifications, which is expensive and dull, so people stopped.
- **Drift is also a signal.** Sometimes the implementation is right and the meaning is stale. A good loop lets either side win.

**proposed.** That last point does not contradict the meaning winning when readings disagree. A disagreement can show that the meaning was wrong. The meaning is then changed on purpose, and the readings follow it again. A reading never overrules it silently.

### checkability-belongs-to-the-pair

**How checkable a project is depends on the meaning and a reading together, not on the meaning alone.**

Whether a reading applies the meaning correctly has to be checkable too, so a reading is also chosen for its checkability. A JavaScript jig with JavaScript unit tests is the crude case.

- The meaning says *what there is to check*: what counts as equal, which laws hold. The form of a reading sets *what the check costs*. Both are chosen.
- generative-morphology chose a reading's form on these grounds. Its structures are plain data, not functions, because data "can be compared, generated by fast-check, and shown in an inspector", and its representation keeps the shape of the meaning so that "structural equality is semantic equality". The alternative closer to Elliott's own style was rejected for being harder to check.
- It is recursive, since the check on a reading is itself a reading that could be wrong. The regress stops in one of three places: at a reference reading shaped so closely like the meaning that checking it is trivial; at agreement between two independent readings (generative-morphology plans to keep a plain version as the reference for any fast one); or at a person looking.
- This is why a jig has to be a faithful reading. If a jig can show something the meaning does not determine, what the person feels in it tells them nothing about the meaning.

### the-checking-strategy-comes-first

**How drift will be checked is decided at the start of a project, because the decision shapes what is built.**

A *checking strategy* is a project's answers to three questions. They are not alternatives; a project needs an answer to each. The answers below are the ones Nic's projects have used. Whether the list is complete, and what decides each answer, is **open** (werkin-sh2).

1. **How is the meaning found?** By developing a language through low-fidelity readings. When the work is design-led the meaning is still being developed, and that warrants its own approach. In synesthetica Nic went from Unicode to SVG to HTML Canvas to WebGL. The reason was not to keep implementations cheap and iterate. It was to develop a language, and the low fidelity helped: a rough reading cannot be judged on its surface, so attention stays on what it says.
2. **How are readings checked against the meaning by machine?** By structure. Can the problem be expressed in a structure that is easy to verify? Can it be an algebra? Can the meaning be stated mathematically? Are there laws, and will they be property-tested?
3. **How is the meaning checked against intent by a person?** With a jig, where the check is aesthetic. A jig works statically. For anything real-time it is hard to operate the jig and produce input at once, so the jig is paired with a way to replay input.

Several practices that are costly to add later are preconditions of an answer and not independent choices. A jig with replay needs determinism. Laws need a stated meaning. Pointing at a structure needs stable ids. So *the first conversation in a new project is this decision*, and the early practices follow from it.

### jig-is-narrow

**A jig is the thing Nic plays with in a browser to dial in the experience: defaults, distributions, ranges.**

It is one kind of reading, not a name for readings in general.

What makes a good jig is under discussion in its own document, [RFC 001](../rfcs/rfc_001_what_makes_a_good_jig.md) (werkin-afw). Nothing from it is settled here until it is accepted there.

## With an agent

### agents-change-the-ceremony

**With an agent the structure is the same as it was between people. The ceremony is different.**

Between people, the different mindsets a problem needs (design, review, specialist views) are split across heads, so the work is sequenced and the sequence is orchestrated. An agent can hold more of those at once, so less of the linear process is needed. Reviews and specialist passes still happen; from the person's side they are internalised by the agent.

What changed is the cost of ceremony, which is now close to zero and continuous. The structure did not change.

Two parts of this are not worked out.

- **Consensus is a casualty, and that cuts both ways** (**open**, werkin-ynj). Consensus can be ineffective and time-consuming, so losing the need for it is partly a gain. But shared intent, and a check that intent is still shared, is important, and ceremonies between people supplied it. What does that now, and what benefits and dangers the new arrangement introduces, is to be unpacked.
- **The two readers are not alike** (**open**, werkin-gus). For a person the artifact supplements their context. For an agent it more or less is the context, rebuilt each time.

## Applied to this knowledge base

### the-knowledge-is-the-source

**The knowledge is the source. These notes are an implementation of it.**

In the model's own terms the notes are one reading, which a graph or something visual could sit beside or replace. What a new project receives is derived from the knowledge and not kept as a separate set of templates beside it, so there is one thing to drift and not two. Detail in [outputs.md](outputs.md).

## Prior art

References the model draws on or resembles. None has been read closely for this project yet.

| Reference | Bears on |
|---|---|
| Star and Griesemer, boundary objects (1989) | [contexts-artifact-ceremony](#contexts-artifact-ceremony): artifacts flexible enough for each community, robust enough to keep one identity. Closest match. |
| Galison, trading zones | The pidgin that forms between contexts. |
| Clark, common ground | [common-ground](#common-ground): the source of the name. |
| Bergson, lived versus symbolic | [a-sign-not-the-thing](#a-sign-not-the-thing). Nic's reference. |
| Peirce, the sign triad; Korzybski, map and territory | One sign, two interpretants. |
| Elliott, denotational design | [one-meaning-several-readings](#one-meaning-several-readings). In use in generative-morphology. |
| Evans, domain-driven design | [every-project-chooses-a-meaning](#every-project-chooses-a-meaning): the domain model as the non-algebraic case. Ubiquitous language, bounded contexts. |
| Naur, "Programming as Theory Building" | [every-project-chooses-a-meaning](#every-project-chooses-a-meaning): the theory lives in heads. |
| Alloy, TLA+ | Lightweight formal models as meanings. |
| Specification by Example, BDD | [drift-is-the-game](#drift-is-the-game): the cautionary case. |
| Lenses (bidirectional transformations), compiler IRs | Formal versions of two views kept consistent. |
| Ford, Parsons, Kua, fitness functions | Architecture as executable checks. |
| Victor, explorable explanations, "Up and Down the Ladder of Abstraction" | Jigs; and the fidelity ladder in [the-checking-strategy-comes-first](#the-checking-strategy-comes-first). |
| Schön, *The Reflective Practitioner* | "Conversation with the materials". |

## Open threads

`bd ready` is the current list. As of this revision: what makes a good jig (werkin-afw, RFC 001); what remains of the checking strategy (werkin-sh2); consensus (werkin-ynj); asymmetry (werkin-gus); equality across readings (werkin-a1n).
