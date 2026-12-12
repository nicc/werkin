# The model

A model of how parties who think differently, people or agents, work on the same thing. It is one current statement, rewritten in place when the thinking changes. Changes are reviewed in pull requests and git keeps the history.

Each idea has a slug heading, which is how the other notes link to it. Terms are in [GLOSSARY.md](../GLOSSARY.md). What each reference says, and where the model departs from it, is in [prior-art.md](prior-art.md). A question that is still open cites the bd issue that tracks it. The starting material is in [sources/](../sources/).

## The intent

Two parties who think differently cannot hand each other what is in their heads. They work through artifacts both can read, and each builds an understanding from them. Between people who stayed on the same work, much of what the work meant could stay in heads. With agents it cannot: an agent starts each session with only what is written, and it produces faster than a person can read.

The person is still the one who knows what is wanted. So the work is to write down enough that an agent's understanding lands close each time, and to make a misfit cheap for the person to catch. The model is a set of ideas describing what is going on at any moment in that work, not a procedure. In seven lines:

1. An artifact is a sign for the thing, never the thing.
2. An artifact makes some computations cheap, for a reader who has learned to use it.
3. Parties differ in what they compute cheaply, so they work through artifacts they share.
4. Some shared artifacts are given the role of meaning: they say what the thing is and settle disagreements. The rest are readings.
5. A written meaning is not yet a shared one. A reading shown back is the evidence that it was understood.
6. Meaning is found by computing on readings, and once written down it lets more be computed.
7. All of it drifts, and noticing drift is one more computation.

## The ideas

### a-sign-not-the-thing

**An artifact is a sign for the thing. It is not the thing and will not become it.**

The image is Bergson's. Every symbolic account of a thing is a view of it from somewhere, and views are not pieces: no number of them adds up to the thing. He says this about knowing what a thing is, and allows that symbols serve practical ends well. In a product, the part it applies to is what the thing is like to use and what is wanted of it.

So completeness is not the aim, and what an artifact leaves out is part of its value. A navigation model of a recording app that ignores the marks a user makes can be searched for dead ends. One that also held every mark, timestamp and transcript segment could not. What it leaves out also limits what may be concluded from it.

Leaving out is different from getting wrong. An artifact is right when what it keeps has the structure of the thing. A map that puts a city between the wrong two neighbours is not sparse. It is wrong.

### an-artifact-makes-some-computations-cheap

**An artifact makes some computations cheap, for a reader who has learned to use it. Choosing an artifact is choosing which.**

2,310 and 2 × 3 × 5 × 7 × 11 hold the same information. One answers "is it more than 2,000?" at a glance; the other answers "is it divisible by seven?". The distinction is Simon's, worked out by Larkin and Simon: two representations can be informationally equivalent without being computationally equivalent.

*Computation* is meant more widely here than there. Checking is one. So are perceiving that a transition is awkward, feeling whether an animation is right, searching for a counterexample, executing, and noticing that the wrong problem is being solved.

What is cheap is a use: an artifact, a reader and a question together. A diagram helps only someone who has learned to read it. So an artifact can be worth making with no new information in it. A chart drawn entirely from the code earns its place if it makes a needed computation cheap for whoever will look at it.

Three questions can be asked of any artifact.

| Question | What it turns on |
|---|---|
| What can it tell apart? | Two states that look the same in an artifact cannot be distinguished by anything computed from it. |
| What does it cost to use? | The same information can be cheap in one form and expensive in another, and the cost depends on who is computing. |
| Does it say what matters? | Showing more does not say which differences matter or what should happen. That has to be stated. |

The answers do not determine each other, but the first limits the second: what an artifact cannot tell apart, no computing on it will, and leaving things out is the usual way to make a search cheap. A full execution trace tells apart more than a statechart and is far worse for finding a dead end. The exact version is in [RFC 002](../rfcs/rfc_002_what_an_artifact_can_tell_apart.md).

### contexts-artifact-ceremony

**Parties differ in what they can compute cheaply, so they work through artifacts they share.**

A *context* is what a party brings: intent, experience, and the computations it does cheaply. A person can feel whether a design is right. An agent can read a whole codebase in one pass. A model checker can search every state of a small model. These abilities are learned and tied to a notation, not fixed by the kind of party. An artifact is chosen for the context that will compute on it, and moving a problem into another artifact moves it into another context.

*Common ground* is what the parties each take to be shared. A shared artifact is the basis for it, something both can point to. It is not the common ground itself, because two parties who have read the same text have not necessarily understood the same thing.

What unlike parties share is usually loose where they meet and strict inside each. A user story is an example. The product owner writes it in terms of intent, the engineer builds a stricter version of their own from it, and the story commits to less than either.

A *ceremony* is how an artifact moves between contexts and how each side gets evidence that the other understood it well enough for the purpose. Sprint planning is one. A turn of conversation with an agent is another.

### meaning-and-readings

**Some shared artifacts are given the role of *meaning*. The rest are *readings*.**

A meaning answers the third question above: what the thing is, which differences matter and what should happen. It is the simplest such statement, it says nothing about how the level below it is built, and when two readings disagree it settles which is wrong. A reading is any other artifact: a labelled diagram, a spec, a test, a prototype, the code.

Readings stand in two positions. Some are derived from the meaning and show part of it: a diagram, a table of cases, a panel of controls. Others are what it is the meaning of, and carry more than it does: the code, a trace, the running thing.

The idea is Conal Elliott's denotational design, as used in generative-morphology (its RFC 001 and principle 7). There the meaning is a mathematical object, sameness is defined through it, and laws follow from it. That is the precise end. Using the word for anything looser is this model's extension.

**Being a meaning is a role, held only while it is used.** Projects assign it in plain words: "specs are canonical"; "where the two disagree, the RFC is right and this file is stale". A document called the specification that nobody consults when two things disagree is not the meaning. Whatever they do consult is.

**How much a meaning can do depends on how precisely it is stated.** Mathematics with laws defines sameness for everything. Invariants with tests name particular things that must hold and leave the rest to the code; mpc-stumbler's meaning is such a list ("Stumble at 0 plays exactly the unstumbled groove"). Prose gives a place to argue from. A test for the loose end: does it say enough to act correctly without reading the code? A loose meaning is settled only by someone interpreting it, and an agent interprets it afresh each session, so precision matters more than it did. Other shared artifacts can stay loose where the parties meet. The meaning cannot.

### few-meanings-or-many

**A project can have more than one meaning. How many is a trade-off.**

Take a mark in a recording app. A product principle says why marks exist. The recorded data says when someone tapped. A grouping rule says which marks belong to one moment. The person listening says whether the moment caught what mattered. No single artifact is authoritative for all four.

- **Too few.** One statement is written in one sign system, and every sign system has limits. A statechart cannot say how a gesture should feel, and prose cannot be searched for dead ends. Whatever the one meaning cannot say, the readings end up deciding, and nothing checks them.
- **Too many.** Several meanings triangulate the thing better. But meaning spread over many artifacts is easy to overlook, and two meanings can contradict each other with nothing above them to settle it. An agent meets this first, because it knows only the ones it was pointed at.

What keeps several workable:

- **Each meaning says what it is authoritative for**, so that a question has one place that settles it.
- **Overlaps are found, not planned.** Two meanings overlap wherever what one says limits what the other can say. That usually shows only when they collide, so what is needed is a habit for that moment: write the relation down.
- **The relation has several forms.** One wins. The two are reconciled. One is translated into the other. They are declared unconnected. Or the disagreement is left open on purpose, with what to do on meeting it. A collision is information about what is wanted, and settling it by rule too early throws that away.
- **A short index** says which meaning answers what, small enough to read at the start of every session.
- **An artifact that is authoritative for nothing is a reading**, however useful it is.

The nearest existing practices, domain-driven design's context map and the ViewPoints work on living with inconsistency, both rely on people who remember to restore consistency by talking. The written scope and the index stand in for that here.

### the-meaning-has-to-be-written-down

**With agents the meaning has to be written down. Writing it down does not yet share it.**

Between people the meaning could stay in heads, for as long as the same people stayed. Naur described the arrangement and how it fails: the theory of a program lives in those who built it, and newcomers handed full documentation still got it wrong. He concluded that the theory cannot be written. The model takes his description and not his conclusion. An agent is that newcomer every session, so whatever can be written has to be.

What writing buys is less than handing the understanding over. Each reader rebuilds an understanding from the text, and a more precise text makes the rebuilds land closer together. It does not carry everything: a meaning says what the thing is, not why each part of the code is as it is. Where that remainder is kept is open (werkin-gus).

A written meaning is not yet a shared one. It is shared when there is evidence that it was understood: a reading derived from it and shown back, which the person can accept or reject. Between people that evidence came cheaply, as a by-product of working side by side. With an agent it has to be asked for.

Nor is writing it down the same as knowing it first. A meaning is still found gradually ([finding-and-using-meaning](#finding-and-using-meaning)). What changes is that it cannot stay tacit meanwhile: each piece is written down when it is found, rough and provisional if need be, and revised as it moves.

### finding-and-using-meaning

**Meaning is found by computing on readings, and a written meaning lets more be computed. The two run together.**

The loop: make a reading with some expectation of what it will show, look, notice where it differs, write that into the meaning, then derive and check from there. Without an expectation there is nothing to be surprised by. Four forms the loop has taken:

- **Rough readings, to find a language.** synesthetica found its visual language by climbing from Unicode to SVG to Canvas to WebGL. The low fidelity was deliberate. A rough reading cannot be judged on its surface, so attention stays on what it says.
- **A second pass.** generative-morphology started without its algebra and got it on a second pass through the same design.
- **A reading that shows what to ask.** In one project a model checker found several violations of stated promises, but a state with no way out was seen on a chart drawn from the same model. Nobody had thought to ask the checker. The chart led to a new promise, and the model gained a check.
- **A reading to play with.** A jig is a panel in the browser for dialling in values by feel. It is for finding out what is wanted, including the part that will never go into words ([RFC 001](../rfcs/rfc_001_what_makes_a_good_jig.md), werkin-afw).

A reading can also change what is wanted, not only reveal it. The thing is partly made through its readings, so "found" is partly "invented". What the person values changes far more slowly than what they want from one piece of work, and that slower thing is what lets them judge the change.

At any moment a project holds meaning in three states: written down and computed from, being found through readings, and not yet noticed. Working with agents means moving between them many times an hour. generative-morphology's "Meaning before representation" is a rule for the first state, not a rule about the order of a whole project.

### drift-is-the-game

**Artifacts move apart from the thing and from each other. The work is noticing it cheaply, not preventing it.**

Drift is the default state: the lived thing keeps moving and the symbols stay still. Noticing it is a computation like any other, so it needs an artifact that makes it cheap and something that prompts it.

It has two directions, and each is noticed by a different context.

- **Intent against meaning.** Does the meaning still say what is wanted? Only a person can tell, through readings made for perception: a chart, a prototype, a jig, the running thing.
- **Meaning against readings.** Does each reading say what the meaning says? Machines check this where the form of the reading allows: types, static analysis, property tests.

What follows:

- **Either side can be wrong.** The meaning settles a disagreement between two readings. It does not settle one between itself and what is wanted. When a reading shows that the meaning is stale, the meaning is changed on purpose and the readings follow it again. A reading never overrules it silently.
- **A test for drift, for a reading meant to show the meaning.** If it shows a difference the meaning does not contain, either the reading has drifted or the meaning is missing something. generative-morphology's version: "an observation that can tell apart two values with the same meaning is a bug in the abstraction". It matters most for a reading made for a person, because what they feel in it then says nothing about the meaning. It does not apply to the code or a trace, which always show more than the meaning, and a reading that shows nothing passes it ([RFC 002](../rfcs/rfc_002_what_an_artifact_can_tell_apart.md)). Comparing readings with each other is open (werkin-a1n).
- **The cost of a check belongs to the meaning and the reading together.** The meaning says what there is to check, and the form of the reading sets what checking costs. generative-morphology keeps its structures as plain data because data "can be compared, generated by fast-check, and shown in an inspector".
- **A check needs a trigger as well as a low cost.** Machine checks last because something runs them on every change. A person's check lapses unless something puts it in front of them, where they already work.
- **A check written from the thing it checks agrees with it by construction.** Behaviour-driven development is the cautionary case. Its scenarios were meant to record a conversation held before the code. Many teams kept the scenarios, dropped the conversation and wrote them after the code. An agent that writes the meaning, the code and the tests in one turn does the same: their agreement is one author agreeing with itself.
- **The regress stops somewhere.** A check is itself a reading that could be wrong. It stops at a reference reading shaped so closely like the meaning that checking it is trivial, at agreement between readings made by separate routes, or at a person looking. A reading generated from the code can still expose a flaw in it, because the person looking brings their own expectation.

### agents-change-the-ceremony

**With an agent the parts are the same as between people. What changes is who pays.**

Between people, the mindsets a problem needs (design, review, specialist views) are split across heads, so the work is sequenced and the sequence is orchestrated. An agent holds more of them at once, so less of the line is needed. Reviews and specialist passes still happen, mostly inside the agent's turn.

Producing is now close to free, on the agent's side. Reading and understanding are not, on the person's side, and there is more to read. The person's attention is what the arrangement runs on, and it is where a check gets skipped.

Because producing is cheap, a reading can be made for the question being asked now, looked at for thirty seconds and thrown away. Three things follow.

- **The durable investment is often the ability to produce a reading again**, not the reading: stable ids that let readings refer to the same things, deterministic replay, structured data, reusable generators, recorded examples.
- **Whether to keep an artifact depends on how stable the knowledge in it is** and what it would cost to recover, not on its medium. A spec can hold yesterday's misunderstanding as firmly as code can.
- **Recognising which artifact would unlock a problem is worth more** than being able to produce it. A reading earns its place when it saves the person more attention than it costs them to read.

Two parts are not worked out.

- **What supplies the check that intent is still shared** (werkin-ynj). Cooperation between unlike parties does not depend on consensus, and losing slow consensus-making is partly a gain. What working side by side did supply was a cheap, continuous check that intent was still shared. With an agent that check has to be asked for. What form it should take, and how often, is open.
- **The two readers are not alike** (werkin-gus). For a person an artifact supplements what they already know. For an agent it more or less is the context, rebuilt each time. An agent can check a reading against a written meaning. It cannot check the meaning against what is wanted.

## In use

### the-first-conversation

**A project's first conversation is about which computations it needs to be cheap, and for whom, because the answer shapes what is built.**

Three questions have come up in every project so far, and a project needs an answer to each. Together the answers are its *checking strategy*. What decides them, and whether the list is complete, is open (werkin-sh2).

1. **How will the meaning be found?** For design-led work, by developing a language through low-fidelity readings ([finding-and-using-meaning](#finding-and-using-meaning)).
2. **How will a machine check readings against the meaning?** By structure. Can the problem be put in a form that is easy to verify? Can it be an algebra? Are there laws, and will they be property-tested?
3. **How will a person check the meaning against what they want, and what will prompt them to?** With readings to perceive and play with, often a jig. Where the thing responds to live input, a person cannot play it and adjust it at once, so input is recorded and replayed.

Several practices that are costly to add later are preconditions of an answer, not independent choices. Replay needs determinism. Laws need a written meaning. Pointing at a structure needs stable ids. Checking against a meaning that refers to the past needs the past recorded. So the early practices follow from this conversation.

The same conversation recurs at every size of work, as five questions. What can I not see? What artifact would make it obvious, and to whom? What does that artifact leave out? How will I know when it disagrees with the thing or with another artifact? Should it be kept, regenerated or thrown away?

## Prior art

Each reference has been read. [prior-art.md](prior-art.md) records what each says, how it was read, and where the model departs from it.

| Idea | Draws on | Where the model departs |
|---|---|---|
| a-sign-not-the-thing | Bergson; Korzybski | Bergson counts what a sign leaves out as loss. Here it is also the value. |
| an-artifact-makes-some-computations-cheap | Simon; Larkin and Simon; Shannon | Computation is wider than theirs: feeling and reframing are included. |
| contexts-artifact-ceremony | Clark; Star and Griesemer; Galison | All are about people who persist. A party that forgets is this model's case. |
| meaning-and-readings | Elliott; Lamport; Jackson | Elliott requires mathematics. A meaning in prose is this model's extension. |
| few-meanings-or-many | Evans; the ViewPoints papers | They divide by team or owner. Here the division is by question. |
| the-meaning-has-to-be-written-down | Naur, as the opposing case; Clark and Brennan | Naur says the theory cannot be written. Here writing narrows the rebuilds. |
| finding-and-using-meaning | Schön; Victor; Simon | Schön's practitioner answers with another move. Writing it down is added here. |
| drift-is-the-game | Elliott; Adzic and the BDD accounts; Ford, Parsons and Kua | Lenses prevent drift by construction. The model chooses noticing. |

## Open threads

`bd ready` is the current list. As of this revision: what makes a good jig (werkin-afw, RFC 001); the formal account (werkin-lde, RFC 002) and equality across readings (werkin-a1n); what remains of the first conversation (werkin-sh2); the check that intent is still shared (werkin-ynj); the two readers (werkin-gus); whether the model selects practices (werkin-l7u).
