# The model

## The intent

**Engineering is distributed cognition.** The thinking in a project is not done in one head. It is spread across people, agents and the artifacts between them, and that includes working out what is wanted as well as building it.

The artifacts are where that thinking meets. Two parties who think differently cannot hand each other what is in their heads. They work through artifacts both can read, and each builds an understanding from them. Some of those artifacts are given the role of meaning and the rest are readings, and each one makes some computation cheap for a party who can use it.

Between people who stayed on the same work, much of the thinking could stay in heads. With agents it cannot: an agent starts each session with only what is written, and it produces faster than a person can read. So more has to be decided on purpose: which differences have to be kept, who needs to be able to see them and when, and what can safely be forgotten.

The person is still the one who knows what is wanted. So the work is to write down enough that an agent's understanding lands close each time, and to make a misfit cheap for the person to catch.

The model is a set of ideas describing what is going on at any moment in that work, not a procedure. There are ten, in four groups. Each is given here by its opening sentence.

**What an artifact is**

1. An artifact is a sign for the thing, never the thing.
2. An artifact makes some computations cheap, for a reader who has learned to use it. Choosing an artifact is choosing which.

**How parties work through artifacts**

3. Parties differ in what they compute cheaply, so they meet in artifacts they share.
4. Some shared artifacts are given the role of *meaning*: they say what the thing is and settle disagreements. The rest are *readings*.
5. A project can have more than one meaning. Too few, and the readings end up deciding. Too many, and they contradict each other.

**How meaning is made and kept**

6. Meaning is found by computing on readings, and a written meaning lets more be computed. It is a loop, not a sequence.
7. Whoever works a meaning out in detail adds to it, and nobody has agreed to what was added.
8. Everything drifts. The work is noticing it cheaply, not preventing it.

**What agents change**

9. With agents the meaning has to be written down. Written is not yet shared.
10. With an agent a reading is cheap to make. The skill is choosing which, and what lasts is being able to make it again.

## What an artifact is

Two ideas about a single artifact: what it stands for, and what it is good for.

### a-sign-not-the-thing

**An artifact is a sign for the thing, never the thing.**

The image is Bergson's. Every symbolic account of a thing is a view of it from somewhere, and views are not pieces: no number of them adds up to the thing. So completeness is not the aim of an artifact.

Bergson says this about knowing what a thing is, and he allows that symbols serve practical ends well. In a product, the part his point applies to is what the thing is like to use and what is wanted of it. That part is never fully captured. For the rest, symbols do well enough.

What an artifact leaves out is part of its value. A subway map leaves out distances and streets, and that is why a route can be read off it at a glance. What it leaves out also limits what may be concluded from it: nobody should judge a walk between two stations from the map.

Leaving something out is different from getting it wrong. An artifact is right when what it does keep has the same structure as the thing. A subway map that draws a station on the wrong line is not sparse. It is wrong.

### an-artifact-makes-some-computations-cheap

**An artifact makes some computations cheap, for a reader who has learned to use it. Choosing an artifact is choosing which.**

2,310 and 2 × 3 × 5 × 7 × 11 hold the same information. One answers "is it more than 2,000?" at a glance; the other answers "is it divisible by seven?". The distinction is Simon's, worked out by Larkin and Simon: two representations can hold the same information and still differ in what is easy to work out from them.

So an artifact can be worth making with no new information in it. A chart drawn entirely from the code earns its place if it makes something easy to see that was hard to see in the code.

*Computation* is meant more widely here than in that work. Checking is one computation. So are perceiving that a transition is awkward, feeling whether an animation is right, searching for a counterexample, executing, and noticing that the wrong problem is being solved.

Cheapness is not a property of the artifact alone. It belongs to a use: an artifact, a reader and a question together. A diagram helps only someone who has learned to read that kind of diagram, and only when what it makes easy to see is what they need to see.

Three questions can be asked of any artifact.

| Question | What the answer depends on |
|---|---|
| What can it tell apart? | Two states that look the same in an artifact cannot be distinguished by anything computed from it. |
| What does it cost to use? | The same information can be cheap in one form and expensive in another, and the cost depends on who is computing. |
| Does it say what matters? | Showing more does not say which differences matter or what should happen. That has to be stated. |

The three answers are separate: knowing one does not give the others. A full execution trace tells apart more than a statechart does, and it is far worse for finding a dead end. They are linked in one direction, though. An artifact cannot make cheap what it cannot tell apart at all. And leaving things out, which reduces what it can tell apart, is the usual way to make a search cheap.

## How parties work through artifacts

Three ideas about artifacts shared between parties: why they are shared, which of them settle disagreements, and how many of those a project should have.

### parties-meet-in-artifacts

**Parties differ in what they compute cheaply, so they meet in artifacts they share.**

A *context* is what a party brings: intent, experience, and the computations it does cheaply. A person can feel whether a design is right. An agent can read a whole codebase in one pass. A model checker can search every state of a small model. These abilities are learned and tied to a notation. They are not fixed by the kind of party.

So an artifact is chosen for whoever will compute on it, and putting a problem into a different artifact can hand it to a different party. A rule written as a table can be checked by a person reading it. The same rule written as a type can be checked by a compiler.

*Common ground* is what the parties each take to be shared. A shared artifact is the basis for it: something both can point to. It is not the common ground itself, because two parties who have read the same text have not necessarily understood the same thing.

Common ground is local. It belongs to the parties who share an artifact, for the purpose they share it. A project has many such pairings, and they can form a chain. A person and an agent share a prototype. That agent and a second agent share a detailed specification. The second agent and a model checker share a formal model. What the checker finds comes back to the person as a failing case replayed in the product. Nothing has to be shared by all of them. The person may never read the specification or the formal model and can still judge the replay. So each pairing needs its own shared artifact, and what the person has to judge has to reach them in a form they can judge.

A shared artifact usually says less than either party needs, and each builds a stricter version of their own from it. A user story is an example. The product owner writes it in terms of intent, the engineer works out an implementation from it, and the story itself commits to less than either of them has in mind. So working together does not depend on the parties agreeing about everything.

A *ceremony* is how an artifact moves between contexts, and how each side gets evidence that the other understood it well enough for the purpose. Sprint planning is one. A turn of conversation with an agent is another.

### meaning-and-readings

**Some shared artifacts are given the role of *meaning*: they say what the thing is and settle disagreements. The rest are *readings*.**

A meaning answers the third question above, "does it say what matters?". It says what the thing is, which differences matter and what should happen. It is the simplest statement that does this, it says what the thing does without saying how it is built, and when two readings disagree it settles which is wrong. A reading is any other artifact: a labelled diagram, a spec, a test, a prototype, the code.

Readings relate to the meaning in one of two ways. Some are derived from it and show part of it: a diagram, a table of cases, a panel of controls. Others are the thing the meaning describes, or records of that thing, and they carry more detail than the meaning does: the code, a trace, the running program. The difference matters when checking for drift ([drift-is-the-game](#drift-is-the-game)). A reading can also be derived from the meaning and say more than it does, as a specification worked out from a requirement does. What it adds is taken up in [elaboration-adds-meaning](#elaboration-adds-meaning).

The idea comes from Conal Elliott's denotational design. In his method the meaning has to be a mathematical object. Whether two values are the same is defined through it, and laws follow from it. This model uses the word more widely than he does. It also calls a list of invariants or a paragraph of prose a meaning, when that statement plays the same role in a project.

**Being a meaning is a role, and the role is held only while it is used.** Projects assign it in plain words: "specs are canonical"; "where the two disagree, the RFC is right and this file is stale". But assigning it is not enough. A document called the specification that nobody consults when two things disagree is not the meaning. Whatever they do consult is. The role also does not depend on who reads the artifact. A detailed specification that only agents read can be the meaning for the part of the system it describes.

**How much a meaning can do depends on how precisely it is stated.**

- Mathematics with laws defines sameness for every case.
- Invariants with tests name particular things that must hold. They say nothing about the rest, so the code decides it. mpc-stumbler's meaning is a list of this kind: "Stumble at 0 plays exactly the unstumbled groove".
- Prose gives a place to argue from. A useful test for a meaning written in prose: could someone act correctly from it without reading the code?

A loosely stated meaning settles a question only once someone has interpreted it. An agent interprets it again in every session, and may interpret it differently each time. So precision matters more with agents than it did between people. Other shared artifacts can say less than either party needs. The meaning is the one that cannot, because disagreements are taken to it.

### few-meanings-or-many

**A project can have more than one meaning. Too few, and the readings end up deciding. Too many, and they contradict each other.**

Take the total shown at an online checkout. The catalogue says what each item costs. A pricing policy says which discounts apply. The tax rules say what must be added. The customer says whether the total is what they expected. No single artifact is authoritative for all four.

- **Too few.** One statement is written in one notation, and every notation has limits. A statechart cannot say how a gesture should feel, and prose cannot be searched for dead ends. Whatever the one meaning cannot say, the readings end up deciding, and nothing checks them.
- **Too many.** Several meanings describe the thing better between them. But meaning spread over many artifacts is easy to overlook, and two meanings can contradict each other with nothing above them to settle it. An agent meets this first, because it knows only the meanings it was pointed at.

What keeps several workable:

- **Each meaning says what it is authoritative for.** The aim is that any one question has one place that settles it.
- **Overlaps are found, not planned.** That aim cannot be fully arranged in advance. Two meanings overlap wherever what one says limits what the other can say, and this is rarely visible until they give different answers to the same question. So what is needed is a habit for that moment: write down how the two relate.
- **There are several ways two meanings can relate.** One wins. The two are reconciled. One is translated into the other's terms. They are declared unconnected. Or the disagreement is left open on purpose, with a note of what to do on meeting it. A disagreement between two meanings is information about what is wanted, and settling it by rule too early throws that away.
- **A short index** says which meaning answers what. It has to be small enough to read at the start of every session.
- **An artifact that is authoritative for nothing is a reading**, however useful it is.

The nearest existing practices are domain-driven design's context map and the ViewPoints work on living with inconsistency. Both rely on people who remember, and who restore consistency by talking to each other. Here the written statements of authority and the index have to do that job.

## How meaning is made and kept

Three ideas about meaning over time: how it is found, how it grows when it is worked out in detail, and how it comes apart from the thing.

### finding-and-using-meaning

**Meaning is found by computing on readings, and a written meaning lets more be computed. It is a loop, not a sequence.**

The loop goes like this. Make a reading, with some expectation of what it will show. Look at it. Notice where it differs from the expectation. Write what that shows into the meaning. Then derive new readings from the meaning and check them against it. The expectation matters: without one there is nothing to be surprised by. Five forms the loop has taken:

- **Rough readings, to find a language.** synesthetica found its visual language by climbing from Unicode to SVG to Canvas to WebGL. The low fidelity was deliberate. A rough reading cannot be judged on its surface, so attention stays on what it says.
- **A second pass.** generative-morphology's first design was written without an algebra. Working through that design showed what the algebra should be, and the design was then redone from it. The first design was the reading.
- **A reading that shows what to ask.** In one project a model checker found several violations of stated promises, but a state with no way out was seen on a chart drawn from the same model. Nobody had thought to ask the checker about it. The chart led to a new promise, and the model gained a check.
- **A reading to play with.** A jig is a panel in the browser for dialling in values by feel. It is for finding out what is wanted, including the part that will never go into words (werkin-afw).
- **A reading that separates interpretations.** A requirement can often be taken more than one way. "Sorted by date" can mean newest first or oldest first, and the date an item was made or the date it last changed. A reading can be built to show a case where the interpretations give different results, such as the same five items in each order. The person then says which they meant, and sometimes that is the first time they have had to decide. This is the question of two cases from [the-first-conversation](#the-first-conversation), used to ask and not only to test.

A reading can also change what is wanted, not only reveal it. The thing is partly made through its readings, so "found" is partly "invented". That raises a question: if what is wanted moves, what is the change judged against? The answer is that what a person values changes far more slowly than what they want from one piece of work. The slower thing is what lets them judge the faster one.

At any moment a project holds meaning in three states: written down and computed from, being found through readings, and not yet noticed. Working with agents means moving between these many times an hour. The practice of stating the meaning before choosing a representation ([meaning-before-representation](practices.md#meaning-before-representation)) applies to the part that is already written down. It is not a rule about the order of a whole project.

### elaboration-adds-meaning

**Whoever works a meaning out in detail adds to it, and nobody has agreed to what was added.**

A requirement is always shorter than what is built from it. "Customers can cancel an order" says nothing about an order that has already shipped, about the refund, or about a cancellation that arrives while the payment is still being taken. Whoever turns that sentence into a specification, and the specification into code, has to decide each of those. This is *elaboration*: working a meaning out in more detail than it was given in. It cannot be done without adding, because the detail has to come from somewhere.

What gets added is of three kinds. Some of it is free choice that nobody will care about. Some of it is a decision about the product: that a shipped order cannot be cancelled is not a technical detail. And some of it shows that the requirement cannot be met as written. From the inside the three look alike. Telling them apart needs the knowledge of what is wanted, and that is exactly what the requirement left out.

The result can agree with itself all the way down. The specification follows from the requirement as it was understood, the code follows the specification, and the tests pass. Nothing disagrees with anything, and it is still not what was wanted. Checking the readings against the meaning does not find this, because what was added is now part of the meaning they are checked against.

This is not new. A developer working from a ticket does the same, and the questions they bring back are the additions being put up for agreement as they arise. Two things make it sharper with an agent. An agent can finish a whole elaboration without stopping, so far more is added between one look and the next. And where agents hand work to each other, every step is another elaboration, so what was added piles up along the chain ([parties-meet-in-artifacts](#parties-meet-in-artifacts)).

It is not the same as drift, which is artifacts moving apart over time ([drift-is-the-game](#drift-is-the-game)). Drift has to be noticed afterwards. Elaboration happens at a known moment: each time a short statement becomes a longer one. So that is when to look.

Four things follow from this.

- **What was added has to reach the person, in a form they can judge.** Not the whole specification. What it assumed, what it decided, which guarantee it changed and what it left open.
- **The whole elaboration is too large to be the evidence.** A reading shown back and accepted is how a written meaning comes to be shared ([the-meaning-has-to-be-written-down](#the-meaning-has-to-be-written-down)). An elaboration is such a reading, but nobody can judge twenty pages against one sentence. What can be judged is the difference between them.
- **The one who added it cannot be relied on to say which additions matter.** A list of "the important decisions" leaves out whatever its author took for detail. So the choice is between listing everything the requirement did not settle, which costs the person attention, and finding the additions some other way.
- **A reading that separates interpretations is the other way** ([finding-and-using-meaning](#finding-and-using-meaning)). A shipped order being cancelled under each of two rules puts the addition in front of the person as something they can watch and choose between.

How well an agent can report what it added is not known (werkin-dkf). What form this check should take, and how much of it a person can bear, is open (werkin-8xi).

### drift-is-the-game

**Everything drifts. The work is noticing it cheaply, not preventing it.**

Drift is artifacts moving apart from the thing and from each other. It is the default state: the lived thing keeps moving and the symbols stay still. Noticing drift is a computation like any other. So it needs an artifact that makes it cheap, and something that prompts it.

Drift has two directions, and each is noticed by a different party.

- **Intent against meaning.** Does the meaning still say what is wanted? Only a person can tell, through readings made for perception: a chart, a prototype, a jig, the running program.
- **Meaning against readings.** Does each reading say what the meaning says? Machines check this where the form of the reading allows: types, static analysis, property tests.

Either side can be wrong. The meaning settles a disagreement between two readings. It does not settle a disagreement between itself and what is wanted. When a reading shows that the meaning is out of date, the meaning is changed on purpose and the readings then follow it again. A reading never overrules the meaning silently.

Three things follow for checking.

**A test for a reading derived from the meaning.**

- **A reading should not show a difference the meaning does not make.** Suppose the meaning says two baskets holding the same items are the same basket, and a summary page shows them differently because it lists items in the order they were added. Either the page has drifted, or the order matters and the meaning should say so. Both are worth finding out. This matters most for a reading that a person judges by feel: if it can show something the meaning does not decide, what they feel about it tells them nothing about the meaning.
- **That test has two limits.** It applies only to readings derived from the meaning. The code and a trace always carry more detail than the meaning does, and that is not drift. And passing it is not enough on its own, since a blank page shows no differences at all. How to compare two readings with each other is open (werkin-a1n).

**What a check costs, and what prompts it.**

- **The cost of a check belongs to the meaning and the reading together.** The meaning says what there is to check, and the form of the reading sets what checking costs. So choosing a form for a reading is partly choosing how cheaply it can be checked. generative-morphology keeps its structures as plain data because data "can be compared, generated by fast-check, and shown in an inspector".
- **A check needs a trigger as well as a low cost.** Machine checks last because something runs them on every change. A person's check lapses unless something puts it in front of them, in a place where they already work.

**What makes a check count as evidence.**

- **A check written from the thing it checks agrees with it by construction.** Behaviour-driven development is the cautionary case. Its scenarios were meant to record a conversation held before the code was written. Many teams kept the scenarios, dropped the conversation and wrote the scenarios after the code. An agent that writes the meaning, the code and the tests in one turn does the same thing. When they agree, that is one author agreeing with itself. Such a check is still worth having for one thing: it shows when behaviour changes from one version to the next. It says nothing about whether the behaviour is what the meaning says.
- **Readings that share a source of error count once.** Ten checks built on one wrong definition of success are one check. Two readings from separate sources that agree are evidence. When they disagree, they do not say which of them is wrong. That takes a third reading, or the meaning.
- **Independence can come from the person looking.** This is the way out when everything was made from one source. A chart generated from the code agrees with the code, but the person looking at it brings their own expectation, and the chart can contradict that.
- **The chain of checks stops somewhere.** A check is itself a reading that could be wrong, so it could be checked too. This stops in one of three places: at a reference reading shaped so much like the meaning that checking it is trivial, at agreement between readings made by separate routes, or at a person looking.

## What agents change

Two ideas about what is different with an agent. An agent starts each session with only what is written, and it makes a reading in a turn.

### the-meaning-has-to-be-written-down

**With agents the meaning has to be written down. Written is not yet shared.**

Between people the meaning could stay in heads, for as long as the same people stayed. Naur described this arrangement and how it fails. The theory of a program lives in the people who built it, and in his cases newcomers who were handed full documentation still got it wrong. He concluded that the theory cannot be written down. This model accepts his description and not his conclusion, because with agents there is no alternative. An agent is that newcomer in every session, so whatever can be written has to be.

Writing a meaning down does not transfer an understanding. Nobody receives an understanding from a text. Each reader builds their own from it. What a more precise text does is make those understandings come out closer together, whether they belong to different readers or to one agent in different sessions. That is the whole of what writing achieves, and it is enough to be worth doing.

A written meaning also does not carry everything. It says what the thing is. It does not say why each part of the code is as it is. Where that remainder is kept is open (werkin-gus).

A written meaning is not yet a shared one. It is shared when there is evidence that it was understood. The evidence is a reading derived from it and shown back, which the person can accept or reject. Between people that evidence came cheaply, as a by-product of working side by side. With an agent it has to be asked for. What form the asking should take, and how often, is open (werkin-ynj).

Writing it down is also not the same as knowing it first. A meaning is still found gradually ([finding-and-using-meaning](#finding-and-using-meaning)). What changes is that it cannot stay unwritten while it is being found. Each piece is written down when it is found, rough and provisional if need be, and revised as the understanding moves.

### choosing-the-reading

**With an agent a reading is cheap to make. The skill is choosing which, and what lasts is being able to make it again.**

Between people a reading was costly. Someone had to draw the diagram, keep the specification current and remember what went stale when the code changed. So few readings were made, and the ones that were made were kept. An agent makes one in a turn. A reading can now be made for the question being asked at this moment, for whoever has to answer it, looked at for thirty seconds and thrown away. Two things follow.

- **Choosing the reading is the skill.** Making it is no longer the hard part. The hard part is seeing which reading would make the present question easy, and for which party: a chart for the person who has to judge, a table of cases for the agent that has to build, a small model for the checker that has to search. Choosing an artifact was always choosing which computations to make cheap ([an-artifact-makes-some-computations-cheap](#an-artifact-makes-some-computations-cheap)). It used to be done a few times a project and is now done many times a day. The questions to ask each time are the five in [the-first-conversation](#the-first-conversation).
- **What lasts is the ability to make a reading again**, not the reading itself: stable ids that let readings refer to the same things, deterministic replay, structured data, reusable generators, recorded examples. Each of these makes the next reading cheaper to make. Whether to keep a particular artifact then depends on how stable the knowledge in it is and what it would cost to recover, not on its medium. A spec can hold yesterday's misunderstanding as firmly as code can.

## In use

### the-first-conversation

**A project's first conversation is about which computations it needs to be cheap, and for whom, because the answer shapes what is built.**

Three questions have come up in every project so far, and a project needs an answer to each. Together the answers are its *checking strategy*. The answers listed are the ones used so far, not a complete set. What decides between them, and whether there are more than three questions, is open (werkin-sh2).

1. **How will the meaning be found?** An answer names the readings the project will use to find it.
   - *Rough readings raised in steps*, when the work is design-led and the words for it do not exist yet (synesthetica).
   - *A design pass, then a second pass that states it formally*, when the structure is only visible after a first attempt (generative-morphology).
   - *Written down at the start*, when the domain already supplies it.
2. **How will a machine check readings against the meaning?** An answer names the form the meaning and the readings will take so that a machine can compare them.
   - *An algebra with laws*, tested by property tests. This is the strongest.
   - *Invariants*, each with a test beside it.
   - *Types and lint rules* that enforce structure.
3. **How will a person check the meaning against what they want, and what will prompt them to?** An answer names what the person will look at or play with, and when.
   - *The running program.* This is the simplest reading: use it and see whether it does what was wanted. It is enough when that can be judged by using it once.
   - *Before-and-after captures*, such as screenshots, when the question is what a change did.
   - *A jig*, when the result depends on values that have to be dialled in by feel. The person then needs the controls in front of them, not a rebuild for every guess.
   - *Recorded input, replayed*, when the thing responds to live input. A person cannot play it and adjust it at the same time.
   - The prompt is usually a rule about when a change counts as done: someone has looked at it or listened to it.

Several practices that are costly to add later are preconditions of an answer, not independent choices. Replay needs determinism. Laws need a written meaning. Pointing at a structure needs stable ids. Checking against a meaning that refers to the past needs the past recorded. So the early practices follow from this conversation.

The same conversation recurs at every size of work, as five questions. What can I not see? What artifact would make it obvious, and to whom? What does that artifact leave out? How will I know when it disagrees with the thing or with another artifact? Should it be kept, regenerated or thrown away? The first has a sharper form: which two cases would look the same to whoever acts next, and should they be treated differently?
