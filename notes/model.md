# The model

A model of how parties who think differently, people or agents, work on the same thing. It is one current statement, rewritten in place when the thinking changes. Changes are reviewed in pull requests and git keeps the history.

Each idea has a slug heading, which is how the other notes link to it. Terms are in [GLOSSARY.md](../GLOSSARY.md). What each reference says, and where the model departs from it, is in [prior-art.md](prior-art.md). A question that is still open cites the bd issue that tracks it. The starting material is in [sources/](../sources/).

## The intent

Two parties who think differently cannot hand each other what is in their heads. They work through artifacts both can read, and each builds an understanding from them. Between people who stayed on the same work, much of what the work meant could stay in heads. With agents it cannot: an agent starts each session with only what is written, and it produces faster than a person can read.

The person is still the one who knows what is wanted. So the work is to write down enough that an agent's understanding lands close each time, and to make a misfit cheap for the person to catch. The model is a set of ideas describing what is going on at any moment in that work, not a procedure. In eight lines:

1. An artifact is a sign for the thing, never the thing.
2. An artifact makes some computations cheap, for a reader who has learned to use it.
3. Parties differ in what they compute cheaply, so they work through artifacts they share.
4. Some shared artifacts are given the role of meaning: they say what the thing is and settle disagreements. The rest are readings.
5. A written meaning is not yet a shared one. A reading shown back is the evidence that it was understood.
6. Meaning is found by computing on readings, and once written down it lets more be computed.
7. All of it drifts, and noticing drift is one more computation.
8. Whether an artifact is enough depends on the decision it is for: who acts, what they can see when they act, and what may happen next.

## The ideas

### a-sign-not-the-thing

**An artifact is a sign for the thing. It is not the thing and will not become it.**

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

The three answers are separate: knowing one does not give the others. A full execution trace tells apart more than a statechart does, and it is far worse for finding a dead end. They are linked in one direction, though. An artifact cannot make cheap what it cannot tell apart at all. And leaving things out, which reduces what it can tell apart, is the usual way to make a search cheap. The exact version is in [RFC 002](../rfcs/rfc_002_what_an_artifact_can_tell_apart.md).

### contexts-artifact-ceremony

**Parties differ in what they can compute cheaply, so they work through artifacts they share.**

A *context* is what a party brings: intent, experience, and the computations it does cheaply. A person can feel whether a design is right. An agent can read a whole codebase in one pass. A model checker can search every state of a small model. These abilities are learned and tied to a notation. They are not fixed by the kind of party.

So an artifact is chosen for whoever will compute on it, and putting a problem into a different artifact can hand it to a different party. A rule written as a table can be checked by a person reading it. The same rule written as a type can be checked by a compiler.

*Common ground* is what the parties each take to be shared. A shared artifact is the basis for it: something both can point to. It is not the common ground itself, because two parties who have read the same text have not necessarily understood the same thing.

A shared artifact usually says less than either party needs, and each builds a stricter version of their own from it. A user story is an example. The product owner writes it in terms of intent, the engineer works out an implementation from it, and the story itself commits to less than either of them has in mind.

A *ceremony* is how an artifact moves between contexts, and how each side gets evidence that the other understood it well enough for the purpose. Sprint planning is one. A turn of conversation with an agent is another.

### meaning-and-readings

**Some shared artifacts are given the role of *meaning*. The rest are *readings*.**

A meaning answers the third question above, "does it say what matters?". It says what the thing is, which differences matter and what should happen. It is the simplest statement that does this, it says what the thing does without saying how it is built, and when two readings disagree it settles which is wrong. A reading is any other artifact: a labelled diagram, a spec, a test, a prototype, the code.

Readings relate to the meaning in one of two ways. Some are derived from it and show part of it: a diagram, a table of cases, a panel of controls. Others are the thing the meaning describes, or records of that thing, and they carry more detail than the meaning does: the code, a trace, the running program. The difference matters when checking for drift ([drift-is-the-game](#drift-is-the-game)).

The idea comes from Conal Elliott's denotational design, as used in generative-morphology (its RFC 001 and principle 7). In Elliott's method the meaning has to be a mathematical object. Whether two values are the same is defined through it, and laws follow from it. This model uses the word more widely than he does. It also calls a list of invariants or a paragraph of prose a meaning, when that statement plays the same role in a project.

**Being a meaning is a role, and the role is held only while it is used.** Projects assign it in plain words: "specs are canonical"; "where the two disagree, the RFC is right and this file is stale". But assigning it is not enough. A document called the specification that nobody consults when two things disagree is not the meaning. Whatever they do consult is.

**How much a meaning can do depends on how precisely it is stated.**

- Mathematics with laws defines sameness for every case.
- Invariants with tests name particular things that must hold. They say nothing about the rest, so the code decides it. mpc-stumbler's meaning is a list of this kind: "Stumble at 0 plays exactly the unstumbled groove".
- Prose gives a place to argue from. A useful test for a meaning written in prose: could someone act correctly from it without reading the code?

A loosely stated meaning settles a question only once someone has interpreted it. An agent interprets it again in every session, and may interpret it differently each time. So precision matters more with agents than it did between people. Other shared artifacts can say less than either party needs. The meaning is the one that cannot, because disagreements are taken to it.

### few-meanings-or-many

**A project can have more than one meaning. How many is a trade-off.**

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

### the-meaning-has-to-be-written-down

**With agents the meaning has to be written down. Writing it down does not yet share it.**

Between people the meaning could stay in heads, for as long as the same people stayed. Naur described this arrangement and how it fails. The theory of a program lives in the people who built it, and in his cases newcomers who were handed full documentation still got it wrong. He concluded that the theory cannot be written down. This model accepts his description and not his conclusion, because with agents there is no alternative. An agent is that newcomer in every session, so whatever can be written has to be.

Writing a meaning down does not transfer an understanding. Nobody receives an understanding from a text. Each reader builds their own from it. What a more precise text does is make those understandings come out closer together, whether they belong to different readers or to one agent in different sessions. That is the whole of what writing achieves, and it is enough to be worth doing.

A written meaning also does not carry everything. It says what the thing is. It does not say why each part of the code is as it is. Where that remainder is kept is open (werkin-gus).

A written meaning is not yet a shared one. It is shared when there is evidence that it was understood. The evidence is a reading derived from it and shown back, which the person can accept or reject. Between people that evidence came cheaply, as a by-product of working side by side. With an agent it has to be asked for.

Writing it down is also not the same as knowing it first. A meaning is still found gradually ([finding-and-using-meaning](#finding-and-using-meaning)). What changes is that it cannot stay unwritten while it is being found. Each piece is written down when it is found, rough and provisional if need be, and revised as the understanding moves.

### finding-and-using-meaning

**Meaning is found by computing on readings, and a written meaning lets more be computed. The two run together.**

The loop goes like this. Make a reading, with some expectation of what it will show. Look at it. Notice where it differs from the expectation. Write what that shows into the meaning. Then derive new readings from the meaning and check them against it. The expectation matters: without one there is nothing to be surprised by. Four forms the loop has taken:

- **Rough readings, to find a language.** synesthetica found its visual language by climbing from Unicode to SVG to Canvas to WebGL. The low fidelity was deliberate. A rough reading cannot be judged on its surface, so attention stays on what it says.
- **A second pass.** generative-morphology's first design was written without an algebra. Working through that design showed what the algebra should be, and the design was then redone from it. The first design was the reading.
- **A reading that shows what to ask.** In one project a model checker found several violations of stated promises, but a state with no way out was seen on a chart drawn from the same model. Nobody had thought to ask the checker about it. The chart led to a new promise, and the model gained a check.
- **A reading to play with.** A jig is a panel in the browser for dialling in values by feel. It is for finding out what is wanted, including the part that will never go into words ([RFC 001](../rfcs/rfc_001_what_makes_a_good_jig.md), werkin-afw).

A reading can also change what is wanted, not only reveal it. The thing is partly made through its readings, so "found" is partly "invented". That raises a question: if what is wanted moves, what is the change judged against? The answer is that what a person values changes far more slowly than what they want from one piece of work. The slower thing is what lets them judge the faster one.

At any moment a project holds meaning in three states: written down and computed from, being found through readings, and not yet noticed. Working with agents means moving between these many times an hour. generative-morphology's principle "Meaning before representation" applies to the part that is already written down. It is not a rule about the order of a whole project.

### drift-is-the-game

**Artifacts move apart from the thing and from each other. The work is noticing it cheaply, not preventing it.**

Drift is the default state: the lived thing keeps moving and the symbols stay still. Noticing drift is a computation like any other. So it needs an artifact that makes it cheap, and something that prompts it.

Drift has two directions, and each is noticed by a different party.

- **Intent against meaning.** Does the meaning still say what is wanted? Only a person can tell, through readings made for perception: a chart, a prototype, a jig, the running program.
- **Meaning against readings.** Does each reading say what the meaning says? Machines check this where the form of the reading allows: types, static analysis, property tests.

What follows:

- **Either side can be wrong.** The meaning settles a disagreement between two readings. It does not settle a disagreement between itself and what is wanted. When a reading shows that the meaning is out of date, the meaning is changed on purpose and the readings then follow it again. A reading never overrules the meaning silently.
- **A reading should not show a difference the meaning does not make.** Suppose the meaning says two baskets holding the same items are the same basket, and a summary page shows them differently because it lists items in the order they were added. Either the page has drifted, or the order matters and the meaning should say so. Both are worth finding out. This matters most for a reading that a person judges by feel: if it can show something the meaning does not decide, what they feel about it tells them nothing about the meaning.
- **That test has two limits.** It applies only to readings derived from the meaning. The code and a trace always carry more detail than the meaning does, and that is not drift. And passing it is not enough on its own, since a blank page shows no differences at all. The exact version is in [RFC 002](../rfcs/rfc_002_what_an_artifact_can_tell_apart.md). How to compare two readings with each other is open (werkin-a1n).
- **The cost of a check belongs to the meaning and the reading together.** The meaning says what there is to check, and the form of the reading sets what checking costs. So choosing a form for a reading is partly choosing how cheaply it can be checked. generative-morphology keeps its structures as plain data because data "can be compared, generated by fast-check, and shown in an inspector".
- **A check needs a trigger as well as a low cost.** Machine checks last because something runs them on every change. A person's check lapses unless something puts it in front of them, in a place where they already work.
- **A check written from the thing it checks agrees with it by construction.** Behaviour-driven development is the cautionary case. Its scenarios were meant to record a conversation held before the code was written. Many teams kept the scenarios, dropped the conversation and wrote the scenarios after the code. An agent that writes the meaning, the code and the tests in one turn does the same thing. When they agree, that is one author agreeing with itself. Such a check is still worth having for one thing: it shows when behaviour changes from one version to the next. It says nothing about whether the behaviour is what the meaning says.
- **Independence can come from the person looking.** This is the way out of the previous point. A chart generated from the code agrees with the code, but the person looking at it brings their own expectation, and the chart can contradict that.
- **Readings that share a source of error count once.** Ten checks built on one wrong definition of success are one check. Two readings from separate sources that agree are evidence. When they disagree, they do not say which of them is wrong. That takes a third reading, or the meaning.
- **The chain of checks stops somewhere.** A check is itself a reading that could be wrong, so it could be checked too. This stops in one of three places: at a reference reading shaped so much like the meaning that checking it is trivial, at agreement between readings made by separate routes, or at a person looking.

### enough-for-a-decision

**Whether an artifact is enough depends on the decision it is for: who acts, what they can see when they act, and what may happen next.**

"Is this enough context?" has no answer in general. It has one for a particular decision. Whoever acts cannot treat two cases differently if the two look the same to them. So what they can see is enough when, in every group of cases they cannot tell apart, there is one action that is acceptable for all of them.

Take someone on a support desk who has to tell a customer whether an order went through. Their screen shows whether the customer pressed "pay". It does not show whether the bank confirmed the payment. An order that was confirmed and one that is still waiting look the same on that screen. If "yes, it went through" is an acceptable answer for both, the screen is enough. If it is acceptable only for the confirmed order, the screen is not enough, however much else it shows.

This gives a test that can be carried out. **To find out whether a reading is enough, try to build two cases that it shows alike and that call for different treatment.** If no such pair can be built, the reading is enough for that decision. If one can, the pair is worth more than the verdict. Shown to the person who owns the decision, it asks them something they can answer: should these two be treated differently? Often nobody had decided, and the pair is how the question was found.

Three things follow.

- **More writing does not always help.** A brief can only say what was known when it was written. Suppose two cases were the same at that time, look the same to the reader when it acts, and need different treatment. Then no brief separates them. What helps is something the reader can observe when it acts, or a change in what is asked of it. So when an agent gets something wrong there are two different things to ask. Was something left out of the brief? Or did the cases only come apart later?
- **What to keep depends on what will be asked later.** A summary can be right about now and still lose what a later question needs. Take an alarm that sounds when two of the last three requests failed. Two histories with one failure each look the same now. One more failure sets off the alarm in one and not in the other, depending on whether the earlier failure was the oldest request or the newest. So a handoff, a summary of a session or a kept record has to say what it is for. If nobody has said which later questions it must answer, nothing can safely be dropped from it.
- **Leaving a distinction to someone else is a trade.** Nobody on a project can tell everything apart, and nobody needs to. A party can leave a distinction to another party, or to an artifact, when three things hold: it knows the distinction exists and where it is held, someone is responsible for it, and it can be reached in time. What is given up is the chance of noticing an error in it. People on a team catch each other's errors because each knows more than their own job. An agent holds nothing between sessions, so for an agent the question is the reverse: what has to be put in front of it again each time.

All of this starts after someone has said what each case calls for. It describes using a meaning, not finding one. Where the meaning is still being found the test still helps, because a pair of cases that nobody knows how to treat is a reading that shows what to ask ([finding-and-using-meaning](#finding-and-using-meaning)).

The exact version, and what was read for it, is in [RFC 003](../rfcs/rfc_003_who_needs_which_distinction.md). That RFC also records a larger proposal that this idea does not take up: that engineering as a whole is the design of a system of distributed cognition.

### agents-change-the-ceremony

**With an agent the parts are the same as between people. What changes is who pays.**

Between people, the mindsets a problem needs (design, review, specialist views) are split across heads. So the work is arranged in a sequence, and someone orchestrates the sequence. An agent holds more of those mindsets at once, so less of the work has to be arranged that way. Reviews and specialist passes still happen, mostly inside the agent's turn.

Producing is now close to free, and that saving is on the agent's side. Reading and understanding are not free, and that cost is on the person's side, where there is now more to read. The person's attention is what the arrangement runs on. It is also where a check gets skipped.

Because producing is cheap, a reading can be made for the question being asked now, looked at for thirty seconds and thrown away. Three things follow.

- **The durable investment is often the ability to produce a reading again**, not the reading itself: stable ids that let readings refer to the same things, deterministic replay, structured data, reusable generators, recorded examples. Producing a reading again can mean two things. The new one supports the same decisions as the old, or it comes out identical to the old. The second costs more, and it is needed only when someone will compare the two.
- **Whether to keep an artifact depends on how stable the knowledge in it is** and what it would cost to recover, not on its medium. A spec can hold yesterday's misunderstanding as firmly as code can.
- **Choosing the reading is now the skill, because making it is cheap.** The measure for the choice is the person's attention. A reading is worth making when it saves the person more attention than it costs them to read.

Two parts of this are not worked out.

- **What supplies the check that intent is still shared** (werkin-ynj). Ceremonies between people were slow partly because they aimed at agreement, and it is tempting to say that consensus is what agents take away. But cooperation between unlike parties does not depend on consensus, and losing slow consensus-making is partly a gain. What working side by side did supply was a cheap, continuous check that intent was still shared. With an agent that check has to be asked for. What form it should take, and how often, is open.
- **The two readers are not alike** (werkin-gus). For a person an artifact supplements what they already know. For an agent it more or less is the context, rebuilt each time. An agent can check a reading against a written meaning. It cannot check the meaning against what is wanted.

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

The same conversation recurs at every size of work, as five questions. What can I not see? What artifact would make it obvious, and to whom? What does that artifact leave out? How will I know when it disagrees with the thing or with another artifact? Should it be kept, regenerated or thrown away? The first of these has a sharper form in [enough-for-a-decision](#enough-for-a-decision): which two cases would look the same to whoever acts next?

## Prior art

Every reference has been read. [prior-art.md](prior-art.md) records what each one says, how it was read, and where the model departs from it, with a table by idea at the top.

## Open threads

`bd ready` is the current list. As of this revision: what makes a good jig (werkin-afw, RFC 001); the formal account (werkin-lde, RFC 002) and equality across readings (werkin-a1n); who needs which distinction (werkin-47r, RFC 003); what remains of the first conversation (werkin-sh2); the check that intent is still shared (werkin-ynj); the two readers (werkin-gus); whether the model selects practices (werkin-l7u).
