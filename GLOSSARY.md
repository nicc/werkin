# Glossary

Terms as we use them in this project. Alphabetical. A new term is added here in the same pull request that first relies on it.

```
**term** — definition, in our usage. (Distinguish from a related term if the two could be confused.)
```

## Words to keep apart

**Artifact**, **meaning** and **reading**. An artifact is anything more than one context can read. A meaning is an artifact given the role of saying what the thing is. A reading is any other artifact. The lived thing is none of these and is never held by any of them.

**Written** and **shared**. A meaning that has been written down is not yet shared. It is shared when there is evidence that it was understood.

**Computation** and **checking**. Checking is one computation among many.

**Jig** and **reading**. A jig is one example of a reading. It is not a name for readings in general.

**Retired.** *Midpoint*: the first word for the common ground. Never geometric. *Representation*: once a placeholder for the class now called readings. Still fine as an ordinary word, as in "a symbolic representation of the thing".

## Terms

**artifact** — anything more than one context can read and point at. Meanings and readings are all artifacts. Each is a sign for the thing, leaves most of it out, and makes some computations cheap.

**candidate** — a practice worth trying that has not been decided on for new projects. (Distinguish from **rule**.)

**ceremony** — how an artifact is moved between contexts and how each side gets evidence that the other understood it well enough for the purpose. Sprint planning is one; a turn of conversation with an agent is another. Between people that evidence came as a by-product of working side by side; what supplies it with an agent is open (werkin-ynj).

**checker** — whatever notices drift in one direction. Machines check readings against a meaning (types, lint, property tests). Only a person can check a meaning against what is wanted, through readings made for perception.

**checking strategy** — a project's answers to three questions: how the meaning is found, how a machine checks readings against it, and how a person checks it against what they want. Part of the first conversation in a project, because it shapes what is built. See [model.md](notes/model.md#the-first-conversation).

**common ground** — what the parties each take to be shared. A shared artifact is the basis for it, not the common ground itself: reading the same text is not understanding the same thing. It is local to the parties who share an artifact: nothing has to be common to everyone on a project. The notion is Stalnaker's; the account of how it is built up is Clark's.

**computation** — any operation a party performs on an artifact: checking, perceiving, feeling whether something is right, searching, executing, inferring. An artifact makes some computations cheap and others expensive, for a reader who has learned to use it, and parties differ in which they do cheaply. See [model.md](notes/model.md#an-artifact-makes-some-computations-cheap).

**context** — what one party brings to the work: intent, experience, knowledge, and the computations it does cheaply, which are learned and tied to a notation. A person, a role, an agent and a program each have one. (Not Evans's "bounded context", which is the setting that fixes what a term means.)

**cue** — the situation in a project that makes a practice relevant.

**distributed cognition** — thinking done across several people, agents and artifacts, not in one head. It includes working out what is wanted. The model takes it as a way of seeing engineering, not as a method for calculating how to arrange a team.

**drift** — artifacts moving apart from the thing and from each other. The default state, not a failure: the lived thing keeps moving and the symbols stay still. It has two directions, each with its own checker.

**elaboration** — working a meaning out in more detail than it was given in: a requirement into a specification, a specification into code. It always adds, and what it adds is meaning that nobody has agreed to yet.

**jig** — a panel in the browser for dialling in the experience by feel: default settings, distributions, ranges. A reading made for finding out what is wanted. (Matches generative-morphology's glossary: "the dev-time control panel and what it drives".) See [RFC 001](rfcs/rfc_001_what_makes_a_good_jig.md).

**meaning** — an artifact given the role of saying what the thing is: the simplest statement, saying nothing about how the level below it is built, that wins when readings disagree. The role is held only while questions are in fact settled there. From Elliott's denotational design by way of generative-morphology principle 7; Elliott requires mathematics, and using the word for invariants or prose is this model's extension. How much a meaning can do depends on how precisely it is stated. A project can have several, each authoritative for different questions. See [model.md](notes/model.md#meaning-and-readings).

**practice** — an approach from one of the source projects, stated as a rule, with where it was seen. The unit of [notes/practices.md](notes/practices.md). Each is a *rule* or a *candidate*.

**reading** — any shared artifact that is not a meaning: a labelled diagram, a spec, a lint rule, a test, a jig, the code. Chosen for the computations it makes cheap. Some readings are derived from the meaning and show part of it; others, such as the code, are what it is the meaning of and carry more than it does. Readings are how a meaning is found, and a reading shown back is the evidence that a written meaning was understood.

**repository of practices** — the second output: the practices kept in one place, each in its canonical form. The scaffold draws from it, a practice is revised in it after projects have used it, and it can be explored.

**rule** — a practice carried into a new project where its cue applies. It is a rule in the sense the source projects use: a violation must be explicit, intentional and justified. (Distinguish from **candidate**.)

**scaffold** — the first output: what starts a new project with practices drawn from this knowledge base. A discussion with an agent, not a generator or a questionnaire, and not operated from a menu. See [notes/outputs.md](notes/outputs.md).
