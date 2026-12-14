# The two outputs

What the knowledge base is for, and what follows for how it is kept.

## The knowledge is the source

The knowledge is the source. The notes are an implementation of it. Whatever form holds the knowledge (these notes now, perhaps a graph later) is what the outputs are derived from, and no output is maintained beside it as a second copy.

The two outputs are not side by side. The second is the practices themselves, kept so that they can be used and worked on. The first is a use of the second: a conversation that draws practices from it. The model is what connects the two, and the last section says how.

In the model's own terms the notes are a reading. They are the only one at present, so for now they are also where the knowledge is stated.

## 1. Starting a new project (the scaffold)

### The experience

A discussion, like starting any project. The person says what they are trying to achieve, where they are coming at it from, how they are thinking, and "let's adopt these practices". That last part is where the knowledge base comes in, as a dynamic interaction with existing patterns that get refined and reused. It is not a decision tree for which approaches to adopt, and not a questionnaire. The person asks for practices when they need them and works out the fit in discussion.

The scaffold is not operated from a menu. A menu of the practices still exists and is wanted for a different purpose (output 2).

Room to make each project bespoke is part of the requirement, not a concession.

### How practices arrive

- **On request.** The person asks, and the agent finds the practice from the situation described.
- **By cue.** Each practice has a cue. The agent raises a practice when its cue turns up in the conversation, one at a time and with the reason. This covers practices the person has forgotten or would not think to ask for.
- **Early, the ones that are costly to add later.** Some practices are cheap on the first day and expensive afterwards. The agent raises those early.

Cues will need to work on an ongoing basis in every project and not only at the start. The cost of that has not been thought through, and it is too early to do so (werkin-ye7).

The early conversation is about which computations the project needs to be cheap, and its checking strategy in particular ([model.md](model.md#the-first-conversation)). The practices that are costly to add later are mostly preconditions of an answer, so the early list follows from that conversation. Which practice is a precondition of which answer has not been written out (werkin-sh2).

### What follows for the notes

- **The reader is an agent in a conversation.** So a practice has to be findable from a situation ("we keep meaning different things by this word"), not only by its name, and it has to carry enough of the source to be adapted: the rule, where it is written down in a project that uses it, and what was changed when it was last carried over. [practices.md](practices.md) is written to that shape.
- **How an agent in another folder reaches the knowledge base is undecided** (werkin-ye7).

### What the mpc-stumbler copy shows

The scaffold has been applied once already, by hand: mpc-stumbler was set up on 2026-11-15 from generative-morphology, and its CLAUDE.md says so. Comparing the two is the best evidence there is for what carries over and what does not.

| What happened | Examples |
|---|---|
| Carried over unchanged | RFC lifecycle and header; one concern per RFC; specs canonical; principle format and numbering; propose before building; plain register; bd for work and memory; the PR review loop |
| Kept, with the words changed to the domain | "what someone looking at the work will see" became "what someone playing the instrument will hear or do"; "botanical words keep their botanical sense" became "musical words keep their musical sense"; "Look at it" became "Listen to it"; a learning records "what we heard or saw", with tempo and device beside seed and parameters |
| Weakened | Meaning and laws became invariants, each with the test that checks it. The section and its order-of-work rule went; the idea stayed in a form that needs no algebra ([model.md](model.md#meaning-and-readings)) |
| Added for this project | Platform rules (facts about the host, dated and sourced, marked where unverified); an "Experience before design" ground rule and a "player's experience" RFC section; an exception to "breaking changes are fine" once saved projects exist |
| Left empty on purpose | Principles ("None adopted yet", candidates in bd); central glossary words listed as "not yet defined"; a "Planned, not set up" section naming the jig, the gates and the lint rules as absent |

Two readings of this:

- The invariant part is mostly the working agreement and the document kinds. The domain part is the register and the checks. That is a usable first split between what a practice note fixes and what it leaves to the discussion.
- "Left empty on purpose" is a practice in its own right. The copy did not invent principles or definitions to fill the files; it recorded that they did not exist yet.

### How much design before the first slice

generative-morphology's four RFCs came from one long session. The project started without its algebraic structure, the structure was applied on a second pass, and there was a lot of design work to do up front. The smallest slice was the next step from there and has since been built.

So one large design step can be the right first move when the meaning is still being found, with the slice following once it is written down. What remains unsettled is narrower: whether a new project gets its document set on day one or as each document is first needed. mpc-stumbler created the files and left them empty.

## 2. The repository of practices

### What it is

The practices, kept in one place, each in its canonical form. An entry says what the practice is, whether it is a rule or a candidate, where it has been seen, which idea in the model it serves, and the cue that makes it relevant ([practices.md](practices.md)).

It has three uses.

- **It supplies the scaffold.** The conversation that starts a project draws its practices from here. It reaches them through the model: by the idea a practice serves and by its cue.
- **It is where a practice is worked on.** A project takes a practice from here and adapts it. What is learned there comes back, and the entry here is revised. So the entry here is the canonical version, and a project's copy is one use of it. It should be possible to list the practices, look through them and work on them in isolation: run a few projects, come back, update them, and ask of the ones that are not coming up why not.
- **It can be explored.** The practices and the ideas behind them are explored primarily in dialogue with an agent, by talking about them. Models that can be explored visually are also of interest. They might be hosted as a showcase, used to communicate the ideas, or built as a data-visualisation toy. How this will be used is not known yet. Explorability is fundamental and may take several forms.

### Where it stands

The entries were extracted from four projects and stay close to those projects' own words. They have not been reviewed one by one (werkin-pnd). Until they have been, the versions in the source projects are the originals and the entries here are copies of them.

### What follows

- **Addressable pieces.** Ideas in [model.md](model.md) and entries in [practices.md](practices.md) each have a slug heading and link to each other by it. That is as much structure as the content has earned so far. No graph, schema or tooling until a shape repeats and a use asks for it.
- **A record of use.** Asking why a practice is not coming up needs a record of where each was adopted and when its cue fired. Revising an entry after a project has used it needs the same record. Nothing keeps it yet (werkin-ibq).
- **A practice is a rule or a candidate.** A rule is carried into a new project where its cue applies. A candidate is worth trying and not yet decided. Where it has been seen is recorded separately and does not set which of the two it is.
- **The visual form is not started** (werkin-dxm).

## How the model helps practices get used

A list of practices can be looked up. It cannot say which practice a situation calls for, why, or how far the practice may be changed to fit. The model is meant to supply that, in four ways.

- **It says what a practice is for.** Each practice records the idea it serves, as *Serves*. An agent that knows the idea can say why it is raising the practice, and can tell when that reason does not hold in this project.
- **It lets a practice be adapted, not only copied.** A practice changes when it is carried into a new domain, and what has to survive the change is the idea it serves. In the copy described above, "Look at it" became "Listen to it" for a musical instrument. The words changed and the idea did not: a person checks the result with their own senses.
- **It shapes the first conversation.** The model says a project's first conversation is about which computations need to be cheap, and for whom ([model.md](model.md#the-first-conversation)). The practices that are costly to add later are mostly preconditions of an answer. So the early practices come out of that conversation and not off a fixed list.
- **It lets a cue be recognised.** A cue is a situation, and the model describes situations: a meaning that is written and not yet shared, a reading that shows a difference the meaning does not make, a check written from the thing it checks. An agent that reads the work in those terms can notice a cue that turns up in other words than the entry's own. It can also notice when the work has moved away from a practice the project adopted.

None of this has been tested. Whether the link from a practice to its idea does any work is open (werkin-l7u).
