# The two outputs

What the knowledge base is for, and what follows for how it is kept.

## The knowledge is the source

The knowledge is the source. The notes are an implementation of it. Whatever form holds the knowledge (these notes now, perhaps a graph later) is what the outputs are derived from, and no output is maintained beside it as a second copy.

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

## 2. Exploring the topic space

### The experience

Primarily dialogue with an agent: the knowledge is explored by talking about it. Models that can be explored visually are also of interest. They might be hosted as a showcase, used to communicate the ideas, or built as a data-visualisation toy. How this will be used is not known yet. Explorability is fundamental and may take several forms.

The practices are part of what is explored. It should be possible to list them, look through them and work on them in isolation: run a few projects, come back, update them, and ask of the ones that are not coming up why not.

### What follows

- **Addressable pieces.** Blocks in [model.md](model.md) and entries in [practices.md](practices.md) each have a slug heading and link to each other by it. That is as much structure as the content has earned so far. No graph, schema or tooling until a shape repeats and a use asks for it.
- **A record of use.** Asking why a practice is not coming up needs a record of where each was adopted and when its cue fired. Nothing records that yet (werkin-ibq).
- **A practice is a rule or a candidate.** A rule is carried into a new project where its cue applies. A candidate is worth trying and not yet decided. Where it has been seen is recorded separately and does not set which of the two it is.
- **The visual form is not started** (werkin-dxm).

## Two outputs, one source

Both outputs read the same knowledge. The link between its two kinds of content is meant to be what makes them more than two lists: which block of the model a practice serves, and in what situation it applies. The first is recorded per practice as *Serves*. The second is the cue. Whether the first link does any work is untested (werkin-l7u).
