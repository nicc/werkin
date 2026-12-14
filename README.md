# werkin

A knowledge base of ideas about agentic engineering: how people and agents build software together, and which practices help. It holds a model, a set of practices drawn from real projects, and the reading and formal work behind both. There is no code.

## What it is for

What is held here is meant to be used in two ways.

1. **Starting a new project.** A discussion, like the start of any project, in which an agent draws on the practices here as they are needed. A practice arrives because the person asked for it, or because its cue turned up in the conversation. It is not a generator, a menu or a questionnaire.
2. **A repository of practices.** Each practice is kept here in its canonical form. The first use draws from it. It is also where a practice is revised after projects have used it, and where the practices and the ideas behind them can be explored, mainly by talking them through with an agent.

The two are not side by side. The first is a use of the second, and the model is what connects them.

The first is not built. The second exists as a file of notes, extracted from four projects and not yet reviewed entry by entry. [notes/outputs.md](notes/outputs.md) says what each is meant to be like.

## The model in short

**Engineering is distributed cognition.** The thinking in a project is not done in one head. It is spread across people, agents and the artifacts between them, and that includes working out what is wanted as well as building it.

The model follows that through in ten ideas, in four groups.

**What an artifact is.** An artifact is [a sign for the thing, never the thing](notes/model.md#a-sign-not-the-thing), so completeness is not its aim. What it does is [make some computations cheap](notes/model.md#an-artifact-makes-some-computations-cheap) for a reader who has learned to use it. Choosing an artifact is choosing which.

**How parties work through artifacts.** Parties differ in what they compute cheaply, so [they meet in artifacts they share](notes/model.md#parties-meet-in-artifacts). Some of those artifacts are given the role of [meaning](notes/model.md#meaning-and-readings): they say what the thing is and settle disagreements. The rest are readings. A project can have [more than one meaning](notes/model.md#few-meanings-or-many). Too few, and the readings end up deciding. Too many, and they contradict each other.

**How meaning is made and kept.** Meaning is [found by computing on readings](notes/model.md#finding-and-using-meaning), and a written meaning lets more be computed. It is a loop, not a sequence. Whoever [works a meaning out in detail](notes/model.md#elaboration-adds-meaning) adds to it, and nobody has agreed to what was added. And [everything drifts](notes/model.md#drift-is-the-game). The work is noticing it cheaply, not preventing it.

**What agents change.** An agent starts each session with only what is written, so [the meaning has to be written down](notes/model.md#the-meaning-has-to-be-written-down). Written is not yet shared. With an agent a reading is also cheap to make. The skill is [choosing which](notes/model.md#choosing-the-reading), and what lasts is being able to make it again.

Both changes mean more has to be decided on purpose: which differences have to be kept, who needs to be able to see them and when, and what can safely be forgotten.

The model itself is [notes/model.md](notes/model.md). It is a set of ideas describing what is going on at any moment in the work, not a procedure.

## How the model helps practices get used

A list of practices can be looked up. It cannot say which practice a situation calls for, why, or how far the practice may be changed to fit. The model is meant to supply that.

- **It says what a practice is for.** Each practice records the idea it serves. An agent that knows the idea can say why it is raising the practice, and can tell when that reason does not hold here.
- **It lets a practice be adapted, not only copied.** A practice changes when it moves to a new domain. What has to survive is the idea it serves.
- **It shapes the first conversation.** A project's [first conversation](notes/model.md#the-first-conversation) is about which computations need to be cheap, and for whom. The practices that are costly to add later mostly follow from the answers.
- **It lets a cue be recognised.** A cue is a situation, and the model describes situations. An agent that reads the work in the model's terms can notice a cue that turns up in other words, and can notice when the work has moved away from a practice the project adopted.

This is the intent and it has not been tested. [notes/outputs.md](notes/outputs.md) has the longer account.

## Where things are

| For | Read |
|---|---|
| The model: an intent and a set of ideas | [notes/model.md](notes/model.md) |
| The repository of practices: each a rule or a candidate, with the idea it serves and the cue that makes it relevant | [notes/practices.md](notes/practices.md) |
| What each reference says, how it was read, and where the model departs from it | [notes/prior-art.md](notes/prior-art.md) |
| The wider material the model is drawn from: explorations, exact accounts and formal checks | [rfcs/](rfcs/README.md) |
| What the two outputs are meant to be like | [notes/outputs.md](notes/outputs.md) |
| Terms | [GLOSSARY.md](GLOSSARY.md) |
| Starting material, kept as received | [sources/](sources/) |
| How the notes are written and reviewed | [CLAUDE.md](CLAUDE.md) |

## What stands behind the model

The model is written to be read alone. Two things support it.

**Prior art.** Every reference the model relies on has been read. [prior-art.md](notes/prior-art.md) has a table by idea at the top.

**RFCs.** An RFC goes further than the model does. It may hold a discussion that is not settled, an exact account of something the model says plainly, or a formal check. Each one ends by saying what it did for the model, so how far an idea was tested can be seen without reading the test.

| RFC | What it is behind |
|---|---|
| [001, what makes a good jig](rfcs/rfc_001_what_makes_a_good_jig.md) | The jig in finding-and-using-meaning, and a group of practices |
| [002, what an artifact can tell apart](rfcs/rfc_002_what_an_artifact_can_tell_apart.md) | The exact account of the three questions asked of any artifact, and of the test for drift |
| [003, who needs which distinction, and when](rfcs/rfc_003_who_needs_which_distinction.md) | The model's opening line and its question, and the question of two cases that look alike |

The starting material in [sources/](sources/) includes two contributions from Brandon Kase: a reply that RFC 002 starts from, and a formal study that RFC 003 tests.

## How it is kept

- **One current statement.** The notes are rewritten in place when the thinking changes. They are not a log. Git keeps the history.
- **Reviewed in pull requests.** What is on `main` has been through one.
- **Linked by slug.** Each idea and each practice has a slug heading, and the other notes link to it by that.
- **Open questions are tracked as issues.** A note that leaves something open cites the issue's id, such as `werkin-gus`. The issues are kept with [beads](https://github.com/gastownhall/beads).
- **The model is crafted, and the formal work supports it.** An idea earns its place in the model or the practices only when it changes what someone does.

[CLAUDE.md](CLAUDE.md) has the full ground rules.
