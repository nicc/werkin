# Brandon Kase: who reads which artifact, 2026-12-12

Three messages from Brandon Kase, sent after he had read an early version of this project's model. They are kept here with his permission. The first is his own note. The second is a reply from an AI model that he had pressed on the point, and it is addressed to him, so "you" and "your requirement" are his. The third is a line he quoted from the same exchange.

The text is as received, with two changes. The time each message was sent has been removed. The name of his private project is replaced with `ProjectR` in the two places it appeared.

His earlier reply is [2026-12-12-brandon-representation-as-a-computational-tool.md](2026-12-12-brandon-representation-as-a-computational-tool.md).

---

think there’s an implicit assumption (as written anyway) that humans are the consumer of all the artifacts. I pushed on that thread a bit and this is an interesting exposition of that idea!


---

I think you've identified a real tension in Nic's model. He doesn't explicitly assume that a human must understand every artifact, but I think there's a residual assumption that *the ultimate purpose of representations is to facilitate human understanding*.

I'd challenge that assumption.

In fact, I think one of the most interesting consequences of agentic engineering is that we can afford to construct entire systems of representations that humans will never read.

## 1. Artifacts have audiences

Nic says:

	Cheapness is not a property of the artifact alone. It belongs to a use: an artifact, a reader and a question together.

I think we should take this observation to its logical conclusion.

Different participants inhabit different representational worlds.

| Artifact | Primary audience | Human consumption |
|---|---|---|
| Product vision | Human, agent | Direct |
| Interactive prototype | Human | Direct |
| Design system | Human, agent | Direct or selective |
| Detailed behavioral specification | Agent | On demand |
| Feature map | Agent | Occasionally |
| Swift implementation | Agent, compiler | Occasionally or never |
| Quint specification | Agent, model checker | Occasionally or never |
| Execution traces | Agent, analysis tools | Rarely |
| Compiled machine code | Machine | Effectively never |

There's nothing inherently wrong with the bottom half of this table being entirely inaccessible to a human in its native notation.

We've accepted this with compilers for decades. Almost nobody understands all the intermediate representations produced by LLVM when compiling their application. Yet those representations are tremendously valuable.

What's changing is how far up the stack this can extend.

*Source code itself can become an intermediate representation.*

And so can specifications.

## 2. Common ground is local

I think this is the more fundamental extension of Nic's theory.

His model is largely developed around two parties establishing common ground through shared artifacts.

But consider a more complex arrangement.

•  A human communicates with a product agent through an interactive prototype.
•  The product agent communicates with an implementation agent through a detailed behavioral specification.
•  The implementation agent communicates with a verification agent through structured traces.
•  The verification agent communicates with a model checker through Quint.
•  The verification agent communicates its findings back to the human through a visualized counterexample.

Each relationship has its own common ground.

*There is no requirement for a single artifact, notation, or understanding to be shared transitively across all participants.*

In fact, that would largely defeat the purpose of specialization.

This is particularly interesting because the human may understand neither the implementation nor the formal specification, while still being perfectly capable of judging the counterexample.

Imagine a model checker discovers that ProjectR loses a recording under a particular sequence of interruptions. An agent renders that counterexample as an interactive, step-by-step reproduction using the actual UI.

You immediately recognize that the behavior is unacceptable.

You never read the Quint. You never read the Swift. You might not even know which model checker was used.

The intermediate representations have done their job.

## 3. Human understanding is itself a projection

This is where I think our earlier lattice discussion becomes especially relevant.

We should treat *the human's understanding of the system as another partial representation of the system*.

It has particular strengths, particular omissions, particular computational capabilities, and particular maintenance costs.

Historically, we spent enormous amounts of engineering effort making source code a good representation for human understanding because humans were responsible for performing most of the computations on it.

We cared about readability, naming, local reasoning, file sizes, abstraction boundaries, documentation, and so on.

Many of those properties remain valuable for agents. But we should be willing to reconsider each of them based on who actually consumes the representation.

For example:

•  Perhaps an agent benefits from an extremely verbose, highly redundant specification that would be exhausting for a human to read.
•  Perhaps an agent benefits from 10,000 mechanically generated examples.
•  Perhaps an agent benefits from a specialized language that no human on the project has learned.
•  Perhaps an agent benefits from maintaining five alternative representations of the same subsystem.
•  Perhaps a human benefits from seeing only a small interactive visualization derived from all five.

The optimal representation for an agent is an empirical question. Human readability is one possible design constraint among several.

## 4. I would distinguish authority from audience

This is the distinction I most want to introduce into Nic's model.

An artifact has several independent properties.

| Property | Question |
|---|---|
| *Audience* | Who consumes it? |
| *Authorship* | Who produces it? |
| *Authority* | Which questions does it settle? |
| *Accountability* | Who is responsible for the consequences? |
| *Checkability* | How do we establish that it is faithful? |

These properties can vary independently.

An agent-authored, agent-consumed specification can be authoritative for a subsystem's behavior, even if the human has never read it.

For instance, you might establish the following product requirement for ProjectR:

	Once someone marks a moment, they should be able to return to what was said, even if the app crashes.

An agent might elaborate that into a twenty-page specification covering audio segment durability, timestamp semantics, filesystem operations, recovery ordering, and failure handling.

That detailed specification could become authoritative for the implementation agents. You have no particular reason to read it in full.

What you might want instead is:

•  A demonstration of recovery behavior.
•  A concise statement of the guarantees and their limits.
•  A list of unresolved product decisions.
•  Evidence from fault-injection tests.
•  A visualization of the worst-case failure.

The detailed specification remains valuable independently of whether a human ever reads it.

## 5. But there's a subtle danger here

Suppose the agent, while elaborating your requirement, decides that losing up to five seconds of marked audio is acceptable.

That might appear to be a technical implementation detail. It's actually a product decision.

And if the agent writes that decision into an authoritative specification, implements it, and verifies that the implementation satisfies it, the entire system can be internally consistent while violating your intent.

This is the failure mode I would worry about most.

*Agents can silently introduce meaning while elaborating meaning.*

In programming language terms, we might hope that the agent is performing a semantics-preserving transformation. In practice, the input is usually underspecified, so the agent has to supply additional semantics.

Some of those choices are genuinely discretionary.

Some are consequential.

Some reveal that the original requirement is impossible.

The human shouldn't need to understand every elaboration. But we need mechanisms that identify when elaboration introduces a consequential commitment that the human hasn't made.

I think this gives us a much sharper target for human-facing representations.

They should expose:

•  New assumptions.
•  New commitments.
•  Changed guarantees.
•  Unresolved ambiguities.
•  Consequential trade-offs.
•  Evidence that could falsify our current understanding.

Everything else can potentially remain within the agent's representational world.

## 6. This changes how I think about attention

Nic's updated document says that a reading is worthwhile when it saves the person more attention than it costs them to read.

I think that's too narrow.

An artifact that a human never reads can still be worthwhile because it:

•  Reduces future agent inference costs.
•  Improves implementation quality.
•  Enables automated verification.
•  Allows multiple agents to work independently.
•  Preserves knowledge across sessions.
•  Makes future changes cheaper.
•  Makes an otherwise infeasible computation possible.

There are multiple scarce resources in the system.

Human attention is one. Agent context, inference cost, elapsed time, verification cost, and maintenance effort are others.

We should optimize across them collectively.

In fact, one of the most interesting economic opportunities is *spending substantially more machine computation to consume substantially less human attention.*

## 7. The analogy I'd use is organizational design

Imagine being the CEO of a successful hardware company.

You understand the product, customers, strategy, economics, and important technical constraints. You can evaluate prototypes and make consequential decisions.

You probably don't understand:

•  Every circuit schematic.
•  Every manufacturing tolerance.
•  Every formal verification property.
•  Every supplier contract.
•  Every piece of firmware.

The organization possesses vastly more knowledge than any individual participant.

And that knowledge is distributed across specialized people, artifacts, and processes.

Agentic engineering potentially allows a single person to operate with a similar distribution of knowledge.

This is one reason I think Nic's model could benefit from moving beyond the two-party framing toward *distributed cognition. Edwin Hutchins'* Cognition in the Wild would be particularly relevant prior art here.

The unit of cognition becomes the entire arrangement of humans, agents, tools, and representations.

No individual participant needs to contain the whole theory of the system.

---

## 8. How I would amend Nic's model

I'd propose an additional section along these lines.

### Understanding is distributed

No participant needs to understand every artifact.

A project contains many contexts. Some are human, some are agents, and some are mechanical. Each consumes the representations that make its particular computations possible or cheap.

An artifact may be shared by only a subset of the participants. Common ground is local to the parties and the purpose for which they cooperate.

A detailed specification may be authoritative for an implementation agent without ever being read by a person. A formal model may be constructed, checked and maintained entirely by machines. Their value depends on the computations they enable.

What must reach a person is sufficient evidence to exercise the judgment that remains theirs, including consequential decisions introduced while elaborating their intent.

The work is choosing what each participant needs to understand, which representations support that understanding, and how disagreements and consequential decisions travel between contexts.

---

I think this actually takes us somewhere considerably more ambitious than where we started.

Your original question was about which representations a modern engineer should maintain.

I'm starting to think the deeper question is:

	*How do you design a system of distributed cognition that can build, understand, verify and evolve software of greater complexity than any individual participant can comprehend?*

And perhaps the defining skill of the modern engineer is deciding *where understanding needs to exist, in what form, and how much of it needs to be their own.*


---

“It also gives us a much more precise idea of what an excellent interactive design jig could do.
A jig can be an instrument for eliciting intent by exposing situations that distinguish competing interpretations of that intent.”
