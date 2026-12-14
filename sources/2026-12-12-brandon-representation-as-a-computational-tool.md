# Brandon Kase: representation as a computational tool, 2026-12-12

A reply from an AI model to Brandon Kase, who had asked it about an early version of this project's model. He passed it on, and it is kept here with his permission. It is addressed to him, so "you" and "your project" are his. The text is as it was pasted, with two changes. Tables and some links lost their formatting on the way. Seven links into his own files have had their file paths removed, and the name of his private project is replaced with `ProjectR`.

The message written after reading it is [2026-12-12-nic-representation-and-computation.md](2026-12-12-nic-representation-and-computation.md).

---

if you're interested:

I think there's a genuinely interesting idea here, and I think the previous conversation converged a little too quickly on a unified theory. In particular, it became increasingly focused on *verification*, whereas I think your original intuition was about something more fundamental.

*The representation you choose for a problem determines what you're able to think about easily.*

Verification is one consequence of that. So are discovery, creativity, communication, execution, and even the ability to recognize that you're solving the wrong problem.

I spent some time reading Nic's actual document, both Grok research threads, some relevant academic literature, and your ProjectR project. Interestingly, I think ProjectR already contains a better illustration of your idea than any of the hypothetical examples in the conversation.

## 1. Representation as a computational tool

Consider the difference between these two representations of a number.

\[
2,310 \qquad\qquad 2 \times 3 \times 5 \times 7 \times 11
\]

They're informationally equivalent. Yet different questions become almost effortless depending on which representation you're looking at.

- Is it divisible by seven?
- Is it greater than 2,000?
- Is it square-free?

Neither representation is universally superior. Each makes particular computations cheap.

This distinction has a wonderful precedent in Jill Larkin and Herbert Simon's 1987 paper Why a Diagram is (Sometimes) Worth Ten Thousand Words (→ www.khreda.com). They distinguish *informational equivalence* from *computational equivalence*. Two representations can contain precisely the same information while requiring radically different amounts of work to draw the same inference.

I think this is very close to the foundation of your idea.

Consider what happens when you move between representations of ProjectR.

RepresentationWhat becomes easyProduct narrativeReasoning about whether the product should existUser journey artboardPerceiving awkward transitions and missing experiencesInteractive motion jigDeveloping taste about timing and physicalityStatechartSeeing cycles, dead ends and unreachable statesQuint specificationSearching systematically for counterexamplesReducerExecuting transitions and composing behaviorEvent traceReproducing a particular historyFeature mapFinding a path to a desired stateRunning applicationExperiencing the combined consequences of design decisionsReal conversation between friends using ProjectRDiscovering whether any of this matters

Every representation gives you access to a different set of operations. Some operations are performed by humans, some by agents, some by conventional programs, some by mathematical machinery.

*An enormous amount of engineering consists of moving problems into representations where the desired operation becomes easy.*

This also explains why intermediate artifacts can be incredibly valuable even if they contain no new information whatsoever.

## 2. ProjectR already demonstrates something profound about this

I found two particularly interesting examples in your implementation worktree.

### A diagram discovered something the formal specification didn't

In your flow promises analysis, the original journey model reaches 166,576 states. The model checker discovers several violations of explicitly stated promises.

But there's one entry that particularly stood out to me.

> Regeneration failed has no way out. Seen on the memory chart, not from a promise.

*This is fascinating.*

You already had a formal representation capable of describing the problematic behavior. You already had a model checker. But you hadn't thought to ask it the relevant question.

Rendering the model as a chart made the problem perceptually apparent. A human or agent could then recognize a property that ought to exist.

The process was effectively:

*Model → visualization → recognition → new requirement → improved model*

The visualization contributed to the discovery of the specification itself.

This is where I think Nic's account is particularly strong, especially his discussion of discovering meaning through low-fidelity readings (→ github.com).

And it's why I would resist describing all these artifacts as verification infrastructure. *Sometimes the artifact teaches you what you should be verifying.*

### A mark is simultaneously a change and a non-change

Here's an even better example.

In your Quint flow model, YouMarkTheMoment leaves every modeled state variable unchanged.

In your executable trace, that same action produces a core:capture.mark effect.

In your Swift core, it creates a timestamped mark with an identity.

In your UI test, it increments the count while preserving the dimmed screen.

And in your moment generation tests, two distinct marks can become one moment.

So depending on which representation you're looking at, a tap means:

- No navigation state change.
- One command.
- One additional mark.
- A transient visual and haptic experience.
- Potentially no additional distinct moment after processing.

All of these can be simultaneously correct.

The navigation model's ability to *ignore* the existence of marks is part of what makes it useful. Imagine how much larger its state space would be if it also modeled every mark, timestamp, transcript segment, generated title and animation frame.

This leads to what I think is the most important refinement of your theory.

> *The value of a representation comes as much from what it deliberately forgets as from what it expresses.*

## 3. There is actually a more appropriate algebraic lattice

The earlier conversation explored the lattice of specifications ordered by refinement. That's a legitimate construction, but I think there's another lattice that is closer to what you're intuitively describing.

It's called the *lattice of information*, associated with Shannon's work on information elements and subsequently developed in computer science. This paper provides a modern treatment. (→ arxiv.org)

Imagine a space \(X\) of possible concrete executions of ProjectR.

A representation is an observation of those executions.

\[
r : X \rightarrow R
\]

Every such observation induces an equivalence relation.

\[
x \sim_r y \iff r(x)=r(y)
\]

In English, *which differences between two executions can this representation detect?*

Consider two executions that differ only in whether someone tapped the mark button.

- The navigation state representation might consider them identical.
- The recording data representation distinguishes them.
- The final generated memory might consider them equivalent if the additional mark was grouped into an existing moment, depending on which fields you observe.

Each representation partitions the space of possibilities differently.

We can then say that representation \(B\) is at least as informative as \(A\) when every distinction that \(A\) can make, \(B\) can also make.

\[
A \preceq B \iff \exists f:\ A=f\circ B
\]

That gives you a genuine mathematical structure.

- *Join* combines the distinctions available from two observations.
- *Meet* retains the information common to both.
- *Incomparable representations* distinguish different aspects of the system.

A screen recording and a database snapshot are a good example of incomparable observations. Neither generally determines the other.

But here's the really interesting part. *The information lattice alone still doesn't capture the thing you care about.*

A complete execution trace might contain enough information to reconstruct a beautiful statechart. It could therefore be more informative in the algebraic sense while being dramatically less useful for a particular task.

You need at least three separate concepts.

ConceptQuestionInformationWhat distinctions can I make?Computational costHow expensive is it to make those distinctions or draw inferences?SpecificationWhich distinctions or behaviors do I care about?

This is also where I'd correct some of the earlier mathematical claims. A collection of repository files doesn't automatically form a lattice. An abstraction function doesn't automatically constitute a Galois connection. And a detailed reducer doesn't automatically refine a high-level specification. That last relationship is something you have to establish through an appropriate mapping and argument about behavior, as in Abadi and Lamport's work on refinement mappings (→ lamport.azurewebsites.net).

Your repository is probably best understood as a *graph of representations and relationships*, within which several different algebraic structures can exist.

There's some remarkably relevant historical work on precisely this problem in the ViewPoints framework (→ finkelstein.live) from the 1990s, which deals with overlapping, complementary and sometimes contradictory partial specifications expressed in different notations.

## 4. Where I would push back on Cheng Lou

I love Cheng's rotating higher-dimensional object analogy (→ x.com). I think it's particularly useful for reasoning about why incremental refactoring sometimes fails.

But I'm skeptical of the assumption that there's necessarily a fixed higher-dimensional object waiting to be discovered.

When you're building ProjectR, you are simultaneously:

- Discovering properties of the problem.
- Inventing a product.
- Learning what people want.
- Changing what people want by showing them possibilities.
- Discovering constraints imposed by the physical world.

Suppose you introduce the dog-ear animation for marking a moment. You try it during a real conversation and discover that the animation is delightful enough that people start deliberately marking moments for the pleasure of performing the gesture.

That observation might change your understanding of the product. Perhaps marking is a social signal between participants, in addition to being a mechanism for remembering something.

Where was that requirement before you built the animation?

The representation participated in creating the idea.

I think the more interesting interpretation of Cheng's analogy is that *we are both discovering and constructing the higher-dimensional object through our interactions with its projections.*

And sometimes changing a projection changes the object.

This also makes me less convinced by the previous answer's conclusion that we should invest in durable specifications and disposable implementations.

A specification can encode yesterday's misunderstanding just as deeply as an implementation can. An elaborate Quint model can become an impediment to changing the product. An implementation might contain hard-won knowledge about audio capture and recovery that would be extremely expensive to rediscover.

Durability should depend on *how stable the underlying knowledge is and how expensive it would be to recover*, independently of the medium in which it's expressed.

## 5. How Nic, Lauren, and Cheng fit together

I think each is drawing attention to a different question.

PerspectiveFundamental question[Lauren Tan](https://x.com/poteto/status/2109699980248408574)How do we make good engineering decisions persist across subsequent changes?Nic (→ github.com)How do different minds establish shared meaning and recognize when it drifts?Cheng Lou (→ x.com)How do we avoid becoming trapped by a representation suited to previous requirements?Your intuitionWhich representations should we construct to increase our ability to understand and change the system?

I would soften the earlier characterization of Nic's model as a star that your lattice supersedes. His document explicitly recognizes that meaning can be discovered through readings and that being the meaning is a role something plays.

I think the interesting extension of Nic's work is that *different questions can have different authoritative meanings, even within the same feature.*

For example, concerning a mark in ProjectR:

- The product principle determines why a mark exists.
- The recording data determines when someone actually tapped.
- The transcript determines what was said around that time.
- The grouping algorithm determines which marks belong to the same moment.
- The person listening determines whether the resulting moment captures what mattered.

There's no reason to expect a single artifact to be authoritative about all five.

## 6. What actually compounds?

This is where I think agents change the economics quite dramatically.

Historically, maintaining multiple representations has been expensive. Someone has to draw the diagram, update the specification, maintain the tests, and remember which other documents become stale when the implementation changes.

Agents substantially reduce the cost of creating and transforming representations.

They also make it possible to have *temporary representations created specifically for the question you're asking right now.*

Imagine asking an agent working on ProjectR to:

- Render every journey in which recording could be interrupted.
- Generate a timeline showing the relationship between wall-clock time, captured audio time, marks and transcript segments.
- Produce a visual comparison of how three different moment-grouping algorithms interpret the same conversation.
- Extract a small formal model containing only the interactions between recording recovery and starting a new conversation.
- Find every user-visible promise that depends on successful transcription.

These don't necessarily need to become permanent artifacts in the repository.

You might inspect one of them for thirty seconds, learn something, change the implementation and throw the representation away.

*The durable investment is often the ability to produce the representation again.*

This is a meaningful distinction from accumulating documentation or accumulating verification infrastructure.

What compounds particularly well is:

- Stable identities that let representations refer to the same things.
- Deterministic replay.
- Structured, inspectable data.
- Reusable generators and interpreters.
- Recorded examples of interesting behavior.
- Explicit relationships between domains.
- Independently established product invariants.

Each makes future representations cheaper to construct.

And importantly, a derived representation can still be incredibly valuable for verification. A generated statechart can expose a flaw in the code it was generated from because a person brings an independent expectation to it. Independence can reside in the *judgment applied to a representation*, even when the representation itself is entirely derived.

## 7. How I would make decisions in practice

For any piece of engineering work, I would start asking five questions.

### What am I currently unable to see?

Perhaps you can't see whether a user can get stuck. Perhaps you can't see whether a design feels right. Perhaps you can't understand why an agent repeatedly makes the same mistake.

### What representation would make that obvious?

Sometimes it's a type. Sometimes it's a graph. Sometimes it's a ten-second animation. Sometimes it's a spreadsheet. Sometimes it's a conversation with a user.

### What does that representation intentionally leave out?

This determines which conclusions you're entitled to draw from it.

### How will I know when it disagrees with reality or another representation?

Generation, conformance checks, property tests, human inspection, real-world observation. Different relationships warrant different mechanisms.

### Is this something I should keep, regenerate, or discard?

A useful representation doesn't automatically deserve a permanent place in the project.

---

## 8. The next thing I would try in ProjectR

There's a representation I would be particularly interested in building for your project.

An interactive timeline of a recorded conversation showing:

- Original audio.
- Transcript segments and speaker boundaries.
- Actual human marks.
- Pauses and interruptions.
- Inferred moment boundaries.
- Generated titles and descriptions.
- The resulting playback clips.

You could switch between different inference algorithms, adjust parameters, and immediately hear and see how the interpretation of the same conversation changes.

Your PRD already makes a beautiful distinction between the human contribution that must be preserved and the machine interpretation that can be regenerated.

That timeline would make the relationship between those two things perceptible. It might discover failures you haven't yet thought to specify, help you develop an intuition for what a good moment is, produce regression cases, and eventually inform executable properties.

And it might never ship to a user.

That's exactly the kind of engineering I think you're describing.

---

## My synthesis

If I were trying to codify your idea into a short statement, I'd write it this way:

> Engineering is the practice of choosing, constructing and relating representations of a system so that important questions become easier to ask, answer and act upon.
>
> Each representation preserves certain distinctions, deliberately forgets others, and makes particular kinds of reasoning possible or inexpensive.
>
> As the system evolves, the engineer discovers which representations are missing, which have become misleading, which relationships deserve enforcement, and which knowledge should survive a change in implementation.

And the part specific to this moment in history:

> *As the cost of producing representations falls, the ability to recognize which representation would unlock a problem becomes increasingly valuable.*

I suspect that's a much larger shift in the job of a software engineer than the shift from writing code to supervising agents.

The skill you're describing is knowing when a problem in Swift would be easier to solve as a state machine, when a problem in a state machine would be easier to solve as a picture, when a problem in a picture would be easier to solve through an interactive experience, and when all of those representations have become disconnected from the person you're building the thing for.
