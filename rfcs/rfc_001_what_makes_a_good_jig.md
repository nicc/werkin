# RFC 001: What makes a good jig

Status: Discussion
Date: 2026-12-10

### Related

- [model.md](../notes/model.md): jig-is-narrow, checkability-belongs-to-the-pair, the-checking-strategy-comes-first
- [practices.md](../notes/practices.md): form-affecting-values-live-in-the-jig, settled-controls-leave-the-jig, replay-beside-the-jig, determinism-by-seed
- bd: werkin-afw

## Summary

A jig is the thing Nic plays with in a browser to dial in an experience. This RFC works out what it is for and what makes one good. Nothing here changes the notes until it is accepted.

The position so far, in two sentences. A jig serves a creative act, not an approval step: it is how the part of intent that will never go into words gets into the work. Most of what makes a jig good is a property of what it is attached to, not of the panel.

What is being decided now is how much of this an agent in a future project needs. The proposed answer is the [brief](#the-brief-for-an-agent-proposed-text) below: one screen. The rest of this document is the reasoning behind it and stays here.

## The brief for an agent (proposed text)

This is what would move into [practices.md](../notes/practices.md), as one group. Everything else in the RFC is background that an agent does not need in order to act.

> **A jig** is a panel in the browser where Nic sets the values that decide how the work looks, sounds or feels. It is where he creates, not where he approves. Some of what he wants will never be put into words, and the jig is how it gets into the work.
>
> **When to raise one.** He describes a feel. The output is perceptual. Or you are about to choose a value you have no way to judge.
>
> 1. **Don't guess a value you can't judge.** If you cannot say why one value is better than another, that is the sign of a lever. Propose it as one. He chooses most levers; either of you can suggest one.
> 2. **Every tunable value is a named constant**, with its unit in the name or a comment, never an inline literal. That makes it cheap to raise one into the jig as a lever, which either of you can ask for.
> 3. **The jig has a hidden set.** He shows and hides levers himself with a toggle in the panel, as often as he likes: to put one aside, to bring it back, or to clear away everything but what he is working on. A hidden lever keeps its value and still applies.
> 4. **A lever is a quantity of the thing being made, in that thing's units** (light in kelvin, a width in centimetres, an amount of decay). It changes the model, and every part of the output follows. Never a lever on one piece of the drawing.
> 5. **What the jig drives has to be worth playing with.** The same settings give the same result. A control changes only what it governs. A small move gives a small change. The result comes back fast enough to stay in the loop.
> 6. **A lever's value can be fixed, a curve over time, or a range with a distribution that is sampled.** For a continuous range he sets the bounds, the step and the shape of the curve. For a set of named values he sets the weights.
> 7. **If the work responds to live input, add a way to replay input.** He cannot play and turn the controls at once.
> 8. **If he cannot reach the feeling with the levers there are, the answer is a new lever**, not more tuning. Say so. It means the model is missing something.

## Settled before this RFC

Agreed by Nic on 2026-12-10 and already in the notes.

1. A jig is one kind of reading, not a name for readings in general.
2. It has to be a faithful reading. If it can show something the meaning does not determine, what is felt in it says nothing about the meaning.
3. It works statically. Real-time work needs input replay beside it.
4. Settled controls leave the panel and can be brought back.

## What Nic said

Paraphrased closely; his words where quoted. All 2026-12-10.

### First round

**It is a creative act, not a check.** Calling the jig an "aesthetic check by a person" is too reductive. It is "very much a creative and design act". A feedback loop and the ability to check are entailed, but what is happening is crafting.

**Two uses hide in "aesthetic check".**

- *Not knowing.* "I really don't have an intuition for the ratios in tiling geometry in a bathroom, so I don't know how wide to make the grout. Just give me a handle on that so I can dial it in." The form is: I don't know what I am describing; let me see it and I can work it out from there.
- *Capturing the uncapturable.* "I would never fully be able to describe in words what a bathroom feels like at dusk. But given enough controls and lots of tweaking, I can approximate it." This is not being uninformed. It is "sculpting a multivariate problem that I will never be able to put into words".

**What goes in the jig matters.** In mcnoose-dot-com the colour temperature of the room, the amount of dirt and grime and decay, the tearing of the wallpaper and the grime around the frame were the helpful levers towards something that felt like an experience.

**Making a jig is a statement about consensus.** It says: here are things we will never agree on by building meaning in the common ground through language, so build a structure that lets me find, explore and dial them in. The choice of that structure is "a kind of meta-design on meaning itself".

**A caution he attached to that.** This may be a different sense of "meaning": human experience, not the meaning as a representative model. On the surface the meaning looks like the control set, the constants and how they are manipulated; but when the jig is out, "we're nowhere near the meaning we actually intend". The jig serves co-creatively alongside the definition of meaning. He does not want the definition of meaning in the common ground complicated by it, and would accept a lossier model over a comprehensive one.

**Laws in the meaning serve the jig.** In generative-morphology, sampling the same time renders the same image, so he can scrub; changing one control leaves everything else intact. These are good architecture for robustness and are also "entwined with the jig as a kind of mode of operation towards meaning".

**A jig is good when it serves that purpose.**

### Second round, on the proposals below

**How much structure.** He likes the proposals and thinks they are worth having at the level of an RFC. He does not think the relation between a jig and meaning needs shaping concretely as a practice, and finds the description possibly more detailed than necessary. What matters is the context handed to the agent that will make these choices and carry out these practices. For the model, the requirement is only that this does not break it.

**The levers and values split (proposal 2).** "I like it. I think that's cool."

**Distributions (proposal 4).** Not a third use. A specialism of dialling in. A value can be static, or change over time along a curve, or be a range with a distribution that is sampled, where he controls the sampling. He wants to shape the distribution in the jig: for a continuous range (0 to 1, 0 to 127) its bounds, the curve over it and its fidelity (one decimal place, whole numbers); for a set of nominal values, a curve over them, which when they are unordered is a set of weightings and is easier to see drawn as a curve. There are interface mechanics he will bring to this.

**Who chooses the levers.** He would choose most of them, and the agent can propose them. An agent finding that it cannot choose a value can read that as a sign it has no insight into the thing, and propose a control instead of guessing. "Not knowing how to choose a value is probably a good indicator that there is a lever." A rule that serves this: any constant is always a named constant, so it is easy to raise into the jig. He does not think this needs deciding or codifying in much detail; it is fuzzy and that feels right.

### Third round, on hiding

**A hidden lever is not the same as a constant outside the jig.** He wants a layer between the two: a hidden panel inside the jig, with a toggle on each lever. Three reasons.

- He can pull a lever back out of the retired pile in the interface if he changes his mind.
- Hiding is then "not such a commitment".
- He can hide everything except what he is working on, when he is working on one aspect of a design.

He describes it as not a large thing, and one that makes a difference to quality of life.

## Proposals

Claude's. Numbered so they can be taken one at a time. Nic's reaction is noted where he gave one; where none is noted he has liked the set in general and not confirmed the item.

### 1. The model overweighted checking, and the correction is specific

The model says the person checks against intent and the jig makes that check cheap. That assumes the intent exists before the jig and is compared with the result. When sculpting it does not. The intent becomes specific in the jig. Schön's "conversation with the materials" is the fit: the work answers back and the answer changes what is wanted.

I would not drop checking altogether. The same jig does two jobs at different times. While something is being made it is where the intent forms. Once a configuration is settled it is how a later change is noticed to have moved it. mcnoose-dot-com's screenshots before and after every visual change are the second job. The model described only the second.

### 2. It fits the model without touching "meaning", if three things are kept apart

*Liked by Nic. To stay at this level, not become a practice.*

- **The levers**: which things can be varied. Colour temperature, decay, tearing. Choosing them is a statement about what dimensions the experience has. That statement can be made in words and agreed, so it belongs to the meaning in the model's ordinary sense. This is the "meta-design".
- **The values**: where the levers are set. These are the part of intent that never passes through language. They are found by hand and eye and kept as numbers.
- **The felt experience**: the lived thing. Outside the model, as it always was.

So language carries the structure and the jig carries the values. A control set without its values is a space; the intent is a point in it.

It also gives the consensus point a precise form. The two parties do not need to agree on what dusk feels like. They need to agree on the levers. The agent's job is to make the levers faithful; the person's is to set them.

### 3. Not being able to get there is a finding about the meaning

Sculpting sometimes fails: no setting of the existing levers reaches the feeling. That is evidence the meaning is missing a dimension, and the remedy is a new lever, which is a change to the meaning. "It needs grime around the frame" is this.

It is worth distinguishing from the other failure, where the lever exists and behaves wrongly. That one is an unfaithful reading.

### 4. A lever's value has three kinds

*Rewritten to Nic's answer. The earlier version called shaping a distribution a third use; he sees it as a kind of value.*

Fixed; a curve over time; or a range with a distribution that is sampled. The third has two forms: a continuous range with bounds, a step and a curve, and a set of named values with weights. generative-morphology's weight tables are the second form.

One thing left open from the earlier version: a distribution cannot be judged from one sample, so a jig that shapes one may need to show several results at once.

### 5. A lever acts on the meaning, in the meaning's units

The helpful levers in mcnoose-dot-com are quantities of the room: light in kelvin, sun elevation in degrees, sizes in centimetres, an amount of decay. None is a quantity of the drawing code. One lever then changes every surface coherently, because the change goes through the room. A lever on the reading (the opacity of one surface's highlight) would allow scenes the room could not produce. That project's rule "never paint highlights or shadows by hand" is the same thing said about code.

This is the faithful-reading point seen from the control side.

### 6. Most of what makes a jig good is underneath it

The panel is a library. What makes it usable is a set of properties of the thing it drives:

- **Repeatable**: the same settings give the same result. Needed to scrub, to return to a state, and to say "this one".
- **Local**: a control changes only what it governs. Otherwise the effect of a move cannot be attributed.
- **Continuous**: a small move gives a small change. A control that jumps cannot be dialled by feel.
- **Live**: the result arrives fast enough to stay in the loop. mcnoose-dot-com renders its wallpaper live in development and bakes it for production, which is this property paid for.

The first two are laws in generative-morphology. The third and fourth I have not seen written down in the projects.

So choosing a jig as part of the checking strategy is an architectural commitment.

### 7. Controls end differently depending on the use

- When calibrating, a control settles on its own, and can then leave the panel.
- When sculpting, controls settle as a set, because they interact. What needs keeping is the whole configuration, named. An earlier version warned that hiding one control while its neighbours still move is a false settlement. With hiding as a cheap toggle (proposal 8) it claims nothing about being settled, so the warning is dropped.
- At 200 controls the working level has to rise. generative-morphology's principle 5 already has the device: a macro that drives several parameters along independent curves and stays inspectable. "Decay in general" is a macro over grime, stains and tears.

### 8. A value is in one of three places

*Rewritten to Nic's answer. The earlier version said raising a constant and hiding a lever were one move in two directions, with the constants file as the archive. He wants a layer between.*

| Where | Who moves it | How |
|---|---|---|
| In the code only, as a named constant | Either can ask | A code change raises it into the jig |
| In the jig, shown | Nic | A toggle in the panel |
| In the jig, hidden | Nic | The same toggle |

The two boundaries cost different amounts and that is the point. Raising is a change to the code and happens occasionally. Showing and hiding is his, immediate, and carries no commitment, so it serves two purposes: putting a settled lever aside, and clearing the panel down to the part of the design being worked on.

What is kept from the earlier version: every tunable value is a named constant, so raising one is cheap.

Not decided: where the shown and hidden state is kept so that it survives a reload, and whether a set of shown levers can be saved and named (a view for "the lighting", a view for "the decay").

### Words used here

*Lever* for a jig control (Nic's word). *Calibrating* and *sculpting* for the two uses. *Raise* for moving a constant from the code into the jig; *show* and *hide* for the toggle inside it. None is in the glossary.

## What acceptance would change

- [practices.md](../notes/practices.md): the brief becomes one group of rules. It absorbs form-affecting-values-live-in-the-jig, settled-controls-leave-the-jig and replay-beside-the-jig.
- [model.md](../notes/model.md): one sentence under jig-is-narrow (some of the intent reaches the work as values a person set, not as anything stated), and the person-side bullet in drift-is-the-game stops describing the jig only as a checker. Nothing else. The model is not asked to account for the jig further.
- [GLOSSARY.md](../GLOSSARY.md): lever.
- This RFC: marked Accepted and left as the record of the reasoning.

## Open questions

1. Is the brief the right amount? It leaves out proposals 1 and 2 entirely and reduces 7 to nothing.
2. Should a set of shown levers be saveable as a named view (proposal 8)?
3. Does a jig that shapes a distribution need to show several samples at once?
4. Can an agent make any use of a jig, or is it only for the person?
