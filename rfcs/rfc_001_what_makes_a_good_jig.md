# RFC 001: What makes a good jig

Status: Discussion
Date: 2026-12-10

### Related

- [model.md](../notes/model.md): jig-is-narrow, one-meaning-several-readings, the-checking-strategy-comes-first
- [practices.md](../notes/practices.md): form-affecting-values-live-in-the-jig, settled-controls-leave-the-jig, replay-beside-the-jig, determinism-by-seed
- bd: werkin-afw

## Summary

A jig is the thing Nic plays with in a browser to dial in an experience. This RFC works out what it is for and what makes one good. Nothing here changes the notes until it is accepted.

The position so far, in two sentences. A jig serves a creative act, not an approval step: it is how the part of intent that will never go into words gets into the work. Most of what makes a jig good is a property of what it is attached to, not of the panel.

## Settled before this RFC

Agreed by Nic on 2026-12-10 and already in the notes.

1. A jig is one kind of reading, not a name for readings in general.
2. It has to be a faithful reading. If it can show something the meaning does not determine, what is felt in it says nothing about the meaning.
3. It works statically. Real-time work needs input replay beside it.
4. Settled controls leave the panel and can be brought back.

## What Nic said (2026-12-10)

Paraphrased closely; his words where quoted.

**It is a creative act, not a check.** Calling the jig an "aesthetic check by a person" is too reductive. It is "very much a creative and design act". A feedback loop and the ability to check are entailed, but what is happening is crafting.

**Two uses hide in "aesthetic check".**

- *Not knowing.* "I really don't have an intuition for the ratios in tiling geometry in a bathroom, so I don't know how wide to make the grout. Just give me a handle on that so I can dial it in." The form is: I don't know what I am describing; let me see it and I can work it out from there.
- *Capturing the uncapturable.* "I would never fully be able to describe in words what a bathroom feels like at dusk. But given enough controls and lots of tweaking, I can approximate it." This is not being uninformed. It is "sculpting a multivariate problem that I will never be able to put into words".

**What goes in the jig matters.** In mcnoose-dot-com the colour temperature of the room, the amount of dirt and grime and decay, the tearing of the wallpaper and the grime around the frame were the helpful levers towards something that felt like an experience.

**Making a jig is a statement about consensus.** It says: here are things we will never agree on by building meaning in the common ground through language, so build a structure that lets me find, explore and dial them in. The choice of that structure is "a kind of meta-design on meaning itself".

**A caution he attached to that.** This may be a different sense of "meaning": human experience, not the meaning as a representative model. On the surface the meaning looks like the control set, the constants and how they are manipulated; but when the jig is out, "we're nowhere near the meaning we actually intend". The jig serves co-creatively alongside the definition of meaning. He does not want the definition of meaning in the common ground complicated by it, and would accept a lossier model over a comprehensive one. This is not a push to make the jig definable within the model.

**Laws in the meaning serve the jig.** In generative-morphology, sampling the same time renders the same image, so he can scrub; changing one control leaves everything else intact. These are good architecture for robustness and are also "entwined with the jig as a kind of mode of operation towards meaning".

**A jig is good when it serves that purpose.**

## Responses and proposals

All Claude's, all unreviewed. Numbered so they can be accepted, changed or dropped one at a time.

### 1. The model overweighted checking, and the correction is specific

The model says the person checks against intent and the jig makes that check cheap. That assumes the intent exists before the jig and is compared with the result. In the second use it does not. The intent becomes specific in the jig. Schön's "conversation with the materials" is the fit: the work answers back and the answer changes what is wanted.

I would not drop checking altogether. The same jig does two jobs at different times. While something is being made it is where the intent forms. Once a configuration is settled it is how a later change is noticed to have moved it. mcnoose-dot-com's screenshots before and after every visual change are the second job. The model described only the second.

### 2. It fits the model without touching "meaning", if three things are kept apart

- **The levers**: which things can be varied. Colour temperature, decay, tearing. Choosing them is a statement about what dimensions the experience has. That statement can be made in words and agreed, so it belongs to the meaning in the model's ordinary sense. This is the "meta-design".
- **The values**: where the levers are set. These are the part of intent that never passes through language. They are found by hand and eye and kept as numbers.
- **The felt experience**: the lived thing. Outside the model, as it always was.

So language carries the structure and the jig carries the values. A control set without its values is a space; the intent is a point in it. That is my reading of "when the jig is out we're nowhere near the meaning we actually intend": the levers alone do not say where to stand.

This asks nothing new of the definition of meaning. It adds one sentence to the model: some of the intent reaches the work as values a person set, not as anything stated.

It also gives the consensus point a precise form. The two parties do not need to agree on what dusk feels like. They need to agree on the levers. The agent's job is to make the levers faithful; the person's is to set them. That is a division of labour which needs no shared understanding of the thing that cannot be said.

### 3. Not being able to get there is a finding about the meaning

Sculpting sometimes fails: no setting of the existing levers reaches the feeling. That is evidence the meaning is missing a dimension, and the remedy is a new lever, which is a change to the meaning. "It needs grime around the frame" is this. So the jig is also how the meaning grows, and the loop between playing and redefining is the co-creation Nic describes.

It is worth distinguishing from the other failure, where the lever exists and behaves wrongly. That one is an unfaithful reading.

### 4. A third use: shaping a distribution

Nic's first description of a jig included dialling in "distributions or ranges". The two uses above both end at a point: a value, or a configuration. In generative work the thing being shaped is the set of possible outputs: how often a trait appears, how wide a range runs. generative-morphology's new-seed button with locks is this use, and its weight tables are what gets shaped.

It needs something the other two do not. A distribution cannot be judged from one sample, so the jig has to show many at once.

### 5. A lever acts on the meaning, in the meaning's units

The helpful levers in mcnoose-dot-com are quantities of the room: light in kelvin, sun elevation in degrees, sizes in centimetres, an amount of decay. None is a quantity of the drawing code. One lever then changes every surface coherently, because the change goes through the room. A lever on the reading (the opacity of one surface's highlight) would allow scenes the room could not produce. That project's rule "never paint highlights or shadows by hand" is the same thing said about code.

This is the faithful-reading point seen from the control side. Proposed as the main criterion for what belongs in a jig, beside the one generative-morphology already has (varying it visibly changes the form).

### 6. Most of what makes a jig good is underneath it

The panel is a library. What makes it usable is a set of properties of the thing it drives:

- **Repeatable**: the same settings give the same result. Needed to scrub, to return to a state, and to say "this one".
- **Local**: a control changes only what it governs. Otherwise the effect of a move cannot be attributed.
- **Continuous**: a small move gives a small change. A control that jumps cannot be dialled by feel.
- **Live**: the result arrives fast enough to stay in the loop. mcnoose-dot-com renders its wallpaper live in development and bakes it for production, which is this property paid for.

The first two are laws in generative-morphology (RFC 001 there: "a control changes only what it governs, the scrubber shows the same frame for the same time"). The third and fourth I have not seen written down in the projects.

So choosing a jig as part of the checking strategy is an architectural commitment. This is why it belongs in the first conversation of a project.

### 7. Controls end differently depending on the use

- In the first use a control settles on its own, and can then leave the panel.
- In the second, controls settle as a set, because they interact. Hiding one while its neighbours still move can be a false settlement. What needs keeping is the whole configuration, named, so there is something to return to and compare against.
- At 200 controls the working level has to rise. generative-morphology's principle 5 already has the device: a macro that drives several parameters along independent curves and stays inspectable. "Decay in general" is a macro over grime, stains and tears.

### Words used here

*Lever* for a jig control (Nic's word). *Calibrating*, *sculpting* and *shaping* for the three uses. None is in the glossary.

## Where this would land if accepted

- [model.md](../notes/model.md): rewrite jig-is-narrow as a fuller claim; adjust the person-side bullet in drift-is-the-game so it does not describe the jig only as a checker; add the sentence from proposal 2.
- [practices.md](../notes/practices.md): add the lever criterion and the four properties as candidates; note in settled-controls-leave-the-jig which use it applies to.
- [GLOSSARY.md](../GLOSSARY.md): lever, if kept.

## Open questions

1. Are calibrating and sculpting two uses or two ends of one? Nic called the second "a specialization of the first", then said it is different.
2. Is shaping a distribution a third use, or outside what he means by a jig?
3. Does proposal 2 keep enough? It deliberately leaves out his "factory for meaning" thought, on his own caution.
4. Who chooses the levers? If the agent proposes them, it is proposing the dimensions of something it cannot perceive.
5. Can an agent make any use of a jig, or is it only for the person?
