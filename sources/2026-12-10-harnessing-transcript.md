# Harnessing: conversation transcript, 2026-12-10

Context: Nic is building a knowledge base of ideas about agentic engineering and engineering practice in general. Nic riffs freeform from multiple angles; Claude listens and synthesizes into one coherent, communicable model.

---

## Nic (11:50)

Okay, so I want to essentially build a little kind of knowledge base around some of my ideas about agentic engineering, but also just engineering practices in general, sort of predating, the LLM toolkit. And it's just a place for me to sort of like throw ideas and start to present some kind of coherent, like sort of, I guess, structural model for what we're all doing here. I want to be able to just riff and freeform and like, talk. And I'd like your help to synthesize and sort of kind of compact everything into a unified model, because I'm going to be coming at it from multiple angles, and that's important. You'll see why when we talk about it. But yeah, the main thing I'm asking of you is to hear me ramble and help me synthesize that into a kind of coherent model that's easy to communicate and helpful. All good?

## Claude

All good, I'm in. Ramble away from whatever angle you like. I'll collect the threads, point out where angles converge or contradict, and keep building a unified model you can communicate. When it starts taking shape, I can keep a living write-up of it too.

## Nic (11:53)

Okay, so I was chatting to my good friend Brandon last night, and this idea came up that the kind of more effective ways to do stuff at the moment generally entail building some kind of a midpoint representation between the actual implementation that you would hold and the sort of like context that we're bringing to it, the intent and the experience that we're bringing into it from our side. You know, classically, you might think of that as a kind of product owner engineering relationship, but that's reductive. So this idea of the midpoint model is very interesting because it also sort of covers a something that I thought about in terms of like traditional software engineering processes and practices. Typically, the ceremonies serve to bring together multiple contexts. Each person, or sort of, if you know the pigs and chickens thing, like every sort of pig in the room is representative of some kind of context space. And the ceremonies typically serve to sort of transfer context and information between them, also typically through an artifact. So there's the what context is being represented. The ceremony is the sort of mechanism or the mechanics whereby we transfer an artifact representing the kind of midpoint knowledge between those two context spaces. So you can see where I'm going with this now, I think. We're doing the same thing here. It's just a very different relationship and it's less linear in its flow. You know, we're not kind of orchestrating to such a great degree the sequence of contexts that need to be involved in exactly how they're doing it. You know, there's less consensus. It's like a very different thing. But it's also a kind of midpoint representation, which is very interesting if you think about it like semantically or like through semiotics and science systems. Because the thing it needs to do is project meaningful information, knowledge from both contexts onto the same artifact such that both remain coherent, which is kind of, so that's a good user story, right? To be able to speak in terms of human intent and to read in terms of implementation, both should be possible and coherent. So yeah, that's sort of the kind of starting point of what I wanted to sort of get down as like a foundational element, I guess. So let me pause there. I would love to hear any thoughts, where you disagree, where you would push, what you think is worth digging into, and any prior art I should know about.

## Claude

I think the triad is solid: **contexts**, an **artifact** that both can read, and a **ceremony** that moves it. The fact that it describes both sprint planning and prompting an agent is a good sign it's structural.

**Where I'd push**

- **"Midpoint" may be the wrong geometry.** It implies two ends of a line, but ceremonies often join several contexts. A hub or "narrow waist" might fit better. It's also not halfway. It's a lossy projection from each side, and the interesting question is which losses are tolerable.
- **The artifact doesn't hold the meaning.** It's only coherent against what each reader already knows. I'd say the ceremony exists to repair that gap, not just to transfer the artifact. So what's changed with agents may be the cost of ceremony, which is now near zero and continuous, not the structure.
- **The relationship is asymmetric.** For a person, the artifact supplements their context. For an agent, the artifact more or less is its context, rebuilt every time. That raises the bar on what the artifact must carry.
- **Coherence needs a test.** Your user story is almost exactly the promise of BDD and model-driven engineering, and both mostly failed through drift: one side stopped reading, or the midpoint and the code diverged. What keeps both projections honest?
- **Ceremonies do more than transfer context.** They also create commitment, which is the whole point of the pigs. "Less consensus" deserves digging: what plays the commitment role with an agent?

**Prior art**

- **Boundary objects** (Star and Griesemer, 1989) is the closest match: artifacts flexible enough for each community's use, robust enough to keep one identity. Galison's **trading zones** adds the pidgin language angle.
- **Domain-driven design**: ubiquitous language, bounded contexts, context maps.
- **Specification by Example and BDD**, as the cautionary tale.
- **Naur, "Programming as Theory Building"**, the strongest counterargument: the theory lives in heads and no artifact fully captures it.
- **Bidirectional transformations (lenses)** and **compiler IRs**, as formal versions of two views kept consistent.
- **Peirce's sign triad** for your semiotics angle: one sign, two interpretants.

I'd dig into the asymmetry and the drift question first, because I think those are where the agentic case differs from the old one.

## Nic (12:01)

Yes. Okay. So I should maybe clarify. I don't mean midpoints exactly in geometric terms, and I'll kind of unpack what I mean by that sort of midpoint artifact in the agentic loop. I'm thinking more things like jigs or mathematical representations of some of the core kind of problems in the domain, where we can speak together in a shared understanding and re-represent that in multiple ways, including an interface. There's something that you can inspect, like a jig for me to play with. So there's like. What I mean by this midpoint is not a midpoint, it's just an abstract space between us where we can meet meaningfully. And meaningful meaning, yes, like having the right trade-offs about lossy projection, like cost asymmetries, how much effort it is respectively on each side, all of that kind of stuff. I'm with you there. I recently, just as an aside, got into Henri Bergson and his idea of a symbolic representation being distinct from a lived representation. The lived thing is sort of like the lived thing is an infinity, and the symbolic representation can only ever be a kind of asymptotic approximation of infinity. So all of that is kind of in my view when I say things like midpoint. I really don't mean the actual geometry. Anyway, so yeah, also actually that idea of the kind of artifact not holding the meaning, that's the same. I also don't believe that. I've kind of gotten into semiotics and semantics, and like I said, Bergson, and so it's not. I don't mean it specifically in the literal sense. So those artifacts that I say convey meaning, they're signs, symbols for things that have to hold meaning in the respective contexts, and it isn't the actual thing. It will never be the actual thing, but that's not what we're trying to achieve. What we're trying to do is move the problem into a different context space, meaning a different computation on it, a different mentality about how to approach the problem. Usually we have to split that apart in humans, but I think in your case, you can kind of hold more of that at a time. So that linear need is actually lessened. We still do things like reviews and like bring different mindsets to things and collaborate in like specialist ways. But it's sort of, you internalize that from my perspective. So it's not a linear sort of process anymore. Anyway, like I said, I'm rambling here a little bit, but just to say, I get you on all of that. I don't think we should sort of dig into the asymmetry too much, maybe, unless you feel strongly, in which case, please ask. Drift question. What's the drift question? Let me just have a look. Oh, drift the BDD. Okay, cool. What keep both projections honest? Oh, interesting. Okay. Yeah, I mean, that kind of stuff I would say is the key problem, which is sort of, I'm wondering if I should have stopped here. No, let me just start again on the drift thing. Okay, so with respect to the kind of midpoint drift, if you want, midpoint, if we call it that, the drift, I think that's the kind of at the heart of the problem. What happens when it drifts? It's like that's a big part of the game. So there we see things like static analysis to make sure that we're not breaking architectural rules, because the architecture is that kind of a midpoint representation. We need a better word for that. Please feel free to suggest it. So you can enforce it structurally using specific tools, and you can design your model to lend itself towards verification. And that's the thing we do. That's the puzzle, right? It's I kind of see that as the game, not that we need to have an answer for it. But yeah, what do you think?

## Claude

That clears it up, and I'm happy to drop the asymmetry.

**On the name.** You're describing two things, and I'd name them separately. There's the abstract space where we meet, and there are the concrete handles on it: a jig, a formal model, an interface, a set of architecture rules. I'd call the space **common ground**, which is Herbert Clark's term for exactly this in linguistics, and keep **jig** for the handles, because it's your word and it's a good one. Each jig is a view onto the ground, never the ground itself, which fits your Bergson point.

**On drift.** I agree it's the game, and I'd go one step further: drift is the default state, not a failure. The lived thing keeps moving and the symbols stay still. So the model shouldn't ask "how do we prevent drift" but "how cheaply can each side notice it and repair it."

That suggests a structure I think is worth keeping:

- **Drift has two directions, and each needs its own checker.** Ground against implementation is checked by machines: types, static analysis, architectural fitness functions, property tests. Ground against intent can only be checked by you, and the jig is how. You play with it and feel whether it's still the thing you meant.
- **This explains why BDD failed.** Its human-side check was reading prose specs, which is expensive and dull, so people stopped. A jig makes that check cheap and even enjoyable.
- **So you pick representations for checkability, not just expressiveness.** That's your "design the model to lend itself to verification," stated as a principle.
- **Drift is also a signal.** Sometimes the implementation is right and the ground is stale. A good loop lets either side win.

**More prior art**

- **Fitness functions** from *Building Evolutionary Architectures* (Ford, Parsons, Kua): architecture as executable checks.
- **Bret Victor's explorable explanations** and "Up and Down the Ladder of Abstraction": the best thinking on jigs.
- **Donald Schön's "conversation with the materials"** in *The Reflective Practitioner*.
- **Lightweight formal methods** (Alloy, TLA+) for the mathematical representation angle.
- **Korzybski's map and territory**, a cousin of your Bergson point.

One question to carry forward: what makes a good jig? I suspect that's where the practical advice in this model will come from.

## Nic (12:08)

Great question. I have a curve ball also. Let's move this to T3 Code. I'll still use you as model. Can you give me aa transcript of this whole thread to seed context there?

---

## Open threads to pick up

- What makes a good jig? (Nic: "Great question", not yet answered.)
- A better word for "midpoint". Claude proposed "common ground" for the space and "jig" for the handles; Nic hasn't reacted yet.
- What plays the commitment role with an agent, given "less consensus"?
- Parked at Nic's request: the human/agent asymmetry.
