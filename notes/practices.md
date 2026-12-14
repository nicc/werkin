# Practices observed in existing projects

Approaches already established in four source projects, extracted on 2026-12-10. This file is the repository of practices ([outputs.md](outputs.md)): the scaffold draws on it, a practice is revised here after projects have used it, and it can be explored.

**How to read an entry.** The opening statement is quoted or closely paraphrased from the source. *Seen in* gives the files, as paths under `~/source/play/`. *Serves* links to the idea in [model.md](model.md) the practice acts on. *Cue* is the situation that makes it relevant. *Varies* is what changed between projects.

**Rule or candidate.** An entry opens with one of two words, and that word is its standing. A **Rule** is a practice carried into a new project where its cue applies. A **Candidate** is worth trying and not yet decided; it is followed by what keeps it from being a rule. How often a practice has been seen is evidence, recorded under *Seen in*, and does not set the standing. An entry starts with the standing it has in the project it came from: written there as a principle or ground rule, it is a Rule here.

**What is inference.** The grouping, every *Serves* and every *Cue* were inferred when the practices were extracted. The entries have not been reviewed one by one (werkin-pnd), and whether *Serves* does any work is untested (werkin-l7u). Nothing here is adopted for werkin itself.

**Sources read.** generative-morphology (GM), synesthetica (SYN), mcnoose-dot-com (MCN), mpc-stumbler (MPC): PRINCIPLES.md, CLAUDE.md, glossary heads, `rfcs/README.md`, `specs/README.md`, `docs/learnings/README.md`, GM RFC 001, GM `.github/pr-review.md`, SYN `docs/testing.md`, SYN `packages/engine/src/lenses/README.md`, the bd memories of each. Not read: see werkin-xwt.

MPC was set up from GM on 2026-11-15, so agreement between those two is one decision carried over, not two independent ones. SYN (from January 2026) and MCN (from October 2026) are independent of both.

---

## Shared vocabulary

### glossary-in-our-usage

**Rule.** A glossary of terms "as we use them in this project", not their full breadth. Restate loose terms in glossary language, ask when a term is ambiguous, propose a definition before using a new one. Words from the domain keep their domain sense ("a node is where leaves attach, not a tree-data-structure node"). Close ideas get a "words to keep apart" note, reworked together when a real collision turns up, not one at a time.
**Seen in.** GM `GLOSSARY.md`, `CLAUDE.md` (Use the glossary); SYN `GLOSSARY.md` plus a per-lens glossary; MPC `GLOSSARY.md`.
**Serves.** [contexts-artifact-ceremony](model.md#contexts-artifact-ceremony): the cheapest shared artifact.
**Cue.** The same word is used a second time in a slightly different sense; a domain word is about to become an identifier.
**Varies.** Which domain's sense wins (botanical, musical). SYN splits project terms from visual-element terms.

### proposed-and-undefined-terms-are-marked

**Rule.** A term new in an RFC that has not been reviewed is marked *(proposed, RFC NNN)*. Central words with no agreed meaning are listed as "not yet defined" and kept out of specs, parameter names and code. Retired terms are named, and in SYN the spec check fails on them.
**Seen in.** GM and MPC `GLOSSARY.md`; SYN `GLOSSARY.md` (retired: grammar, ruleset), `CLAUDE.md` (Specs).
**Serves.** [drift-is-the-game](model.md#drift-is-the-game): shows which words are still moving.
**Cue.** The project's central idea is named by a word nobody has defined ("groove", "very drunk").
**Varies.** werkin began with marks of this kind on terms and on claims, and dropped them on 2026-12-12 for review by pull request. The text was changing every round and the marks went stale faster than they were read.

### structural-terms-are-drawn

**Rule.** A glossary term that names a structure is shown in a labelled diagram in the glossary. Two sets: the thing as it is seen, and the thing as the model composes it. One diagram showing several terms and how they nest is preferred to one per term. Diagrams are in the register of the work, with clarity first. A definition and its diagram change in the same commit. Reason given: "A structure described only in words gets read differently by each of us."
**Seen in.** GM principle 8, `GLOSSARY.md` (Diagrams), `docs/diagrams/`; SYN `docs/vocabulary/chords/` (one SVG per chord shape, with an interactive page).
**Serves.** [meaning-and-readings](model.md#meaning-and-readings); [drift-is-the-game](model.md#drift-is-the-game), intent side.
**Cue.** A structural term has been explained in prose more than once and is still read differently.
**Varies.** GM enforces it in PR review; SYN does it for the chord vocabulary only.

### several-representations-of-one-thing

**Rule.** Show the same content more than one way so that both parties have something to point at. "We'll build intermediate structures purely to have shared vocabulary to point at." A secondary representation says that it is secondary and which one wins when they disagree.
**Seen in.** GM principle 6; GM `docs/growth-algebra.md` (the laws of RFC 002 as figures, plain words and "what it gives the work", headed as a reading aid that "adds nothing to the RFC and is not canonical"); SYN `lenses/README.md` (ASCII diagram, then SVG snapshot, then metrics, for one lens).
**Serves.** [meaning-and-readings](model.md#meaning-and-readings).
**Cue.** A formal statement is correct and one of us cannot yet use it.

## Deciding

### principles-are-checkable-constraints

**Rule.** Principles are constraints, not aspirations: each is "stated plainly enough to check code against". Numbered with permanent ids in order of adoption, so they can be cited in commits, issues and lint rules. Short: one that needs a paragraph is probably two, or not ready. A violation must be explicit, intentional and justified. They are written together and deliberately, never inferred from what looks or sounds good. A principle is adopted when the project's owner approves its text; candidates wait in bd.
**Seen in.** GM, SYN, MPC `PRINCIPLES.md`; imported into each `CLAUDE.md` with `@PRINCIPLES.md`.
**Serves.** [drift-is-the-game](model.md#drift-is-the-game): a principle is written in the form a checker can use.
**Cue.** A decision is about to be made by taste for the second time.
**Varies.** GM and MPC split software, workflow and design principles; SYN has one list and adds anti-principles. MPC has none adopted.

### rfc-then-spec

**Rule.** An RFC explores a design before it is decided and is rationale: it goes stale and is never canonical. Once approved, the decision moves into a spec, or into PRINCIPLES.md, and that is what the code must match. A code change that affects specified behaviour updates the spec in the same commit. Unspecified means undecided: say so and ask. Lifecycle: Draft, Discussion, Accepted with a pointer to where the decision now lives, Rejected or Superseded and kept. One concern per RFC; a new idea that changes another draft's subject edits that draft.
**Seen in.** GM and MPC `rfcs/README.md`, `specs/README.md`; SYN `CLAUDE.md` (Specs and RFCs), twelve RFCs, fifteen specs.
**Serves.** [drift-is-the-game](model.md#drift-is-the-game): says which document is allowed to drift and which is not.
**Cue.** A design conversation has produced a decision worth holding the code to.
**Varies.** The RFC sections. Both keep Summary, Motivation, Judgement calls, Principles check, Design, Parameters, First slice, Alternatives, Open questions.

### judgement-calls-kept-apart

**Rule.** In an RFC, choices that change what is seen or heard are listed separately from open technical questions, each as a question about the form with a recommendation and what the recommendation gives up, "so that a choice about the form isn't settled as a technical detail".
**Seen in.** GM and MPC `rfcs/README.md`.
**Serves.** [drift-is-the-game](model.md#drift-is-the-game), intent side: keeps the person's decisions where the person will see them.
**Cue.** A design has a default that someone will feel.

### experience-before-design

**Rule.** Before designing a control or behaviour, describe what the person does and perceives, in order. If that cannot be written, the intent is not known yet: ask. RFC summaries start with what someone using the work will notice; commit messages lead with the product change.
**Seen in.** MPC `CLAUDE.md` (ground rule), `rfcs/README.md` (The player's experience); GM `rfcs/README.md` (Summary); SYN `CLAUDE.md` (commit messages); the owner's user-level agent instructions.
**Serves.** [contexts-artifact-ceremony](model.md#contexts-artifact-ceremony): speak in intent, read in implementation.
**Cue.** Experience, feel or flow language, especially repeated.

### meaning-before-representation

**Rule.** Conal Elliott's denotational design. For each type, state a meaning (a mathematical object simpler than the code), a meaning function onto it, and each operation by what it does to the meaning. Two values are equal when their meanings are. Laws are derived from the meaning and tested with property tests over generated inputs, never assumed. Equations that look as if they should hold and do not are recorded with their smallest counterexample and a test that expects failure. A convention filling a gap ("in canonical order", "drawn once") is a sign the meaning was never stated. Representation is plain data with an evaluator, so it can be compared, generated and inspected.
**Seen in.** GM principle 7, `rfcs/rfc_001_meaning_first.md`, `rfcs/README.md` (Order of work), `src/testing/laws.ts`.
**Serves.** [meaning-and-readings](model.md#meaning-and-readings).
**Cue.** The domain has things that combine, and behaviour is being hoped for that could be a law.
**Varies.** Weakened in MPC to "state the invariants the design must hold, each with the test that checks it": the same idea without an algebra. GM itself reached its algebra on a second pass, so "before" describes the order within a design once a meaning exists, not the order in which the project found one.

### compute-claims-before-agreeing

**Rule.** When a design makes a checkable claim, compute it against the real constants before agreeing to the design; a throwaway script is usually enough. "Specific prose feels verified; it isn't." Prioritise the claims that justify the design. Quantitative claims in an RFC say how they were computed or are marked unverified.
**Seen in.** SYN principle 8 (At design time too; RFC 012 had three claims that a script found to be the opposite); GM and MPC `rfcs/README.md` (Design).
**Serves.** [drift-is-the-game](model.md#drift-is-the-game): catches drift between a design and its own premises before code exists.
**Cue.** A design document contains a number, a threshold or "this will be visible".

### first-slice

**Rule.** An RFC names the smallest thing to build that can be looked at or listened to and that tests its claims, what it leaves out, and what looking should tell us. A design that cannot be tried in a slice is probably two RFCs. Prefer the smallest runnable slice to another document.
**Seen in.** GM and MPC `rfcs/README.md`; SYN `lenses/README.md` (Incremental building). GM's bd memory `ideas-ahead-of-code` (2026-11-13) asks for the smallest runnable slice over another document. It followed one long design session in which the algebra was found, and the slice has since been built. It marks the point where design was done, not a rule against designing first.
**Serves.** [drift-is-the-game](model.md#drift-is-the-game), intent side: gets something in front of the person early.
**Cue.** A second document is about to be written before anything runs.

### two-cases-it-shows-alike

**Candidate.** When someone says a report, a dashboard, a summary or a brief is sufficient, try to build two cases that it would show identically and that call for different treatment. If the pair can be built, show it to the person who owns the decision before changing anything.
**Not yet a rule because.** No project here has used it. It is the main recommendation of a formal study ([prior-art.md](prior-art.md#distributed-cognition)), which measured no team.
**Seen in.** Not yet seen in the source projects.
**Serves.** [the-first-conversation](model.md#the-first-conversation): "What can I not see?", in a form that can be carried out.
**Cue.** "That should be enough context", or a handoff is about to be written.

### say-what-the-brief-did-not-settle

**Candidate.** When an agent turns a short brief into something longer (a specification, a plan, an implementation), it hands back with it a list of what the brief did not settle and how each point was settled: what it assumed, what it decided, and what it left open. The list covers all of them, not the ones the agent judges important.
**Not yet a rule because.** No project here has used it in this form. Whether an agent can list what it added, and whether a person can bear the length of the list, are both untested (werkin-dkf, werkin-8xi).
**Seen in.** Not yet seen in the source projects. The nearest is [propose-before-building](#propose-before-building), which puts a plan in front of the person before the work and does not ask what the plan added.
**Serves.** [elaboration-adds-meaning](model.md#elaboration-adds-meaning): what was added has to reach the person.
**Cue.** A short requirement is about to become a long artifact, or just has.

### trial-with-a-review-date

**Candidate.** A new process requirement is adopted on trial, with the date, the condition for reviewing it and the question the review will ask (did it catch anything the other checks did not), then kept, changed or dropped.
**Not yet a rule because.** It has been used once, on one requirement, and that trial has not reported. It is the obvious route from candidate to rule for the entries in this file.
**Seen in.** GM `rfcs/README.md` (worked example in Meaning and laws, on trial since 2026-11-13).
**Serves.** Applies [drift-is-the-game](model.md#drift-is-the-game) to the process itself.
**Cue.** A practice is being added because of one incident.

## Finding the meaning

### low-fidelity-readings-develop-the-language

**Candidate.** When the work is design-led and the meaning is still being developed, make readings at deliberately low fidelity and raise the fidelity in steps. The purpose is to develop a language, not to keep implementations cheap. As recalled afterwards: "The low fidelity of the representation was important. It was helpful."
**Not yet a rule because.** It was done deliberately once, and its general form is stated here for the first time.
**Seen in.** SYN: Unicode, then SVG, then HTML Canvas, then WebGL (as recounted). In the repo: `lenses/README.md` (ASCII diagrams for intent, then SVG snapshots), SVG prototypes of the progression clock in April 2026 before the WebGL version, an `AsciiRenderer` kept on its own branch (`renderers/README.md`).
**Serves.** [finding-and-using-meaning](model.md#finding-and-using-meaning); [the-first-conversation](model.md#the-first-conversation).
**Cue.** The project's central words are not defined yet and the output is perceptual.

## Checking against the implementation

### toolchain-enforces-principles

**Rule.** Where a principle can be enforced by the compiler or lint, it is, and each lint rule block names the principle it encodes. Enforced rules "need no separate checking". Typical: import boundaries between modules, bans on ambient randomness and clocks in pure code, no skipped tests. An exemption gives its reason and cites the bd issue that removes it.
**Seen in.** GM and SYN `CLAUDE.md` (Enforced by the toolchain), `eslint.config.*`; MPC lists it as planned, not set up.
**Serves.** [drift-is-the-game](model.md#drift-is-the-game), machine side.
**Cue.** A principle has been violated once by accident.

### spec-references-are-checked

**Rule.** A script fails the build when a spec refers to a path or type that does not exist. The limit is stated next to it: it does not check that the prose still matches behaviour, which is on whoever changes the code.
**Seen in.** GM, SYN, MPC (`check:specs`, `scripts/check-spec-refs.mjs`).
**Serves.** [drift-is-the-game](model.md#drift-is-the-game), machine side; also an instance of saying what a check does not cover.
**Cue.** The first spec is approved.

### tests-protect-behaviour

**Rule.** A test protects a behaviour: it survives a retune of a default and fails when the behaviour breaks. Import tunables, never retype them. Assert properties (orderings, bounds, ratios) over values. Defaults are checked in one place. Every test must be able to fail.
**Seen in.** SYN `docs/testing.md`; GM and SYN `CLAUDE.md` (Tests).
**Serves.** [drift-is-the-game](model.md#drift-is-the-game): keeps the machine-side checker from blocking the intent-side one. Values tuned in a jig would otherwise break tests on every retune.
**Cue.** There is a jig, or any value that is tuned by eye or ear.
**Varies.** Whether a snapshot is a test. SYN says no: its SVG snapshots are review artefacts, kept out of `npm test`. That is not taken as a general line here: checking that a particular reading represents the meaning correctly can be worth a test, most of all when that reading is central to the experience. The projects already have snapshot tests in two forms that survive a retune: goldens for contract and protocol shapes "compared on the fields that matter" (SYN), and a byte comparison of every procedural surface between the working tree and a git ref, used as the gate when optimising drawing loops (MCN `npm run identity`). The form that does fight a jig is a stored image of tuned output, which fails on every retune and says nothing about behaviour.

### independent-review-without-the-conversation

**Rule.** A change is reviewed by a separate agent that has the work and a written description of it, and not the conversation that produced it. The description therefore carries what the conversation decided: intent, behaviour changes, pertinent principles and specs, decisions and deliberate exceptions. The review is advisory. Its observations are evidence and its interpretations are claims to check. Stop when a round raises nothing worth acting on, or after three. Never drop a finding silently. If the review is noisy, edit its brief.
**Seen in.** GM and SYN `CLAUDE.md` (Finishing work), `.github/pr-review.md`, `.github/pull_request_template.md`; SYN bd memory `analyst-findings-filter`; MPC, conditional on a remote.
**Serves.** [contexts-artifact-ceremony](model.md#contexts-artifact-ceremony): a review ceremony rebuilt for an agent, with the description as the artifact between two contexts.
**Cue.** A change is about to be called done.
**Varies.** Where it runs. In GM and SYN it is a GitHub Action on a pull request, which needs a remote, a protected branch and a token. It need not be tied to a repo host: running it locally as a workflow is a candidate, not yet tried. The rule above does not depend on which.

## Checking against intent

### form-affecting-values-live-in-the-jig

**Rule.** A parameter that visibly changes the result when varied is exposed as tweakable, with a unit, a default and a range, and never an inline literal. Curated over exhaustive: values that only affect numerical stability or performance stay as named constants with units in the name. Related parameters can be bundled into a macro, and a macro stays inspectable. Parameters can be locked while the rest are re-drawn.
**Seen in.** GM principle 5, `CLAUDE.md` (Code conventions), glossary (jig, lock); SYN principle 7, `docs/tunables.md`; MCN `CLAUDE.md` (Constants: about 200 values in `src/config.ts`, a dev panel whose save rewrites them in place) and README ("Most of the design happened this way"); MPC glossary ("found by ear in the jig").
**Serves.** [finding-and-using-meaning](model.md#finding-and-using-meaning); [drift-is-the-game](model.md#drift-is-the-game), intent side.
**Cue.** A value is being chosen by describing how it should feel.
**Varies.** Tweakpane in GM, lil-gui in MCN, a manifest-generated panel in SYN. MCN writes tuned values back to source; GM does not say. Whether MPC builds one is open.

### settled-controls-leave-the-jig

**Rule.** By default a jig lets a control be hidden once its value is settled. The value is kept and the control can be brought back and changed again. The purpose is to limit how much is in front of the person at one time. "Deprecate" is the wrong word for it: nothing is being retired.
**Seen in.** Not built yet. The need is from MCN, which reached about 200 controls. Its panel groups them into folders that start closed (`src/dev/panel.ts`) and has no way to put a settled one away.
**Serves.** [finding-and-using-meaning](model.md#finding-and-using-meaning): keeps a reading made for discovery usable as the project grows.
**Cue.** A value has been tuned and left alone for a while; the panel needs scrolling.

### replay-beside-the-jig

**Rule.** A jig works statically. Where the thing being tuned responds to input in real time, the person cannot operate the jig and produce the input at once, so the jig is paired with a way to replay input.
**Seen in.** Not built yet. Nearest cases: MCN's dev panel has a replay control for the loading drawing, with a simulated load time; SYN tests beat detection against simulated MIDI (principle 8). Neither is recorded input replayed under a jig.
**Serves.** [the-first-conversation](model.md#the-first-conversation). Depends on [determinism-by-seed](#determinism-by-seed).
**Cue.** The output depends on live input: playing, dragging, audio.

### every-stage-is-inspectable

**Rule.** Every stage of the pipeline is visible to both parties, not only the final output. Feedback has an unambiguous channel: point at a specific structure, not describe it in words. That needs stable ids and provenance on what is generated. "We invest in tooling for this when the alternative is guessing what the other means."
**Seen in.** GM principles 2 and 6, `CLAUDE.md` (stable ids); SYN `CLAUDE.md` (entity ids stable).
**Serves.** [meaning-and-readings](model.md#meaning-and-readings); [drift-is-the-game](model.md#drift-is-the-game), intent side.
**Cue.** Feedback is being given as "the third one from the left, sort of".

### determinism-by-seed

**Rule.** Generation is a pure function of explicit parameters and a seed. No ambient randomness, no wall clock. "Makes a specific output reproducible and bugs reportable." Learnings record their seeds and parameters.
**Seen in.** GM principles 1 and 3; SYN `CLAUDE.md` (Determinism); MPC `CLAUDE.md` ("the same input at the same bar gives the same output").
**Serves.** Precondition for the jig, for inspection and for look-at-it: without it there is no fixed thing to point at.
**Cue.** Anything generative or randomised, before the first rule is written.

### look-at-it

**Rule.** A change that can affect what is seen or heard is checked by looking or listening, at the inputs that exercise it, before it is called done. Screenshots before and after every visual change. A passing automated check says the thing is safe, not that it is right.
**Seen in.** GM `CLAUDE.md` (Look at it; the run skill); MCN `CLAUDE.md` (`npm run shots`); MPC `CLAUDE.md` (Listen to it).
**Serves.** [drift-is-the-game](model.md#drift-is-the-game), intent side.
**Cue.** The output is perceptual.

### simulation-for-feel

**Rule.** When behaviour is hard to describe or predict, build a diagnostic simulation with realistic input, log internal state and decision points, and analyse the output together before proposing changes. It "gives agents a feedback loop that doesn't depend on a human describing how something feels".
**Seen in.** SYN principle 8, `lenses/README.md` (Simulation metrics).
**Serves.** [drift-is-the-game](model.md#drift-is-the-game): moves part of the intent-side check to where the agent can run it.
**Cue.** The second round of "it still feels wrong" with no new information.

### aesthetic-register-is-a-requirement

**Rule.** Look and feel get the same rigour as function. Communicate in felt terms first, then mechanism. Name register conflicts early and do not split the difference. Expect many rounds.
**Seen in.** MCN `CLAUDE.md` (Aesthetics are the product); GM principle 8 (diagrams in the register of the work); the owner's user-level agent instructions.
**Serves.** [a-sign-not-the-thing](model.md#a-sign-not-the-thing): the part of intent that is least capturable in symbols gets the most iteration.
**Cue.** "Make it feel like X."

## Working agreement

### propose-before-building

**Rule.** For anything non-trivial, describe what and how, then wait for approval. Trivial fixes and research do not need it.
**Seen in.** GM, SYN, MPC `CLAUDE.md`.
**Serves.** [the-meaning-has-to-be-written-down](model.md#the-meaning-has-to-be-written-down): a reading shown back before the work starts, which is the evidence that has to be asked for with an agent. Possibly part of the answer to what plays the commitment role (werkin-ynj).
**Cue.** Always on.

### plain-register

**Rule.** No hype in docs, comments, commits or issues. Say what a thing does, looks or sounds like ("branch angle narrows as order increases", not "elegant cascading fronds").
**Seen in.** GM, SYN, MPC `CLAUDE.md`; PR review briefs.
**Serves.** [drift-is-the-game](model.md#drift-is-the-game): a plain description can be checked against the thing.
**Cue.** Always on.
**Varies.** The example sentence, which is rewritten in the project's domain.

### exists-versus-planned

**Rule.** Be precise about what exists and what is planned. A "Planned, not set up" section lists what does not exist yet "so no one assumes these exist". Empty sections say they are empty.
**Seen in.** GM and MPC `CLAUDE.md`; MPC `PRINCIPLES.md` ("None adopted yet"); SYN `docs/testing.md` (What we don't have yet).
**Serves.** [drift-is-the-game](model.md#drift-is-the-game): the instructions are a representation too, and this is how theirs is kept honest.
**Cue.** A project file is being created before the thing it describes.

### work-and-memory-in-bd

**Rule.** Work and persistent notes are tracked in bd. No TODO, plan or memory files. Discoveries (spec gaps, surprising behaviour) are filed as issues when found, then the project's owner triages.
**Seen in.** GM, SYN, MPC, MCN `CLAUDE.md`; adopted in werkin on 2026-12-10.
**Cue.** Always on.

### learnings-are-records-not-rules

**Rule.** A spike gets a dated write-up: the question, what was tried (with enough to reproduce it), what was seen (observations kept separate from interpretation), what it changes. A learning that should constrain the work goes through an RFC.
**Seen in.** GM, MPC `docs/learnings/README.md`; SYN `docs/learnings/` (two write-ups).
**Serves.** [drift-is-the-game](model.md#drift-is-the-game): separates what was found out from what was decided.
**Cue.** Something was tried in order to find out.

### vision-keeps-the-first-statement

**Candidate.** VISION.md keeps the idea as first stated, quoted unedited, and a "What followed" section written by the project's owner once the idea has been challenged and has moved.
**Not yet a rule because.** It was tried in GM and it is not known whether it generalises. What appeals in it is a light decision record for the vision, without the weight of a full ADR.
**Seen in.** GM `VISION.md` ("a half-formed idea functioned well as inspiration but loose attachment to it in the right places resulted in a different but hopefully better approach"); MPC `VISION.md`.
**Serves.** [drift-is-the-game](model.md#drift-is-the-game): records the intent the project drifted from, on purpose.
**Cue.** The first message of a new project.
**Varies.** SYN's vision is a structured product statement with no first-statement section.

### platform-facts-are-constraints

**Rule.** Facts about the host platform are recorded apart from the principles, with the date and source they were read from, and marked where unverified. "They are constraints, not choices."
**Seen in.** MPC `CLAUDE.md` (Platform rules), glossary (Platform terms).
**Cue.** The project runs inside someone else's system.

### breaking-changes-are-fine

**Rule.** No shims, aliases or deprecated paths unless asked.
**Seen in.** GM, SYN, MPC `CLAUDE.md`.
**Cue.** Solo project with no external consumers.
**Varies.** MPC adds an exception: once a project has been saved with the plugin, parameters are append-only.

---

## Not extracted

Seen and left out as specific to one project, pending werkin-pnd: MCN's token-efficiency rule, its "done = committed + pushed" rule; SYN's "observation over synthesis" and "perceptual honesty" (design principles about the product, though both read like claims about representations in general); SYN's interaction postures.
