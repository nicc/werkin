# RFC 003: Who needs which distinction, and when

Status: Discussion
Date: 2026-12-13

### Related

- [RFC 002](rfc_002_what_an_artifact_can_tell_apart.md): the lattice this builds on
- [model.md](../notes/model.md): the intent, contexts-artifact-ceremony, drift-is-the-game, the-first-conversation
- bd: werkin-47r (this RFC), werkin-l7u (whether the model selects practices)

## Summary

RFC 002 asks what one artifact can tell apart. It does not ask whether that is enough, for whom, or by when. This RFC asks those questions of a single decision: who acts, what they can see when they act, and what may happen afterwards.

It was written to test a larger proposal: that engineering is the design of a system of distributed cognition, where the work is to decide which distinctions must be kept, who must be able to make them, when they must be available, and who may forget the rest. The proposal comes from a formal study that starts from RFC 002 (the first item under References).

The proposal has two parts, and the reading separates them. As a way of seeing the work it holds: the thinking in a project is spread across people, agents and artifacts, and that includes working out what is wanted. As a claim that the arrangement can be calculated, it holds only for small cases in which every possibility and every acceptable action is already known. Section 7 gives those limits.

Sections 1 to 6 are the exact results the reading kept. Each is elementary, can be checked by hand, and has a public source. Most of them stay here as background. The last section says what each did for the model.

## 1. Enough for a decision

Keep $X$ from RFC 002: the set of ways the thing could be. A **decision** is a set $A$ of actions and, for each $x$, a non-empty set $G(x) \subseteq A$ of actions that are acceptable there. A reader sees $v(x)$, where $v : X \to V$ is an observation in the sense of RFC 002.

The reader can act correctly when there is a rule $p : V \to A$ with $p(v(x)) \in G(x)$ for every $x$.

**The condition.** Such a rule exists exactly when every class of things that $v$ cannot tell apart has at least one action acceptable for all of them. To check it: group the cases by what the reader sees, and in each group strike out every action that some case in the group forbids. If something is left in every group, $v$ is enough. If a group is left with nothing, that group is the reason it is not.

This is the exact form of the question RFC 002 section 5 leaves informal, "does it show enough?". Four things follow.

- **One right answer per case.** If each $G(x)$ has one member $q(x)$, the condition is that $q$ is a function of $v$. In RFC 002's order, $q \preceq v$.
- **More is still enough.** If $v$ is enough and $w$ tells apart everything $v$ does, $w$ is enough.
- **Checking pairs is not enough.** Take three cases that permit $\{a, b\}$, $\{b, c\}$ and $\{a, c\}$. Any two of them share an action. All three do not. A reader who cannot tell the three apart has no rule, and no pair of cases shows it.
- **There is no single least reading that is enough.** Take three cases that permit $a$, $a$ or $b$, and $b$. A reader who merges the first two is fine. So is one who merges the last two. A reader who merges all three is not. The two workable readings are not comparable, and what they have in common is not enough. So "which distinctions must be kept" has no one answer once a decision tolerates more than one action. What is determined is which cases can never be merged, and by the previous point that is necessary and not sufficient.

**The assumption.** The acceptable actions $G$ are taken as known. The condition starts after someone has said what each case calls for.

## 2. Two readers who cannot confer

Let two readers have observations $v_1$ and $v_2$, and suppose each must reach the same answer from its own observation alone. Then the answer is a function of $v_1$ and also a function of $v_2$. By RFC 002 section 1 it is a function of their meet.

So a common answer exists exactly when the meet is enough in the sense of section 1.

The meet merges two things whenever a chain connects them: the first looks the same as a second to one reader, the second looks the same as a third to the other, and so on. The chain can be any length.

**Example.** A task is finished, started and not finished, or not started. One reader can see whether it was started. The other can see whether it was finished. The answer must be yes when it is finished and no when it was not started. Either is acceptable in between.

| Case | First reader sees | Second reader sees | Acceptable |
|---|---|---|---|
| Finished | started | finished | yes |
| Started, not finished | started | not finished | yes or no |
| Not started | not started | not finished | no |

Each reader has a workable rule alone. The first says yes whenever the task was started. The second says yes only when it was finished. But the first reader cannot tell the top two cases apart, and the second cannot tell the bottom two apart, so any answer both can reach must be the same in all three cases. None is. Both readers can tell the top case from the bottom one. Checking only that pair misses the failure.

If the two can pool what they see, the question changes. Together they tell apart whatever the join does, and here the join separates all three cases.

**Where this is already known.** The meet of two partitions is Aumann's definition of common knowledge: an event is common knowledge at $x$ when it contains the class of the meet that $x$ is in. The join gives what is called distributed knowledge, which is what someone who had every reader's observation would know (Fagin, Halpern, Moses and Vardi, proposition 2.5.1).

**Common ground is not the meet.** The model's common ground is Clark's, and the two differ in three ways. Common ground is held by each party and can be wrong; the meet is a fact about observations. Clark's test is understanding "to a criterion sufficient for current purposes"; common knowledge is an unbounded chain of "knows that the other knows". And if the two notions were the same, two parties holding one shared artifact would have it as common ground in full, which the model denies. Halpern and Moses add that common knowledge of a new fact cannot be reached by messages whose delivery is not guaranteed. Each message adds one level. A reading shown back and accepted reaches two levels, which is what Clark's test asks for.

**Scope.** The result needs readers who cannot confer. A person and an agent in one conversation can. It applies where they cannot: two agents working in parallel, a live display and a later recovery, or two sessions of one agent, which share only what was written.

## 3. What has to be kept

Let the thing have states, let events change the state, and let $r$ be the answer that is needed. Write $F_s(u)$ for the answer after the sequence of events $u$, starting from state $s$.

A record kept from now can be asked for three things, each stronger than the last.

1. **Right now.** Keep $r(s)$.
2. **Right after any later events, from the record and the events alone.** Then two states may share a record only if $F_s = F_{s'}$: the same answers after every sequence. The least that can be kept is one value per distinct $F_s$. This is the Myhill-Nerode construction. In RFC 002's terms it is the join of the answer over every continuation.
3. **Identical to what a fresh derivation would produce.** Then the record itself is the thing to be reproduced. A record usually tells apart more than the answer does, so more has to be kept than in 2.

**Example.** An alarm sounds when at least two of the last three requests failed. Two histories each hold one failure: in one it is the oldest request and in the other the newest. They give the same count and the same silence now. After one more failure the second sounds and the first does not. The count is enough for requirement 1 and not for requirement 2.

Two consequences. What may be dropped from a handoff, a summary or a kept record is fixed by the questions it will be asked later. If those are not declared, nothing can safely be dropped. And "regenerate it" has two strengths, requirements 2 and 3. Requirement 3 is needed only when someone will compare the old with the new.

Hutchins supplies the informal half. Media differ in how long a representation lasts: a printed card for years, a setting on a dial for one approach, speech only while it is spoken. When something has to be available is part of what an arrangement has to settle.

## 4. What writing cannot supply

A brief is a function of what its writer knew when writing. A reader acts on the brief and on what it can see when it acts.

Suppose two cases were the same when the brief was written, look the same to the reader when it acts, and call for different answers. Then no brief separates them. Where each case has one right answer, this is the only way a complete brief can fail.

So a reader's failure has one of two causes. Either something known at the time of writing was left out, and a better brief would fix it. Or the cases diverged after the writing, and no brief could. The second needs something the reader can observe later, or a change in what is asked of it.

## 5. Evidence that shares a source

Suppose each check depends on some sources, such as a fixture, a definition of success, or an author. A bad source can make every check that depends on it say anything. Suppose at most $t$ sources are bad.

The right answer can be recovered exactly when, for every two cases that need different answers, some check that tells them apart is left after removing everything that any $2t$ sources touch. If something else says which sources are bad, $t$ replaces $2t$. This is the distance condition of coding theory: noticing an error needs less than locating it.

The usable part is the shape. Checks that share a source count once, however many there are. Two checks with separate sources that agree are evidence. When they disagree they do not say which is wrong, and that takes a third check or the meaning. The arithmetic needs a known bound on how many sources can fail and a complete list of what depends on what. No project has those.

## 6. Leaving a distinction to someone else

No party in a project tells apart everything. The literature on teams says when it is safe to leave a distinction to another party or to an artifact, and what is given up.

- **Conditions.** Wegner's account of memory shared between people: a person can drop the detail if they keep a label for it and know where it is held, if someone is responsible for it, and if the holder can be reached when it is needed. Faulty knowledge of where things are held lets items fall through.
- **Cost.** Hutchins and Seifert studied a navigation team that made many errors and caught almost all of them. The catching depended on members knowing more than their own job. A member who only passes a number on cannot notice that it is wrong.
- **In software.** Parnas's criterion for dividing a system is the same trade seen from the other side. A module hides a decision that is likely to change, and the others are better off not knowing it, because whatever a reader can tell apart it comes to depend on.

So this is a trade, not a permission. Less overlap means less to hold and fewer errors caught. For an agent the question runs the other way. An agent holds nothing between sessions, so the question is what has to be supplied again each time.

## 7. How far the proposal holds

As a way of seeing the work, the proposal needs no formal support, and none of the points below counts against it. They are limits on reading it as a method of calculation.

1. **Every result above takes the cases and the acceptable actions as known.** The study behind the proposal says so. The step before that, where what is wanted is still being found and a reading can change it, is distributed cognition too. A reading made in order to find something out is thinking done through an artifact, and often by more than one party. Kirsh and Maglio call such a move an epistemic action. But nothing formal here describes that step. The one bridge to it is a failure: two cases a reader cannot tell apart, shown to the person who owns the decision, are a reading that shows what to ask.
2. **Distributed cognition, in Hutchins's sense, is a way of describing work.** It takes the people and their artifacts together as the unit and observes what they do. The settings studied are settled and regulated. The properties that mattered there were often side effects nobody designed. Its authors wrote in 2000 that the research programme they describe, which is where design would come in, "does not yet exist". So the source supports the way of seeing and supplies no method of design.
3. **Nothing formal here distinguishes a person from an agent.** There are readers with different observations and different prices. What a person can perceive, and what an agent does with a silence, are outside it.
4. **Counts are not cost.** States, bits, rounds and messages count distinctions, with computation taken as free. RFC 002 section 2 still stands: there is no formal account of cost here.
5. **"Who may forget" is contradicted by its own sources** when stated as a goal. See section 6.
6. **No team was measured.** The study's numbers come from small constructed models, and several of its headline figures are properties of the construction.

## What this did for the model

This RFC is in Discussion, so these say what it would do.

- **Introduced.** The opening line of the intent: engineering is distributed cognition. It is taken as a way of seeing the work, with the limits in section 7. With it comes the intent's question: which differences have to be kept, who needs to be able to see them and when, and what can safely be forgotten.
- **Introduced.** One question in the-first-conversation: which two cases would look the same to whoever acts next, and should they be treated differently? It is section 1 in plain words. The candidate practice two-cases-it-shows-alike carries the detail.
- **Introduced.** drift-is-the-game: readings that share a source of error count once (section 5).
- **Limited.** drift-is-the-game: a check written from the thing it checks says nothing about the meaning, and the model now says what it is still good for, which is showing that behaviour changed (section 5).
- **Confirmed.** contexts-artifact-ceremony: a shared artifact is a basis for common ground and is not the common ground itself (section 2).
- **Corrected.** The entry for Clark in prior-art.md: a basis has to show each party that the other has it too (section 2).
- **Not used.** That checking pairs of cases is not enough, and that there is no single least reading (section 1). What two readers who cannot confer can both settle (section 2). What a record has to keep, and the two strengths of producing a reading again (section 3). What a brief cannot supply (section 4). The conditions and the cost of leaving a distinction to someone else (section 6). They are here if a practice later needs them.

## Open questions

1. Would the question in the title have changed a real first conversation? The test is to replay a recorded one and see whether it raises any practice that the cues did not. Nobody has done this.
2. Is there a level of description above single artifacts that the model needs: who is placed to catch which error, and what is available when? If so it might be what selects practices (werkin-l7u).
3. When should two parties hold the same thing, and when should one hold it for both? Section 6 gives the trade and no rule.
4. Section 2 applies to two sessions of one agent. Is that the right way to think about a handoff between sessions, or does section 3 cover it?

## References

- Brandon Kase, with an AI research agent, *What a Team Needs to Know* (2026), kept as received in [sources](../sources/2026-12-13-brandon-what-a-team-needs-to-know/README.md). A research report and a Lean 4 library of about 2,000 statements, starting from RFC 002. Read statically; not built. The proposal in the Summary, the form of sections 1 and 4, the example in section 2 and the criterion in section 5 follow it.
- Aumann, "Agreeing to Disagree" (1976).
- Halpern and Moses, "Knowledge and Common Knowledge in a Distributed Environment" (1990).
- Fagin, Halpern, Moses and Vardi, *Reasoning About Knowledge* (1995), chapters 1 and 2.
- Marschak and Radner, *Economic Theory of Teams* (1972), chapters 2 and 4.
- Myhill (1957) and Nerode (1958). Cited through a secondary account; not read.
- Hutchins, "How a Cockpit Remembers Its Speeds" (1995).
- Seifert and Hutchins, "Learning from Error" (1989).
- Hollan, Hutchins and Kirsh, "Distributed Cognition: Toward a New Foundation for Human-Computer Interaction Research" (2000).
- Kirsh and Maglio, "On Distinguishing Epistemic from Pragmatic Action" (1994). Introduction and discussion.
- Wegner, Giuliano and Hertel, "Cognitive Interdependence in Close Relationships" (1985); Wegner, "Transactive Memory" (1986).
- Parnas, "On the Criteria To Be Used in Decomposing Systems into Modules" (1972).
- Clark, *Using Language* (1996), chapter 4.
