# A worksheet for one consequential decision

Use one copy per **decision under a named promise**. Start with a replay or incident where a reasonable team could have been wrong. A pilot can stop with a better question, a rejected assumption, an impossible design or a candidate runbook. No production rollout is assumed.

## 1. Complete this before choosing a tool

| Field | Write down |
|---|---|
| Decision | Which actions can be taken, by whom, and with what consequence? |
| Positive witness | What history requires the action? |
| Negative witness | Which closest history forbids it? |
| Discretion | Which cases allow both? Can an earlier commitment change the answer in the same current state? |
| Recipient | Who must independently reproduce the answer? Who only needs to execute a command? |
| Trigger and deadline | At which event must the answer exist? Is waiting, deferral or asking again permitted? |
| Private views | For each reader, what is actually available by that instant? Include claims, not just access permissions. |
| Shared views | What is visible to the room? Include timing, missing replies, chosen sender and labels. |
| Sources of error | Which checks could be wrong for one reason? Who can tell that the reason occurred? |
| Durable information | After restart or reassignment, what survives? What subsequent events are delivered? |
| Limits | Hard caps, renewable balances, permitted disclosures, temporary allocations and nonnegotiable outcomes |
| Objective | What should be minimized among legal designs? Which units can legitimately be added? |
| Held-out challenges | Which cases, edits or failure families will stay outside design and tuning? |

Write one row like the following for every case under consideration. Identifiers are local to the experiment. The words are examples.

| History | Visible now | Visible after handoff | Next event | Required outcome | What could disprove this row? |
|---|---|---|---|---|---|
| Staged | Attempt | No receipt | Finish | Acknowledge once durable | Recovery loses the promised span despite a completed write. |
| Staged | Attempt | No receipt | Interrupt | No durable indication | A receipt already exists, contradicting the assumed event order. |
| Absent | No attempt | No receipt | Finish | No indication | An earlier accepted request can legitimately create the record. |

Do not conflate the two staged rows with an oracle that predicts the next event. They have the same initial evidence. The event becomes available only when delivered. If a test distinguishes those futures before then, identify the sensor that makes this possible.

## 2. Translate the uncertainty

| Team says | First comparison | Useful output |
|---|---|---|
| “Someone has to read the whole thing.” | [Personal selection](Direction.md) and [private communication](Communication.md) | Name the private question, necessary answer and trusted sender. |
| “The owner needs to review every change.” | [Two deadlines](Synthesis.md) | Separate unavoidable judgment from scheduling pressure. |
| “We cannot agree after restart.” | [Common choice](Agreement.md) then [maintained choice](Architecture.md) | A chain of indistinguishable histories or an implementable state code |
| “This spec replaces that trace.” | [Handoff](Handoff.md) and [conversion](Migration.md) | An event sequence that exposes a dropped fact |
| “All checks passed.” | [Shared sources](Provenance.md) | Rival explanations with the same readings |
| “Everyone meets their local objective.” | [Counts and latency](Reliability.md), [overlap](Overlap.md) | Two workload reconstructions or a release certificate |
| “We can afford this on average.” | [Operating controller](Capacity.md) | A funded prefix invariant or failing horizon |
| “Staffing coverage looks good.” | [Disclosure](Publicity.md) and [handoff route](Relay.md) | Access aligned with actual work order and an executable reporting rule |

Start from the nearest [lab input](Lab.md). Record each omitted event, view, cost and assumption in a short list. Run the actual hard deadline and then relax only that deadline. Try one changed source, one removed artifact, one alternative permission **as a proposal**, and one future event missing from the first brief. Keep the most consequential difference as a short test.

## 3. Separate three checks

**Model check.** Compare the declared event order, visibility and healthy readings with captured evidence. Have someone look for a history the brief silently rules out. When a prediction fails, first preserve enough to distinguish a faulty sensor from a mistaken obligation or a defect in the implementation.

**Decision check.** Score every held-out case against an independently approved obligation. Keep “cannot tell” distinct from a wrong answer and a safe authorized deferral. A particularly useful negative control is to perturb a fixture or expectation in a test environment while leaving the independent reference unchanged. Report failures by family.

**Operational check.** Compare the proposed and current process on the same inputs. Separate startup work from routine work. Report the number of cases, the actual case frequencies, the proportion requiring human judgment, the slowest path, time to reconstruct evidence, and the cost of maintaining the artifact across the next change. A reduction in review time can hide an increase in omitted evidence.

## 4. Suggested pilot log

```text
decision_id,brief_version,build_id,case_id,held_out,event_sequence,
observation_times,available_sources,accessed_sources,source_versions,
policy_version,required_actions,actual_action,unresolved,owner_interrupts,
elapsed_time,setup_charge,operating_charge,reference_outcome,reason_for_difference
```

Use synthetic identifiers and permissioned inputs. Unit definitions belong with the log. For a service, include cohort identity, join completeness and allowed misses. For experience work, include the approved promise and which judgments were revisited. No real recordings or customer data are needed for the supplied examples.

## 5. Decide what to keep

* **Install** if the complete route, including its prerequisites, removes a consequential ambiguity within the resource limits on the held-out work.
* **Keep as an experiment** if the artifact changes what the owner understands but its long-term contract is still uncertain.
* **Keep off the human path** when the artifact is useful for reconstruction, verification or maintenance and the reader can act using a smaller trustworthy observation.
* **Retire** after proving or testing the replacement on relevant continuations and establishing how to migrate without the discarded history.
* **Reopen the brief** if a missing state, uncertain preference, shared failure or hidden dependency invalidates the comparison. Do not count this as a successful optimization.

Record the decision, the evidence that would reverse it, and the next event that should trigger another check. That can be an interface version change, a new release promise, a changed cost ratio or a newly observed failure mechanism.

