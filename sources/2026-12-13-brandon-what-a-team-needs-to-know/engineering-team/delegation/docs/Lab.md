# A local laboratory for designing a team

Use a small, consequential decision. Write two accounts of a day at work that the team might confuse. Describe which outcomes would be acceptable in each. If the accounts require different outcomes, specify *who* could tell them apart, how long that would take and what would have to exist first. This is the input to design. The program cannot infer the acceptable outcomes from the current process.

All bundled inputs are hypothetical. The executable works locally and makes no network calls. Lean 4.19.0 and Lake are sufficient. Run from the project root.

```sh
lake build lab
.lake/build/bin/lab examples/recovery-6.json
.lake/build/bin/lab --compact examples/private-4.json
.lake/build/bin/lab --batch examples/shared-1.json examples/shared-2.json
```

Each file contains one object with fields `kind` and `input`. Start by copying a linked example and preserve the field names. Batch mode takes multiple file paths and prints a JSON array in the same order. Use distinct keys, nonempty names and natural numbers in ordinary decimal notation. Every time per message or probe must be positive. Define units once for a study. Convert fractional weights into integers by scaling **all** costs consistently, including any setup charge. An empty permission list describes an impossible case. A zero-frequency case still constrains safety.

## Which study to run

| Need | Start here | What to look for |
|---|---|---|
| Synthesize evidence, a common policy and maintained memory under shared faults | [design](../examples/design.json) | Reader instructions, optimum installation, codebook, event table and decoded trials |
| Select reusable artifacts and build conditional workflows | [portfolio](../examples/shared-2.json) | Upfront cost, branch costs, who asks what, the paths that actually run |
| Choose what a group of reviewers must reveal | [public](../examples/public-recovery.json) | Shortest strictly private prefix, smallest cover, fewest public records |
| Select checks under common causes of error | [provenance](../examples/roots.json) | Least-cost robust set or two rival explanations |
| Decide which pair of sources to bypass next | [faults](../examples/omit-two.json) | Remaining hypotheses and optimal worst path |
| Set a round limit on a count-based verdict | [batches](../examples/adaptive-12.json) | Adaptive widths and minimum public records |
| Keep a two-round all-clear record fresh | [refresh](../examples/refresh.json) | Minimum disclosure for each of two contracts and a replayable update |
| Make a common decision independently reconstructible | [agreement](../examples/agreement.json) | Least-cost changes, forced decisions and product choices |
| Design a serial diagnostic order from detection targets | [checks](../examples/checks-4.json) | Tight phases, expected times, minimum uniform repair and maximum frequency of the old order |
| Give separate people or agents implementable instructions | [team](../examples/private-4.json) | Who speaks first, what each signal means, actions from local views |
| Keep all efficient tradeoffs for a private team | [frontier](../examples/two-regimes.json) | Per-account budgets and optional regret under workload uncertainty |
| Assign recurring work with replenishing balances | [capacity](../examples/response.json) | Finite controller or a finite failure bound |
| Synthesize private jobs and handoffs together | [relay](../examples/relay-trace.json) | Speaker protocols, retained bit, successor rows and thresholds |
| Trade spare credit against reporting capacity | [routing](../examples/handoff-slack.json) | Tight stock and maximum sustainable follow-ups under three information models |
| Pack actual logs under a reporting deadline | [framing](../examples/batch-early.json) | Optimal frame boundaries, compressed packets, decoded totals and reassignment |
| Size workers under missed notifications | [signals](../examples/notice.json) | Four exact memory costs and complete transition tables |
| Plan experiments that change which states or observations are available | [dynamic](../examples/snapshot.json) | Fastest guaranteed finish, missed deadlines, indefinite safety |
| Choose where to interrupt a nested invalidation chain | [checkpoints](../examples/checkpoints.json) | Setup versus rework in a specific dependency model |
| Minimize an agent handoff and generate distinguishing tests | [context](../examples/handoff.json) | The smallest complete transition table and shortest failing continuations |
| Change a rolling policy after deployment | [migrate](../examples/migrate.json) | Extra historical evidence, earliest switch and full flexibility |
| Resolve an incident count from per-service totals | [quorum](../examples/ambiguous.json) | Sharp interval and optional incompatible release decisions |
| Price persistent memory for one or several rolling alerts | [rolling](../examples/alerts.json) | Minimum states and bits with and without upstream departure data |
| Assess end-to-end delay from two lists with missing join keys | [latency](../examples/serial.json) | Local thresholds, impossibility certificate or opposite pairings |
| Understand the last missing interaction between metrics | [joint](../examples/majority.json) | Consistency, exact tally range and extra reporting bits |
| Allocate comparisons across a fixed review calendar | [calendar](../examples/calendar.json) | Compare fresh and frozen evidence |
| Track a moving threshold indefinitely | [rate](../examples/rate.json) | Integer batch size and whether any schedule could keep up |

### A maintained decision across several readers

Use [design](../examples/design.json) with the [full derivation](Architecture.md). The input contains a `job` and optional experiments supplied as a required `trials` list, which may be empty. Each state has the Boolean actions it permits and one next state per event in event order. Every state can be an initial state. Every reader gets one private handoff then observes all future events in order. A single policy on true states must work for all readers. The output includes each reader's checks, the chosen stationary actions, the common controller and the minimum fixed width per reader for this policy. Table codes start at zero. The entries in `onEvent` are next codes in event order.

List the sources of potential error, the maximum number of bad sources at initialization, and whether they are reliably named. Each artifact has its own allowed readers, dependencies, installation fee and one clean string value per state. An empty dependency list assumes the reading is immune. Set `maxBits` as a hard per-reader bound. Set `perBit` to the aggregate price of adding one more bit to every reader. The space used during initialization, program size, CPU time, and the price of any diagnostic that identifies faulty sources are outside this calculation.

For each trial choose a reader and give one value per catalog artifact in input order. Values for uninstalled or invisible readings are ignored. Supply an empty `identified` list for silent faults or name the failed sources for an identified trial. List future events in order. The first path entry is the initialized state. An inconsistent trial means the selected visible values do not fit the assumed failure envelope. The planner never optimizes for these trials. It covers all permitted readings and all sequences. Start small because time can grow exponentially in both discretionary decisions and artifacts.

### A public decision tree with shared investments

A [portfolio](../examples/recovery-6.json) has a title, an array of artifacts with a name and build charge, an ordered list of probes, named actions and jobs. A probe has a name, actor, time, cost and array of required artifact names. A job has a name, deadline and list of scenarios. Each scenario has a name, one Boolean answer per probe **in probe order**, a list of allowed actions and a frequency. Probes have stable answers on that scenario. The actor field names a provider for the runbook. It carries no access control. Answers are available to the common decision procedure.

The solver chooses a single set of artifacts and one tree per job. It minimizes the build charge plus the sum over all scenarios of frequency times the cost of the probes used. Each path must meet its own job's deadline. Jobs do not contend for a queue or share a run result. Building is outside the run deadline. On success, follow the `true` or `false` edge at each `ask` and stop at `return`. Inspect the `runs` for each job. The cheapest tree need not be unique.

Try [five units](../examples/recovery-5.json), [six](../examples/recovery-6.json), [seven](../examples/recovery-7.json) and [no policy input](../examples/recovery-blind.json). The owner costs one unit of attention per question and consumes five units of elapsed time. Moving from six to seven permits the system to absorb the clear cases on its own. Removing the only observation that distinguishes the disputed policies makes a pair impossible even given unlimited time.

### Private observations and joint authority

A [team](../examples/private-4.json) has a title, deadline, ordered actors, signal alphabet, action alphabet and scenarios. Each actor has a name, time per public bit and cost per public bit. A scenario has a name, one private view per actor, a list of allowed **joint** action vectors and a frequency. Both views and action vectors follow actor order. Each worker can act privately at the end.

At a node, the named speaker looks up its private signal in `send` and makes that bit public. Everyone follows the indicated child. At a leaf, each actor consults only its own row of `localActions`. No dispatcher observes all views. Entries at unreachable inputs are arbitrary. Read the run traces before turning a table into a real checklist. The model protects who gets to *observe inputs directly*. A public message may reveal them. There is no confidentiality guarantee.

Compare [three units](../examples/private-3.json) with [four](../examples/private-4.json) and [delegated authority](../examples/private-authority.json). The last changes the permitted final actions. Record who is allowed to make that change.

### Interpreting a failure

Both modes return an inclusion-minimal conflict. Removing any one named case makes that subproblem feasible. Another minimal conflict can be smaller. The tool also looks for conflicts with enough time to ask every available question. If it finds one, extra time alone cannot fix the full brief. The two conflicts can involve different cases. See [why this diagnosis works](Portfolio.md).

These two solvers enumerate discrete designs. With $r$ actors, $s$ possible signals and $a$ actions there are $r 2^s$ possible one-bit questions and $a^{rs}$ local action tables per terminal transcript. Start with two actors and two signals. Distill a real project to decisions where authority or cost is contested. Increasing the number of worlds, actions and signals all at once can consume significant memory or time.

### Several objectives for one private team

In [frontier](../examples/exposure.json) give a team under `work.team`, a list of meters and a cap per meter. The team supplies timing, information and authority. The original team cost and frequency fields remain for format compatibility. The meters replace them for this analysis. Each has a charge per speaker, in actor order. A peak account has `peak` true and an empty frequency list. It charges the most expensive single path. A sum account has `peak` false and one frequency per scenario, in order. It charges the weighted total.

The output contains every globally efficient deterministic cost vector and a protocol for each. Check `withinCaps` separately. With `commonScale` true, the solver also reports the smallest worst regret against a different specialist for each account. This additional comparison ignores the account caps and still respects the team's original hard deadline. Use it only if differences in the accounts are commensurable. Try [two regimes](../examples/two-regimes.json) or [the price example](../examples/price-gap.json). See [Frontiers](Frontiers.md).

### Recurring work with carryover

In [capacity](../examples/response.json) define ordered resources, unique modes, a start mode, initial balances and a menu of workflows for each mode. A workflow has two outcomes, `no` and `yes`. Each supplies the destination mode and two arrays in resource order, `earn` and `spend`. The job may use the new allowance immediately. Duplicate the outcomes for a deterministic job. Both must be affordable. An empty menu cannot serve a job. All modes and outcomes are public. There is no guessed cutoff. Complexity and table size can still be very large.

When successful, start at `initialRow`. Do the indicated workflow and jump to the row named by the observed Boolean. The account vector labeled `requires` is a sufficient condition at entry to that row. The table is a witness with a stated memory cost, with no claim that it is the smallest possible controller. On failure `infeasibleByJob` is a certified upper bound on when impossibility can be forced. Compare [with](../examples/alternate.json) and [without](../examples/no-reserve.json) opening slack, or try [a small leak](../examples/resource-leak.json). See [Capacity](Capacity.md).

### Notification timing

For [signals](../examples/signals.json), set the number of deferrals to n. The cycle length is n+1. Set the single pulse lead time and the number r of potential losses for the redundant schedule, each between 0 and n. There are r+1 opportunities on the redundant schedule. With `includeTables` true, four transition tables start in state zero. Read the symbol, act on `fire`, then update to `next`. The single-pulse tables start at the first scheduled pulse. Redundant tables start at the first scheduled notice. Index `byLead` by the received number of remaining steps, starting at zero. A loss uses `absent`. The labeled table can be quadratic in r. See [Timing](Timing.md).

### Maintaining context between sessions

The [context](../examples/handoff.json) brief includes a title, ordered events and states. Each state names its current display and one destination name per event. The input describes a deterministic machine where every event is defined everywhere. Use the returned rule with the matching stored code and follow `nextCodes` in the input event order. The `challenges` array lists a shortest distinguishing sequence for each pair of different codes sharing a display. Group membership describes the histories a handoff may merge. See [Handoff](Handoff.md).

### Experiments and hidden changes

In [dynamic](../examples/snapshot.json), give a title, states, possible initial state names, moves, terminal actions, a deadline and a Boolean flag for the safety controller. Every move names an actor and has a positive time. Each state has a list of allowed terminal actions and outgoing edges. An edge names a move and lists every possible next state for the false (`no`) and true (`yes`) observations. Missing edges mean an illegal move in that state. A destination can occur on both sides. Several destinations on one side mean the true next state remains uncertain. Move labels denote providers, with no additional ability to see hidden states.

Inspect `minimum` and `policy` even if the result is late. Each node lists the worlds still possible. A null branch of a winning tree cannot occur under the stated model. Compare [snapshot](../examples/snapshot.json) with [restart](../examples/restart.json). The former preserves evidence before learning anything.

The optional controller describes a different objective. It gives a legal terminal action or a move preserving safety for every winning nonempty set of possible states. Compare sets by membership regardless of order. This table can contain unreachable beliefs. Empty successor sets are impossible replies. It is permitted to wait indefinitely. In [polling](../examples/wait.json) the pending state can persist forever. Adding a [forced fallback](../examples/failover.json) yields a guaranteed answer after seven units. Allowing [silent loss](../examples/dead-end.json) defeats even perpetual safety. There is no probability model or fairness assumption.

Start with a handful of states. The solver builds a table over every subset. A concise input can trigger exponential work. [Dynamics](Dynamics.md) describes the algorithm and proofs.

### Checkpoints

The [checkpoints](../examples/checkpoints.json) input has a number of components, a cap on independent blocks and the cost of each durable boundary in command-time units. Enter this model only if servicing a higher component requires all lower components in the same block to be clear and reopens every one of them. The solver charges one per command and one installation fee per cut. It returns a globally optimal partition, total charge and the baseline without any cuts. Costs assume a single serial worker, identical components and perfect boundaries. [Invalidation](Invalidation.md) explains the assumptions.

### Service totals and serial latency

In [quorum](../examples/quorum.json), each position in `totals` counts one service's incidents across the same `window` requests. A request misses if at least `threshold` services have an incident. The release passes at most `budget` misses. Set `includeWitness` to true only for small windows. If the answer needs alignment the two returned matrices have identical totals and counts exactly at and just over budget. Each row is a service and each column a request.

In [latency](../examples/split.json), the two arrays are individual durations of equal-length populations, in a common integer unit. Each possible pairing models the two serial stages of the same requests. A miss means sum strictly greater than `deadline`. The returned splits on success bound overruns. On failure, exclusive cutoffs bound how many requests could be on time. For ambiguous inputs the witnesses give pairings with different decisions. See [Reliability](Reliability.md) for the limits beyond two stages.

### Stream memory

In [rolling](../examples/alerts.json) give a window length and a nonempty list of distinct thresholds in **decreasing** order. For an alert when a budget of ten is exceeded, use 11. Every threshold must lie between 1 and the window size. The lab reports both shared and separate monitors, the state of a counter if correct outgoing events are already supplied, the cost of providing those outgoing bits from scratch and the cost of supporting every threshold. Very large state counts are decimal strings to avoid loss of precision in JSON readers. These are persistent information limits under the assumptions in [Memory](Memory.md).

A second experiment with the same thresholds assumes one private owner per Boolean flag. The lab reports the minimum number of possible public conversations, the shortest number of rounds at that minimum and the width of a first batch attaining it. In the rolling interpretation, the clock for recovering a full updated window from a minimal state without extra information is one step shorter. See [Three clocks](ThreeClocks.md).

### Changing a monitor

Give the [old and new threshold lists](../examples/migrate.json) in strictly decreasing order, with entries between 1 and the window size. An empty list is allowed and needs no observations. Give a supplemental bit budget and a grace period in arriving events. The receiver already has the canonical old monitor code. A sender with the raw history sends once before any future arrivals. The answers under `fullHistory` concern recovering the complete then-current window. The other fields concern the specified target. `freshBothBits` is the steady-state requirement if you design for the union from the outset. Compare [the bundle](../examples/migrate-bundle.json). See [Migration](Migration.md) for the distinction between steady state and switching, and for the timing assumptions. Long windows and dense target sets can make the sweep expensive.

### Missing interactions

In [joint](../examples/majority.json), $d$ is the number of binary signals. Table $i$ omits coordinate $i$, starting at zero, preserving order among the rest. Within each table use binary order with the first remaining signal most significant. The complete predicate has $2^d$ entries in the same order. For three signals, predicate entries run from 000 to 111. Counts must come from one shared population. The routine checks whether that is *possible*. It cannot verify sampling provenance.

On coherent data, the extremes are histograms at the smallest and largest possible all-zero cell. Their tallies may run in reverse order. The returned bit counts assume the recipient has all the supplied reports and some sender can actually observe the missing interaction. Tolerance is an absolute count. Compare [majority](../examples/majority.json) and [selection](../examples/selection.json). See [Overlap](Overlap.md).

### Delayed reviewers

In [calendar](../examples/calendar.json), each array entry is the maximum absolute integer drift **after** a batch and before the next assessment. Comparisons are simultaneous within a batch. The solver allocates a total number across the given rounds. A fresh batch observes the then current threshold. Frozen observations refer to the original threshold throughout. Capacity counts consecutive integer candidates that can be handled at the final deadline. The two optimized allocations can differ.

In [rate](../examples/rate.json), use the width of possible increments, meaning maximum minus minimum. Symmetric drift of up to three in either direction has width six. The width per cycle is `fixedWidth + widthPerCut × batch size`. Initial width here counts possible *states*, including both endpoints. Tolerance is an absolute error at each cycle. A positive margin on a measured average does not imply a worst-case envelope. See [Feedback](Feedback.md).

### Private shifts and retained reports

Use [relay](../examples/relay-trace.json) to combine private communication during a job with an indefinite sequence of public assignments. The inner `team` uses the private team format. All jobs use its time deadline. Its scalar role costs and frequencies are ignored here. The recurring robust model uses `perMessage` instead, one row per actor and one column per named resource. Opening balances, shift allowances and source prices are in the same resource order. Set `start` to a shift name. Each shift specifies a nonempty list of permitted cases, a fixed next shift and the permitted reporting sources. A source needs one observation per case in **global team order**, even for cases absent from the current shift. A constant source implements a blank handoff. No sources at all means no legal workflow. Charges for acquiring a report affect the accounts. The report takes no additional time in this model.

On success, enter `initialRow`, run the private protocol from its root, observe the indicated source label, evaluate the `report` truth table and take the corresponding Boolean edge. Every row includes sufficient balances before the allowance. The controller needs only its row index between jobs. Every within-shift transcript is discarded. `infeasibleByJob` is a finite upper bound on when a guarantee must fail. The deterministic search can grow very rapidly with budgets, distinct source labels, deadlines and private view sizes. Start tiny. See [Relay](Relay.md).

### Reporting capacity and batch schedules

In [routing](../examples/router.json), give the number of workers, credit units per worker, follow-up units due each cycle, available message **values** and the horizon in cycles. Four values fit in two bits. A compulsory job spends `units` on one worker. The encoder sees the payer in one variant and only an independent verdict in another. The latter is a worst-case scenario set, with every payer possible for every verdict. The two-worker variant also prices a compulsory batch distributed arbitrarily between them. `necessaryAndSufficientStock` counts **total** opening reserve for the horizon. Any distribution works because follow-up units can go anywhere.

In [framing](../examples/batch-four.json), each name in `assignments` denotes the worker charged for one sample assignment, in order. The optimized schedule must handle **every log of that length**. Set `maxFrame` to the largest number of assignments that may wait for settlement. Each frame credits every worker its size, then allocates all remaining capacity. `packetValue` is the integer carried by a fixed-width packet of `bits` bits, including leading zeros. `counts` and `followUps` are the decoded result for the sample log in worker order. Compare a full log, immediate settlement and the optimal bounded schedule. The count of messages, encoder computation, headers and time taken to deliver one are outside the bit objective. See [Settlement](Settlement.md).

### Serial diagnosis and incumbent workflow

In [checks](../examples/checks-4.json), supply a nonempty list of checks. Each has a unique name, positive fixed duration `time` and desired expected detection time `target / denominator`. The input order is the incumbent. If `includeOrders` is true the tool returns the weighted schedule. Choose `preserveOrder` for the maximum attainable probability of keeping the incumbent. Each fraction should be read as an exact integer ratio. Draw one listed row at random according to its probability, follow the order and stop at the first failure. Only one check runs at a time. The clean case runs every check.

An infeasible brief returns a cumulative conflicting group and the smallest *uniform* relaxation on the chosen grid. The output under `afterMinimumIncrease` includes that allowance, even if it is positive. It is a proposal for a changed contract. `mandatoryPrefixes` lists the nontrivial barriers, in size order. `ifTargetsWereUniform` is a separate alternative with a simple circular-order rule. See [Check order](CheckOrder.md). For large suites set both switches to false to screen targets without enumerating a full lottery or optimizing retention.

### Public discussion and private evidence

The [public](../examples/public-recovery.json) study takes a title, positive round budget, an ordered list of stages and a roster of actors. Each stage names one or more distinct raw checks. Concatenation gives the failure priority order. Actors list the checks they can privately inspect. All flag assignments are allowed.

* `firstCheckOnly` and `firstStageOnly` each return their own minimum rounds, independent of the supplied budget. Read `ifStillGreen` from the top. The assigned actor announces the earliest failure in that segment or clears it. Stop at the first failure. The public record reveals only that result. A stage fails if any member fails. An incomplete plan indicates the first check or stage lacking a qualified reader.
* `yesOrNoWithMinimumDisclosure` uses the supplied round budget and permits additional detail. In each listed batch everyone publicly says whether any of their own checks failed. Stop on any failure. `minimumPublicRecords` counts distinct conversations, including all-clear. A strict red-or-green record requires someone to see everything. The marginal count assumes the smallest cover grows by one.

Try [split](../examples/public-split.json), [striped](../examples/public-striped.json), [grouped](../examples/public-grouped.json) and [twelve](../examples/public-twelve.json). Arbitrary overlap may trigger a search over all subsets of workers. Start small. The model has no private side channel. Changing the observer boundary can change the result. See [Publicity](Publicity.md).

### Choosing batch sizes as answers arrive

In [batches](../examples/adaptive-12.json) give the number of one-bit owners as `checks`, a maximum number of synchronous `rounds` and a list of decreasing thresholds. The decision must report which thresholds are met. Alternatively replace the threshold field with [a list of labels](../examples/exact-one.json) giving the desired output for each possible count starting at zero. Repeated labels are allowed. An empty threshold list or constant label table permits zero rounds.

The curve stops at the first round count that reaches the unlimited optimum, or the deadline if earlier. With `includePolicy`, begin at `roundsUsed` with every flag remaining and no positives. Look up the row, ask the next batch in order and update the remaining and positive counts. Decrease rounds left by one. A one-record state is settled. A width of zero with more than one record skips that round. At a settled state the output is the label for the current count, or the thresholds met so far. Any possible remaining count yields the same result. The index width describes distinct public records. It does not bound the messages needed to generate them.

Start small. The algorithm builds a table of residual sizes, counts and widths at each step. For very large windows use the closed forms in rolling mode if only the unlimited optimum is needed. [Four of 64](../examples/four-64.json) illustrates a moderately sized calculation.

### Refresh after an arrival

In [refresh](../examples/refresh.json) supply a full Boolean window newest first, then new arrivals in chronological order. A true flag blocks clearance. The initial discussion has two rounds. The first alternative charges for enough information to answer every future verdict. The second must reproduce the entire new record after every arrival. Its trace shows the retained prefix at initialization and after each update from that prefix alone. An index of the distinct prefixes can take fewer bits than the longest prefix. See [Renewal](Renewal.md).

### Checks with shared failure sources

In [provenance](../examples/roots.json) declare possible sources of bad information. Each check names its dependencies and nonnegative price. Supply a unique case name, a desired decision string and one healthy string reading per check in input order. A check with no dependencies is treated as infallible. Set the maximum number of simultaneous bad sources with `failures`. Use `identified` only if their identities are reliably supplied to the decider. Compare [known failure](../examples/roots-known.json) and [correlated failure](../examples/roots-gap.json).

The optimizer searches every subset of checks. It tests pairs of incompatible cases under subsets of failed sources. Use small catalogs. On failure the output names two cases, each with a possible fault set that could produce a common report. On success it supplies the cheapest selection. The guarantee is that a decoder exists. No recommendation can compensate for an omitted dependency.

In [faults](../examples/omit-two.json), a special menu permits a check bypassing any chosen two sources, with at most one bad source overall. Use three or more distinct names and an initially empty `replies` array. Append the actual Boolean reply to the test bypassing the two sources listed as `nextBypass`. Run until `verdict` becomes non-null. The two lists of possible suspects are conditional on the verdict. The remaining bound counts additional queries on the hardest path. See [Provenance](Provenance.md).

### A common decision at several readers

In [agreement](../examples/agreement.json) give the possible cases. List cases requiring a positive decision in `required`, and those requiring a negative one in `forbidden`. A case in neither list is discretionary. For each reader, add every group of two or more cases that look the same to them. Each group must have a distinct name. An editable group can acquire an accurate decision bit for its stated cost. An uneditable group must retain identical answers. The program searches all binary policies, so use small case lists.

The minimum cost is for a single shared verdict. The conservative and permissive options are complete alternative policies at that cost. Each shows precisely the groups that need extra information. Flexible cases are where minimum-cost policies differ. Mixing individual choices from two policies can break a constraint. Try [neither change possible](../examples/agreement-locked.json) and [different prices](../examples/agreement-uneven.json). See [Agreement](Agreement.md).

## What to trust

[Lab.lean](../Lab.lean) is a data conversion and display layer over the Lean functions. The [index](Proofs.md) lists the proved results. Lean checks those results against the typed definitions. The reader must check the encoding of the real job, the interpretation of answers and the units. Parsing, rendering and native compilation are ordinary software. The [independent tests](../scripts/test_lab.py) compare small inputs with direct enumeration, replay the plans and exercise rejection of malformed data. They require Python 3.10 or later.

```sh
python3 scripts/check.py --require-index
lake build lab
python3 scripts/test_lab.py
```

### Getting a checked result for your own small work description

```sh
python3 scripts/certify.py examples/private-4.json examples/shared-2.json --out Result.lean
lake env lean Result.lean
python3 scripts/test_certify.py
```

Use a new output path or omit `--out` for a temporary check. For a portfolio or team the script transcribes the supplied brief and the returned decision tree into typed Lean data. Inspect both. It then asks the kernel to reduce the planner on the concrete input. The resulting theorem asserts feasibility and optimal cost for the displayed tree, or impossibility if there is no answer. Every bit table and local rule in a private plan is included. Numerical run displays, diagnostics and JSON parsing lie outside this certificate. A different equally good tree can fail this replay because the certificate also checks the solver's tie choice.

[Receipt](../Delegation/Receipt.lean) defines the exact theorem statements. The checker uses ordinary reduction, which can be substantially slower than the executable. A timeout carries no mathematical information. The negative tests alter a price, a terminal decision, a private bit and a feasibility verdict.
