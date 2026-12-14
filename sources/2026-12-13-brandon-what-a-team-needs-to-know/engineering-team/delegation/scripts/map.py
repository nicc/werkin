"""Regenerate or check the ordered map of the entire Lean investigation."""
import argparse
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
# First source, chapter, question, reason to explore it.
GROUPS = [
 ("Core","StartingPoint","What must cross a check-in?","Start with the legal actions on indistinguishable events. Test discretionary choices, adaptive lookup and joint authority."),
 ("Planner","Synthesis","Can we generate the questions?","Turn an existence criterion into an executable bounded search. Prove the normalization needed for unrestricted finite static trees and the composition rules for costs."),
 ("Review","Synthesis","When is an interruption avoidable?","Price human judgment separately from elapsed time. Compare hard deadlines, actual occurrences and weighted regret."),
 ("Tables","Communication","Can anyone send the required message?","Give speakers private views and public turns. A cheap final answer can require extensive interaction to establish."),
 ("Fingerprint","Communication","What does a small regression signature guarantee?","Swap the order of the quantifiers on data, random rows and fitted suites. Test the loss from reusing evidence."),
 ("Reviews","Feedback","Is an additional review worthwhile?","Derive the exact effect of parallel comparisons and shrinking tolerance on frozen evidence."),
 ("Tracking","Feedback","Can fresh feedback keep up?","Allow the target to move and let the batch itself cost delay. Derive capacity, failure and a sustainable cadence."),
 ("Codebook","Direction","Does the human need to read the trace?","Study opposite directions of communication. A pathwise lower bound separates the work from the price regime."),
 ("Window","Reliability","What follows from local counts?","Construct all attainable quorum counts. Generate a pair of traces straddling a release budget when alignment is missing."),
 ("Latency","Reliability","When are deadline splits complete?","Give exact two-stage certificates and construct incompatible alignments with identical local histograms."),
 ("ManyStages","Reliability","Will the same contract scale to three stages?","Test service budgets and additive prices against integer effects, including a replication paradox."),
 ("Interaction","Overlap","What can all the overlaps miss?","Characterize the hidden interaction and the exact size of the set of compatible binary tables."),
 ("Rebuild","Overlap","What extra measurement settles the question?","Recover possible histograms, refute inconsistent data and distinguish the cost of exact counts, approximate counts and release verdicts."),
 ("Optimization","Portfolio","When does investment compound?","Select shared prerequisites and per-job plans together, first with shared observations and then with private access."),
 ("Conflict","Portfolio","What should a failed synthesis tell us?","Isolate unsolvable subproblems and distinguish insufficient information from insufficient time. Check concrete plans and receipts."),
 ("Experiment","Dynamics","Can an experiment change what is knowable?","Allow hidden state changes. Separate finite delivery from perpetual safety and prove finite convergence of both searches."),
 ("Counter","Invalidation","How expensive can rework be?","Construct exponentially long compulsory workflows, then design durable boundaries and prove optimal placement against all interleavings."),
 ("Memo","Dynamics","Is the cached implementation sound?","Relate the table implementation and early stopping to the hidden-state semantics."),
 ("Memory","Memory","Which histories can an agent forget?","Identify the residual answer function. Derive an exact rolling threshold code and compare arrival-only and departure-aware interfaces."),
 ("Thresholds","Memory","How much future flexibility fits?","Share storage across policies and test whether diminishing state costs survive conversion to bits."),
 ("Classes","Handoff","Can the compiler return a human-readable failing test?","Compute a minimal update table, shortest distinguishing continuations and a memory lower bound from test length."),
 ("Gap","Migration","Can the old artifact produce the new one?","Separate the old code's omissions from fresh storage. Optimize conversion evidence for arbitrary destination thresholds."),
 ("Grace","Migration","What will waiting recover?","Handle intervening events, recover precise no-message retirement dates and solve the time versus supplemental evidence problem."),
 ("Pareto","Frontiers","Can we keep objectives separate?","Preserve achievable tradeoffs and compute robust choices under competing workload estimates."),
 ("Sums","Frontiers","Will one common price do?","Give an exact family where all linear prices miss the sole cap-feasible design. Derive the opening reserves needed for pooling."),
 ("Dickson","Capacity","Can the organization keep operating?","Derive terminating controller synthesis for unbounded replenishing balances and finite public modes. Produce a finite witness in either direction."),
 ("Compaction","Timing","Is the delivery clock part of the message?","Price memory for periodic work under reliable notifications, silent loss and redundant labeled or identical notices."),
 ("Session","Relay","What should survive between shifts?","Synthesize private plans, reporting functions and repeated controllers together. Justify coordinatewise worst cases under fresh hidden jobs."),
 ("Balances","Settlement","How much capacity does ambiguity cost?","Optimize flexible follow-up assignments under hidden bills. Show when exact cost recovery is unavoidable."),
 ("Stars","Settlement","Can we afford to delay the report?","Compress interchangeable assignments to a histogram. Optimize frame length against deadlines and whole-bit rounding."),
 ("Mux","Relay","Can the verdict itself be the wrong report?","Prove the route is forced in the two-reviewer example. Show why persistent hidden regimes invalidate the fresh-case reduction."),
 ("Subset","CheckOrder","Can randomization improve detection?","Derive necessary and sufficient inequalities on expected completion times, construct finite lotteries and account for every seed's correctness."),
 ("ThresholdCut","CheckOrder","How few constraints have to be inspected?","Reduce the subset tests, solve a minimax objective and expose the role of tied targets."),
 ("Barrier","CheckOrder","How much of the old workflow can remain?","Find phases mandatory on every run, the least common relaxation and the maximum frequency of an incumbent order."),
 ("First","Publicity","What can become public, and by when?","Use a strict first-failure promise. Synthesize the optimal consecutive coverage and expose a large separation at equal coverage statistics."),
 ("Sections","Publicity","Can a smaller answer be harder to coordinate?","Hold disclosure to the answer partition itself. Test whether a whole component can be assigned to any one reader."),
 ("Scatter","Publicity","How many public records are unavoidable?","Prove an exact formula under overlapping access and arbitrary simultaneous alphabets, using cancellation and a matching cover construction."),
 ("SymmetricOutput","ThreeClocks","Why do conversation and memory give the same count?","Relate output change points, a rolling monitor and one flag per owner. Prove the equality and connect the shortest attaining deadline to migration."),
 ("CountPolicy","ThreeClocks","Does choosing batch sizes adaptively matter?","Derive the full deadline curve, verify the dynamic program and prove a fixed calendar can cross a whole index bit."),
 ("Rehearsal","Renewal","Can the same team refresh its own record?","Lift a static discussion through future updates. Identify why merging two private sources can break the construction."),
 ("Renewal","Renewal","What is the price of literal regeneration?","Reduce two-round renewable design to prefix lengths and prove an unbounded gap between preserving future answers and regenerating the original review."),
 ("Provenance","Provenance","How many mistakes could one cause produce?","Model arbitrary corruption patterns. Compare unidentified and named shared faults without assuming statistical independence."),
 ("Elimination","Provenance","Can a minority of checks force the truth?","Construct optimal adaptive pair selection and a matching lower bound with precommitted contaminated answers."),
 ("Contamination","Provenance","Can we buy a robust portfolio?","Select the least-cost checks and diagnose a missing joint bypass from the catalog."),
 ("CommonDecision","Agreement","Can different readers reconstruct the same choice?","Propagate forced equalities. Price changes to ambiguous cells and derive the exact fractional bound and extreme optimal choices."),
 ("CommonFuture","Architecture","Can that choice survive future events?","Compose private handoff errors with all possible common suffixes. Test a policy on current state against permission to depend on history."),
 ("Boot","Architecture","Can the team be compiled jointly?","Combine uncertain evidence, reader access, policy discretion, installations, a memory bound, minimization and executable initialization. Check a concrete cost discontinuity in the kernel.")
]

def generate():
    names = [line.split(".")[-1] for line in (ROOT/"Delegation.lean").read_text().splitlines()]
    proof = (ROOT/"docs/Proofs.md").read_text()
    counts = Counter(re.findall(r"\.\./Delegation/(\w+)\.lean#L\d+", proof))
    if set(names)!=set(counts) or len(names)!=len(counts):
        raise ValueError("Check source registration and proof index coverage")
    positions = [names.index(row[0]) for row in GROUPS]+[len(names)]
    assert positions[0]==0 and all(a<b for a,b in zip(positions,positions[1:]))
    parts = ["# Research map", "",
        f"{len(GROUPS)} investigations · {len(names)} modules · {sum(counts.values()):,} named statements including supporting lemmas", "",
        "Read this as a record of the questions that led to the next model. Each section gives the reason for the study, its chapter and the complete ordered list of source modules. Numbers in parentheses count named Lean statements. The [proof index](Proofs.md) lists each statement, line and transitive axiom dependencies. The [report](../REPORT.md) connects the results to engineering decisions.", ""]
    for i,(_,chapter,question,why) in enumerate(GROUPS):
        group=names[positions[i]:positions[i+1]]
        parts += [f"## {i+1}. {question}","",f"{why} [Read the study]({chapter}.md)","",
                  " · ".join(f"[{name}](../Delegation/{name}.lean) ({counts[name]})" for name in group),""]
    return "\n".join(parts)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    path=ROOT/"docs/ResearchMap.md"
    content=generate()
    if parser.parse_args().check:
        if path.read_text()!=content:raise SystemExit("Regenerate docs/ResearchMap.md")
    else:
        path.write_text(content)
    print(content.splitlines()[2])
