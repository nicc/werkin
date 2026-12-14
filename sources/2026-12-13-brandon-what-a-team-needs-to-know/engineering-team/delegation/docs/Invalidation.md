# What should a durable boundary do?

Consider ordered pieces of work, all pending. A higher-level change requires every lower piece to be settled. The change settles its own piece and reopens *every* lower one. A command costs one unit. A durable boundary prevents invalidation and prerequisites from crossing it. Work is serial. This is an intentionally severe dependency model.

The question for a real project is what would have to become stable for one block to cease invalidating the other. Examples include a reproducible replay behind a stable scenario identifier, a versioned adapter, an immutable migration input or an agreed product decision that excludes a family of revisions. A document recording a preference without stabilizing it does not have this effect.

## Why the runbook can be long

[Counter](../Delegation/Counter.lean) treats pending component $i$ as worth $2^i$ units, starting at zero. The only legal update clears one such bit and sets all previously clear lower ones. Exactly one unit of potential is spent. If any work remains a command is available. Completion requires potential zero.

The underlying world tracks only one hidden component and one bit. The runbook has to work whatever that component is. With $n$ components there are $2n$ hidden worlds and $n$ command names. Every legal command returns the same acknowledgment. [Maintenance](../Delegation/Maintenance.lean) proves that the minimum number of commands is exactly $2^n-1$. The example is an exponential lower bound in hidden-state count, with a different exponent from the general upper bound. By withholding terminal permission, [LongSafety](../Delegation/LongSafety.lean) produces a process where every horizon below $2^n$ can be protected and the next one cannot, even using all public history.

## Durable independence

[Isolate](../Delegation/Isolate.lean) formalizes a process with a certified count of remaining commands. [Checkpoint](../Delegation/Checkpoint.lean) constructs a disjoint composition, including its hidden-state transitions. In one block each move leaves every other block unchanged. The sum of the ranks is then an exact count for every successful interleaving. For block lengths $n_i$, the minimum total is

$$
L = \sum_i (2^{n_i} - 1).
$$

One block of 20 requires 1,048,575 commands. Two blocks of ten need 2,046. Four of five need 124. Twenty of one need 20. These are exact implications of the reset rule, not predictions about a typical team.

## Choosing where to invest

Splitting a block into adjacent parts $a,b$ saves exactly $(2^a-1)(2^b-1)$ commands before installation cost. This benefit can only shrink if other boundaries shorten either neighboring stretch. Compare this with the [replay study](Portfolio.md), where either prerequisite alone is worthless. Mechanism determines whether the next investment complements or substitutes for the last.

[Placement](../Delegation/Placement.lean) proves that, for a fixed block count, exactly the balanced layouts minimize work. The sizes differ by at most one. The proof uses an integer supporting line to the cost function and identifies all equality cases. [Boundary](../Delegation/Boundary.lean) searches those representative layouts across permitted block counts. It accounts for installation price and proves global minimality against every alternative partition and every valid adaptive schedule.

With 20 components and a boundary cost of 35, consider four blocks of five. No single cut pays for itself. No merge helps. Even an arbitrary rearrangement at that count cannot improve the total of 229. The optimum is five blocks of four at 215, including four installations. All agents may know all the costs and care only about the team objective. If only locally profitable single changes are admissible, that information is insufficient to reach the best arrangement. Run [the checkpoint study](../examples/checkpoints.json).

To test the model, log which prior checks had to be rerun after each change, which reruns were genuinely necessary, and which were imposed by a tool. Identify a boundary whose promised independence could be deliberately falsified. If only a few prior steps reopen, prices vary by cut, or work proceeds concurrently, the quantitative optimum needs a different model.
