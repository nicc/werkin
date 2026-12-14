import Delegation.Initialize
import Lean.Data.Json
import Delegation.Deadline
import Delegation.Bisection
import Delegation.Serial
import Delegation.Inspect
import Delegation.Calibration
import Delegation.Stateful
import Delegation.Boundary
import Delegation.Storage
import Delegation.Arrival
import Delegation.Board
import Delegation.Capacity
import Delegation.Signals
import Delegation.Context
import Delegation.Relay
import Delegation.Staircase
import Delegation.Span
import Delegation.CheckOrder
import Delegation.PublicFast
import Delegation.ReplayWindow
import Delegation.MissingCheck
import Delegation.Minority
import Delegation.DiscretionRange

/-!
Local JSON interface. The named library theorems audit the underlying
algorithms. File parsing, data validation and display are ordinary
application code. Nothing here contacts a service or sends a message.
-/
open Lean Delegation

namespace Lab

deriving instance FromJson, ToJson for Brief.Artifact
deriving instance FromJson, ToJson for Brief.Probe
deriving instance FromJson, ToJson for Brief.Scenario
deriving instance FromJson, ToJson for Brief.Duty
deriving instance FromJson, ToJson for Brief.Work
deriving instance FromJson, ToJson for Crew.Role
deriving instance FromJson, ToJson for Crew.Scenario
deriving instance FromJson, ToJson for Crew.Brief

abbrev Result := Except String
abbrev obj := Json.mkObj

def requireThat (p : Bool) (description : String) : Result Unit :=
  if p then pure () else throw description

def strict {X : Type} [FromJson X] [ToJson X] (j : Json) : Result X := do
  let v : X ← fromJson? j
  requireThat ((toJson v).compress == j.compress)
    "Unrecognized field or noncanonical number. Use exactly the example fields and natural numbers."
  pure v

def names (which : String) (xs : List String) : Result Unit := do
  requireThat (xs.all (fun x => !x.trim.isEmpty)) s!"{which} contains an empty name"
  requireThat (xs.eraseDups.length == xs.length) s!"{which} contains duplicate names"

def validate (w : Brief.Work) : Result Unit := do
  requireThat (!w.actions.isEmpty && !w.jobs.isEmpty) "Include at least one action and one job"
  let inventory := w.artifacts.map Brief.Artifact.name
  names "artifacts" inventory
  names "probes" (w.probes.map Brief.Probe.name)
  names "actions" w.actions
  names "jobs" (w.jobs.map Brief.Duty.name)
  for p in w.probes do
    requireThat (p.time > 0) s!"{p.name} must take at least one time unit"
    requireThat (!p.actor.trim.isEmpty) s!"{p.name} needs an actor"
    names s!"prerequisites of {p.name}" p.requires
    for k in p.requires do
      requireThat (inventory.contains k) s!"{p.name} requires unknown artifact {k}"
  for j in w.jobs do
    requireThat (!j.scenarios.isEmpty) s!"{j.name} needs at least one scenario"
    names s!"scenarios for {j.name}" (j.scenarios.map Brief.Scenario.name)
    for x in j.scenarios do
      requireThat (x.answers.length == w.probes.length)
        s!"{x.name} needs one answer for each of {w.probes.length} probes"
      for a in x.allow do
        requireThat (w.actions.contains a) s!"{x.name} names unknown action {a}"

def validateTeam (b : Crew.Brief) : Result Unit := do
  requireThat (!b.actors.isEmpty && !b.scenarios.isEmpty && !b.signals.isEmpty && !b.actions.isEmpty)
    "Include actors, scenarios, at least one signal and at least one action"
  names "actors" (b.actors.map Crew.Role.name)
  names "signals" b.signals
  names "actions" b.actions
  names "scenarios" (b.scenarios.map Crew.Scenario.name)
  for r in b.actors do
    requireThat (r.time > 0) s!"{r.name} needs positive time per bit"
  for x in b.scenarios do
    requireThat (x.views.length == b.actors.length) s!"{x.name} needs one private view per actor"
    for v in x.views do
      requireThat (b.signals.contains v) s!"{x.name} names unknown signal {v}"
    for joint in x.allow do
      requireThat (joint.length == b.actors.length) s!"{x.name} needs one action per actor"
      for a in joint do
        requireThat (b.actions.contains a) s!"{x.name} names unknown action {a}"

def decision (w : Brief.Work) : Brief.Workflow w → Json
  | .stop a => obj [("return",toJson (w.actions.get a))]
  | .ask i no yes =>
    let t := w.probes.get i
    obj [("ask",toJson t.name),("actor",toJson t.actor),("time",toJson t.time),
      ("cost",toJson t.cost),("false",decision w no),("true",decision w yes)]

def outcome (w : Brief.Work) (j : Brief.Duty) (p : Brief.Workflow w) : Json :=
  let t := Brief.task w
  let inspect := fun x : Brief.Scenario =>
    let path := Acquire.trace t x p
    obj [("case",toJson x.name),("path",toJson (path.map (fun q => (w.probes.get q).name))),
      ("time",toJson (Acquire.price t x p)),("frequency",toJson x.frequency),
      ("amount",toJson (Load.path t (Brief.base w j).charge x p)),
      ("action",toJson (w.actions.get (Acquire.action t x p)))]
  obj [("job",toJson j.name),("deadline",toJson j.deadline),
    ("policy",decision w p),("runs",toJson (j.scenarios.map inspect)),
    ("cost",toJson (Load.cost t (Brief.base w j).charge j.scenarios p))]

def conflict {W Q A : Type} (t : Acquire.Task W Q A) (deadline : Nat) (scenarios : List W)
    (label : W → String) : Option Json :=
  match Conflict.explain (Conflict.possible t deadline) scenarios with
  | none => none
  | some short =>
    let ample := Conflict.allFees t
    let common := Conflict.explain (Conflict.possible t ample) scenarios
    let why := if common.isSome then "insufficient observations or incompatible actions" else "deadline"
    obj [("reason",toJson why),("deadline",toJson deadline),
      ("minimalConflict",toJson (short.map label)),
      ("conflictWithoutDeadline",toJson (common.map (fun xs => xs.map label)))]

def portfolio (w : Brief.Work) : Result Json := do
  validate w
  match Brief.plan w with
  | none =>
    let failures := w.jobs.filterMap (fun j =>
      (conflict (Brief.task w) j.deadline j.scenarios Brief.Scenario.name).map fun x =>
        obj [("job",toJson j.name),("explanation",x)])
    return obj [("title",toJson w.title),("status","infeasible"),("jobs",toJson failures)]
  | some (cost,d,plans) =>
    let staged := Brief.bought w d
    let runs := (w.jobs.zip plans).map fun (j,p) => outcome w j p
    return obj [("title",toJson w.title),("status","optimal"),("build",toJson staged),
      ("upfront",toJson (Brief.price w d)),("operating",toJson (cost - Brief.price w d)),
      ("total",toJson cost),("jobs",toJson runs)]

def privatePlan (b : Crew.Brief) : Crew.Policy b → Json
  | .stop rule =>
    let actions := (Crew.catalog b).workers.map fun i =>
      ((b.actors.get i).name, obj ((Crew.catalog b).signals.map fun u =>
        (Crew.signal b u, toJson (Crew.action b (rule i u)))))
    obj [("localActions",obj actions)]
  | .ask sender no yes =>
    let table := (Crew.catalog b).signals.map fun u => (Crew.signal b u,toJson (sender.2 u))
    obj [("speaker",toJson (b.actors.get sender.1).name),("send",obj table),
      ("false",privatePlan b no),("true",privatePlan b yes)]

def team (b : Crew.Brief) : Result Json := do
  validateTeam b
  let t := Crew.task b
  let c := Crew.catalog b
  match Crew.plan b with
  | none =>
    let why := conflict (Distributed.compile t c) b.deadline b.scenarios Crew.Scenario.name
    return obj [("title",toJson b.title),("status","infeasible"),("explanation",toJson why)]
  | some (cost,p) =>
    let run := fun x : Crew.Scenario =>
      let choices := Crew.choices b (Distributed.output t x p)
      let steps := Acquire.trace (Distributed.compile t c) x p
      let spoken := steps.map (fun q =>
        obj [("speaker",toJson (b.actors.get q.1).name),("bit",toJson (Distributed.bit t q x))])
      obj [("case",toJson x.name),("transcript",toJson spoken),
        ("time",toJson (Distributed.charge t x p)),("frequency",toJson x.frequency),
        ("actions",toJson choices)]
    return obj [("title",toJson b.title),("status","optimal"),("total",toJson cost),
      ("order",toJson (b.actors.map Crew.Role.name)),("policy",privatePlan b p),
      ("runs",toJson (b.scenarios.map run))]

structure Quorum where
  window : Nat
  threshold : Nat
  budget : Nat
  totals : List Nat
  includeWitness : Bool
  deriving FromJson, ToJson

def rows (n : Nat) (xs : List Window.Row) : List String :=
  xs.map fun x => String.mk ((List.range n).map (fun i => if x i then '1' else '0'))

def summarize (q : Quorum) : Result Json := do
  let n := q.window
  let k := q.threshold
  let z := q.budget
  requireThat (q.totals.all fun b => decide (b ≤ n)) "A service total exceeds the request window"
  let label := match Window.fast n k z q.totals with
    | .pass => "pass"
    | .fail => "fail"
    | .align => "need alignment"
  let counter := if q.includeWitness then
    (Window.showConflict n k z q.totals).map fun (x,y) =>
      obj [("atBudget",toJson (rows n x)),("justOver",toJson (rows n y))]
    else none
  return obj [("status",toJson label),("minimum",toJson (Window.bottom n k q.totals)),
    ("maximum",toJson (Window.top n k q.totals)),("witnesses",toJson counter)]

structure Latency where
  first : List Nat
  second : List Nat
  deadline : Nat
  budget : Nat
  deriving FromJson, ToJson

def latency (q : Latency) : Result Json := do
  let d := q.deadline
  match Matching.diagnose q.first q.second d q.budget with
  | .mismatched => throw "Duration histograms must have equal lengths"
  | .unrestricted => return obj [("status","pass"),("reason","budget covers every request")]
  | .splitAt a =>
    return obj [("status","pass"),("localDeadlines",toJson [a,d-a]),
      ("overruns",toJson [Matching.tail q.first a,Matching.tail q.second (d-a)])]
  | .impossibleAt a =>
    return obj [("status","fail"),("exclusiveCutoffs",toJson [a,d+1-a]),
      ("earlyCounts",toJson [Matching.early q.first a,Matching.early q.second (d+1-a)])]
  | .needPairs x y =>
    return obj [("status","need alignment"),("passingPairing",toJson x),("failingPairing",toJson y)]

structure Sheets where
  tables : List (List Nat)
  predicate : List Bool
  tolerance : Nat
  deriving FromJson, ToJson

def joint (s : Sheets) : Result Json := do
  let d := s.tables.length
  requireThat (d > 0) "Supply at least one projection"
  let n := d-1
  requireThat (s.tables.all (fun row => row.length == 2^n)) "Each sheet needs 2^(signals-1) entries"
  requireThat (s.predicate.length == 2^(n+1)) "Supply one decision bit per complete combination"
  let views : Interaction.Deck (n+1) :=
    fun j x => ((s.tables[j]?).getD [])[Bits.value n x]?.getD 0
  let p : Interaction.Test (n+1) := fun x => s.predicate[Bits.value _ x]?.getD false
  if !Interaction.valid n views then
    return obj [("status","inconsistent projections")]
  let range := Interaction.endpoints n views p
  let l := Interaction.low n views
  let u := Interaction.high n views
  let w := u-l+1
  let c := Interaction.contrast _ p
  let m := Interaction.block p s.tolerance
  let labels := if c == 0 then 1 else (w+m-1)/m
  let left := Interaction.start n views
  let right := Interaction.finish n views
  let pack := fun f : Interaction.Hist (n+1) =>
    obj [("cells",toJson ((Bits.all _).map f)),("tally",toJson (Interaction.tally _ p f))]
  return obj [("status","coherent"),("sampleSize",toJson (Fingerprint.sum _ left)),
    ("allClearRange",toJson [l,u]),("minimum",toJson range.1),("maximum",toJson range.2),
    ("signedStep",toJson c),("compatibleTables",toJson w),
    ("bitsForJoint",toJson (digits w)),("bitsForTallyAtTolerance",toJson (digits labels)),
    ("extremes",toJson [pack left,pack right])]

structure Calendar where
  drift : List Nat
  comparisons : Nat
  tolerance : Nat
  candidates : Nat
  deriving FromJson, ToJson

def calendar (c : Calendar) : Result Json := do
  let gaps := c.drift.map (2*·)
  let t := c.tolerance
  let b := c.comparisons
  let age := c.drift.sum
  let live := Rounds.Live.cap (Rounds.Live.pooled t gaps b)
  let chosen := Rounds.Live.chosen t gaps b
  let frozen := if age > t then 0 else
    Rounds.power (Rounds.batches gaps.length b) * Rounds.width age t
  return obj [("freshCapacity",toJson live),("frozenCapacity",toJson frozen),
    ("freshFits",toJson (decide (c.candidates ≤ live))),("frozenFits",toJson (decide (c.candidates ≤ frozen))),
    ("freshBatchSizes",toJson (chosen.map Prod.fst)),
    ("frozenBatchSizes",toJson (Rounds.batches gaps.length b))]

structure Rate where
  fixedWidth : Nat
  widthPerCut : Nat
  tolerance : Nat
  initialWidth : Nat
  deriving FromJson, ToJson

def rate (r : Rate) : Result Json := do
  requireThat (r.widthPerCut > 0 && r.initialWidth > 0) "The marginal cost and initial width must be positive"
  let a := Rounds.Live.batchSize r.fixedWidth r.widthPerCut
  let charge := Rounds.Live.burden r.fixedWidth r.widthPerCut a
  let supported := 2*r.tolerance+1
  return obj [("optimalBatchSize",toJson a),
    ("disturbanceWidth",toJson (Rounds.Live.gap r.fixedWidth r.widthPerCut a)),
    ("sustainable",toJson (decide (charge ≤ a*supported ∧ r.initialWidth ≤ supported)))]

deriving instance FromJson, ToJson for Stateful.Move
deriving instance FromJson, ToJson for Stateful.Edge
deriving instance FromJson, ToJson for Stateful.State
deriving instance FromJson, ToJson for Stateful.Work

def validateStateful (w : Stateful.Work) : Result Unit := do
  let all := w.states.map Stateful.State.name
  let moves := w.moves.map Stateful.Move.name
  names "states" all
  names "moves" moves
  names "actions" w.actions
  names "initial" w.initial
  requireThat (!w.initial.isEmpty && !w.actions.isEmpty) "Include initial states and terminal actions"
  for name in w.initial do
    requireThat (all.contains name) s!"Unknown initial state {name}"
  for q in w.moves do
    requireThat (!q.actor.trim.isEmpty && q.time > 0) s!"Move {q.name} requires actor and positive time"
  for s in w.states do
    names s!"outgoing moves of {s.name}" (s.edges.map Stateful.Edge.move)
    for a in s.allow do
      requireThat (w.actions.contains a) s!"Unknown action {a} in state {s.name}"
    for e in s.edges do
      requireThat (moves.contains e.move) s!"Unknown move {e.move} in state {s.name}"
      requireThat (!e.no.isEmpty || !e.yes.isEmpty) s!"Move {e.move} has no successor in state {s.name}"
      for v in e.no ++ e.yes do
        requireThat (all.contains v) s!"Unknown successor {v} in state {s.name}"

def beliefs (w : Stateful.Work) (ws : List (Stateful.S w)) :=
  toJson (ws.eraseDups.map fun i => (w.states.get i).name)

def book (w : Stateful.Work) (ws : List (Stateful.S w)) : Stateful.Book w → Json
  | .stop a =>
    if ws.isEmpty then Json.null else
      obj [("possible",beliefs w ws),("return",toJson (w.actions.get a))]
  | .ask q l r =>
    let v := w.moves.get q
    let next := fun b => (Experiment.update (Stateful.task w) ws q b).eraseDups
    obj [("possible",beliefs w ws),("move",toJson v.name),("actor",toJson v.actor),
      ("time",toJson v.time),("false",book w (next false) l),("true",book w (next true) r)]

def stateful (w : Stateful.Work) : Result Json := do
  validateStateful w
  let start := Stateful.start w
  let (status,fastest,policy) :=
    match Stateful.best w with
    | none => ("no finite completion",Json.null,Json.null)
    | some (t,p) =>
      (if t ≤ w.deadline then "on time" else "late",toJson t,book w start p)
  let f := Stateful.safe w
  let controller := Attractor.choose (Experiment.game (Stateful.task w)) f
  let rows := if w.includeController then
    ((Experiment.subsets (Stateful.worlds w)).filterMap (fun ws =>
      if ws.isEmpty || !f ws then none else
      match controller ws with
      | none => none
      | some (.inl a) =>
        some (obj [("possible",beliefs w ws),("return",toJson (w.actions.get a))])
      | some (.inr q) =>
        let step := fun b => beliefs w (Experiment.update (Stateful.task w) ws q b)
        some (obj [("possible",beliefs w ws),("move",toJson (w.moves.get q).name),
          ("false",step false),("true",step true)]))) else []
  return obj [("title",toJson w.title),("deadline",toJson w.deadline),("status",toJson status),
    ("minimum",fastest),("policy",policy),("canStaySafe",toJson (f start)),
    ("safetyController",if w.includeController then toJson rows else Json.null)]

structure Checkpoints where
  components : Nat
  maxBlocks : Nat
  boundaryCost : Nat
  deriving FromJson, ToJson

def checkpoints (c : Checkpoints) : Result Json := do
  let n := c.components
  let cap := c.maxBlocks
  let fee := c.boundaryCost
  requireThat (n == 0 || cap > 0) "A nonempty job needs at least one block"
  match Isolate.install n cap fee with
  | none => throw "No layout"
  | some (v,ns) =>
    return obj [("blocks",toJson ns),("commands",toJson (Isolate.load ns)),
      ("boundaries",toJson (ns.length-1)),("installation",toJson (fee * (ns.length-1))),
      ("total",toJson v),("withoutBoundaries",toJson (Isolate.work n))]

structure Alarms where
  window : Nat
  thresholds : List Nat
  deriving FromJson, ToJson

def alarms (q : Alarms) : Result Json := do
  let n := q.window
  let ks := q.thresholds
  requireThat (!ks.isEmpty && Thresholds.ordered n ks)
    "List at least one threshold, in strictly decreasing order, between 1 and the window size"
  let states := Thresholds.measure n ks
  let prices := ks.map fun k =>
    let size := Thresholds.count (n+1) k
    obj [("threshold",toJson k),("states",toJson (toString size)),("persistentBits",toJson (digits size))]
  let g := Gap.longest n ks
  return obj [("window",toJson n),("separate",toJson prices),
    ("minimumPublicRecords",toJson (toString states)),("roundsAtMinimum",toJson (g+1)),
    ("initialParallelReads",toJson (n-g)),("waitForFullWindow",toJson g),
    ("standaloneStates",toJson (toString states)),("standaloneBits",toJson (digits states)),
    ("givenDeparturesBits",toJson (digits (n+1))),("departureSourceBits",toJson n),
    ("allThresholdsBits",toJson n)]

structure Batches where
  title : String
  checks : Nat
  thresholds : List Nat
  rounds : Nat
  includePolicy : Bool
  deriving FromJson, ToJson

structure LabeledBatches where
  title : String
  checks : Nat
  labels : List String
  rounds : Nat
  includePolicy : Bool
  deriving FromJson, ToJson

def batchesInput (v : Json) : Result Batches := do
  if (v.getObjVal? "labels").isOk then
    let q : LabeledBatches ← strict v
    requireThat (q.labels.length == q.checks+1) "Supply a label for every count from zero to checks"
    let a := q.labels.toArray
    let ks := ((List.range q.checks).filterMap fun j =>
      if a[j]? == a[j+1]? then none else some (j+1)).reverse
    return ⟨q.title,q.checks,ks,q.rounds,q.includePolicy⟩
  strict v

open Symmetric.Cache in
def batches (q : Batches) : Result Json := do
  let n := q.checks
  let ks := q.thresholds
  requireThat (Thresholds.ordered n ks)
    "Thresholds must decrease strictly within 1 through checks"
  requireThat (q.rounds > 0 || ks.isEmpty) "A nonconstant decision needs at least one round"
  let g := Gap.longest n ks
  let fastest := if ks.isEmpty then 0 else g + 1
  let d := min q.rounds fastest
  let a := tables n (Thresholds.listKeys ks) d
  let get := fun r m j => score (entry a r #[]) m j
  let curve := (List.range d).map fun i =>
    let c := (get (i+1) n 0).2
    obj [("rounds",toJson (i+1)),("records",toJson (toString c)),("indexBits",toJson (digits c))]
  let mut policy := #[]
  if q.includePolicy then
    let mut nodes := [(n,0)]
    for r in (List.range d).reverse do
      let mut next := []
      for (m,j) in nodes do
        let (b,c) := get (r+1) m j
        policy := policy.push (obj [("roundsLeft",toJson (r+1)),("remaining",toJson m),
          ("positives",toJson j),("nextBatch",toJson b),("records",toJson (toString c))])
        if c > 1 && r > 0 then
          for t in List.range (b+1) do
            next := (m-b,j+t) :: next
      nodes := next.reverse.eraseDups
  let total := (get d n 0).2
  return obj [("title",toJson q.title),("thresholds",toJson ks),
    ("minimumPublicRecords",toJson (toString total)),("indexBits",toJson (digits total)),
    ("unlimitedRecords",toJson (toString (Thresholds.measure n ks))),
    ("roundsAtMinimum",toJson fastest),("roundsUsed",toJson d),
    ("curve",toJson curve),("policy",toJson policy)]

structure Refresh where
  title : String
  initialNewestFirst : List Bool
  arrivals : List Bool
  deriving FromJson, ToJson

def refresh (q : Refresh) : Result Json := do
  let n := q.initialNewestFirst.length
  let d := First.minimum 2 n
  let b := Renewal.choose n 0
  let e := Renewal.bill (n-b) b
  let row := fun s => obj [("retainedNewestFirst",toJson s),
    ("allClear",toJson (Renewal.report n s))]
  let mut state := Renewal.save n b (Renewal.read q.initialNewestFirst)
  let mut trace := #[row state]
  for a in q.arrivals do
    state := Renewal.update n b state a
    trace := trace.push (row state)
  return obj [("title",toJson q.title),("window",toJson n),
    ("futureVerdicts",obj [("minimumPublicRecords",toJson (toString d)),
      ("indexBits",toJson (digits d))]),
    ("freshRecord",obj [("minimumPublicRecords",toJson (toString e)),("indexBits",toJson (digits e)),
      ("initialBatch",toJson b),("trace",toJson trace)])]

structure Migration where
  window : Nat
  fromThresholds : List Nat
  toThresholds : List Nat
  extraBits : Nat
  waitEvents : Nat
  deriving FromJson, ToJson

def migrate (q : Migration) : Result Json := do
  let n := q.window
  let old := q.fromThresholds
  let new := q.toThresholds
  let b := q.extraBits
  let t := q.waitEvents
  requireThat (Thresholds.ordered n old && Thresholds.ordered n new)
    "Each threshold list must be strictly decreasing within 1 through window"
  let both := (old ++ new).eraseDups.mergeSort (fun i j => decide (i ≥ j))
  let states := Retool.price new n old
  let gap := Gap.longest n old
  let delayed := Grace.bill n old new t
  return obj [("window",toJson n),("oldBits",toJson (digits (Thresholds.measure n old))),
    ("freshTargetBits",toJson (digits (Thresholds.measure n new))),
    ("freshBothBits",toJson (digits (Thresholds.measure n both))),
    ("immediateLabels",toJson (toString states)),("immediateBits",toJson (digits states)),
    ("bitsAfterWait",toJson delayed),("readyAtBudget",toJson (decide (delayed ≤ b))),
    ("earliestAtBudget",toJson (Grace.earliest n old new b)),
    ("earliestWithoutHandoff",toJson (Grace.delay (Thresholds.listKeys new) n old)),
    ("fullHistory",obj [("immediateBits",toJson gap),
      ("bitsAfterWait",toJson (gap-t)),("earliestAtBudget",toJson (gap-b)),
      ("readyAtBudget",toJson (decide (gap ≤ b+t))),
      ("bestGapWithAsManyCutoffs",toJson (n/(old.length+1)))])]

deriving instance FromJson, ToJson for Context.State
deriving instance FromJson, ToJson for Context.Work

def context (w : Context.Work) : Result Json := do
  requireThat (!w.states.isEmpty) "Supply at least one possible state"
  let ids := w.states.map Context.State.name
  names "states" ids
  names "events" w.events
  for s in w.states do
    requireThat (s.targets.length == w.events.length) s!"{s.name} needs one target per event"
    for dest in s.targets do
      requireThat (ids.contains dest) s!"Unknown destination {dest} in state {s.name}"
  let t := Context.machine w
  let c := Context.catalog w
  let mat := Suffix.matrix t c
  let rel := Suffix.relationOf t c mat (Suffix.fast t c)
  let rs := Classes.reps rel c.states
  let label := fun x => Classes.label rel x rs
  let row := fun s =>
    let group := (c.states.filter (rel.link s)).map (fun i => (w.states.get i).name)
    let transitions := c.events.map (fun e => label (t.advance s e))
    obj [("code",toJson (label s)),("members",toJson group),("display",toJson (t.report s)),
      ("nextCodes",toJson transitions)]
  let diffs := rs.flatMap (fun x => rs.filterMap fun y =>
    if x.val < y.val && t.report x == t.report y then
      (Suffix.cell mat x y).map fun es =>
        obj [("fromCodes",toJson [label x,label y]),
          ("events",toJson (es.map (fun i => w.events.get i))),
          ("initialDisplay",toJson (t.report x)),
          ("finalDisplays",toJson [Memory.response t x es,Memory.response t y es])]
    else none)
  return obj [("title",toJson w.title),("states",toJson w.states.length),
    ("visibleAnswers",toJson (Suffix.visible t c)),
    ("contextStates",toJson rs.length),("persistentBits",toJson (digits rs.length)),
    ("events",toJson w.events),("rules",toJson (rs.map row)),("challenges",toJson diffs)]

deriving instance FromJson, ToJson for Board.Meter
deriving instance FromJson, ToJson for Board.Work

structure Front where
  work : Board.Work
  commonScale : Bool
  deriving FromJson, ToJson

def frontier (input : Front) : Result Json := do
  let w := input.work
  let b := w.team
  validateTeam b
  requireThat (!w.meters.isEmpty && w.caps.length == w.meters.length)
    "Give at least one account and exactly one cap for each account"
  let meters := w.meters.map Board.Meter.name
  names "accounts" meters
  for m in w.meters do
    requireThat (m.charges.length == b.actors.length) s!"{m.name} needs one charge per actor"
    if m.peak then
      requireThat m.frequencies.isEmpty s!"{m.name} uses every path so supply empty frequencies"
    else
      requireThat (m.frequencies.length == b.scenarios.length)
        s!"{m.name} needs a frequency per scenario"
  let plans := Board.plans w
  let scores := fun v : Board.Scores w => (List.finRange w.meters.length).map v
  let render := fun z : Pareto.Row w.meters.length (Board.Plan w) =>
    obj [("costs",toJson (scores z.1)),("withinCaps",toJson (Pareto.eligible (Board.cap w) z.1)),
         ("protocol",privatePlan b z.2)]
  let ideal := if plans.isEmpty then Json.null else toJson (scores (Pareto.ideal plans))
  let robust := if input.commonScale then
      match Pareto.robust plans with
      | none => Json.null
      | some (v,z) => obj [("worstRegret",toJson v),("costs",toJson (scores z.1))]
    else Json.null
  return obj [("title",toJson b.title),("accounts",toJson meters),
    ("idealByAccount",ideal),("frontier",toJson (plans.map render)),
    ("unconstrainedRegret",robust),
    ("feasibleWithinCaps",toJson (plans.any (fun z => Pareto.eligible (Board.cap w) z.1)))]

deriving instance FromJson, ToJson for Capacity.Result
deriving instance FromJson, ToJson for Capacity.Job
deriving instance FromJson, ToJson for Capacity.Brief

def capacity (w : Capacity.Brief) : Result Json := do
  let k := w.resources.length
  names "modes" w.modes
  names "resources" w.resources
  requireThat (k > 0 && w.initial.length == k) "Provide an initial balance per resource"
  for m in w.modes do
    names s!"workflows in {m}" ((w.jobs.filter (fun j => j.mode == m)).map Capacity.Job.name)
  for j in w.jobs do
    requireThat (w.modes.contains j.mode) s!"Unknown mode {j.mode} for {j.name}"
    for o in [j.no,j.yes] do
      requireThat (w.modes.contains o.next) s!"Unknown destination {o.next} for {j.name}"
      requireThat (o.earn.length == k && o.spend.length == k)
        s!"{j.name} needs one allowance and charge per resource on each outcome"
  let start := w.modes.idxOf w.start
  if h : start < w.modes.length then
    let a : Capacity.Mode w := ⟨start,h⟩
    match Capacity.run w a with
    | .error n => return obj [("title",toJson w.title),("status","unsustainable"),
        ("infeasibleByJob",toJson n)]
    | .ok rows =>
      let showRow := fun i : Fin rows.length =>
        let z := rows.get i
        obj [("id",toJson i.val),("mode",toJson (Capacity.name w z.1.mode)),
          ("requires",toJson ((List.finRange _).map z.1.balance)),
          ("workflow",toJson (w.jobs.get z.2).name),
          ("false",toJson (Capacity.jump w rows i false)),("true",toJson (Capacity.jump w rows i true))]
      return obj [("title",toJson w.title),("status","sustainable"),
        ("resources",toJson w.resources),("initialRow",toJson (Capacity.firstRow w a rows)),
        ("controller",toJson ((List.finRange rows.length).map showRow)),
        ("controllerBits",toJson (digits rows.length))]
  else throw s!"Unknown initial mode {w.start}"

structure Signals where
  deferrals : Nat
  lead : Nat
  losses : Nat
  includeTables : Bool
  deriving FromJson, ToJson

def bitTable {m : Nat} (a : Beacon.Reader (Fin m)) :=
  (List.finRange m).map fun i =>
    let step := fun b => obj [("fire",toJson (a.emit i b)),("next",toJson (a.move i b).val)]
    obj [("state",toJson i.val),("absent",step false),("present",step true)]

def leadTable {m : Nat} (a : Notice.Device (Fin m)) (r : Nat) :=
  (List.finRange m).map fun i =>
    let step := fun b => obj [("fire",toJson (a.act i b)),("next",toJson (a.next i b).val)]
    obj [("state",toJson i.val),("absent",step none),
      ("byLead",toJson ((List.range (r+1)).map (fun j => step (some j))))]

def signals (b : Signals) : Result Json := do
  let n := b.deferrals
  let q := b.lead
  let r := b.losses
  requireThat (q ≤ n && r ≤ n) "lead and losses cannot exceed deferrals"
  let showBit := fun m => obj [("states",toJson m),("bits",toJson (digits m))]
  let pulse := Beacon.worker (p := n-q) (q := q) (Nat.le_refl _)
  let clock := Pulse.clock (n := n) (Nat.le_refl _) q
  let labels := Notice.countdown (r := r) (Nat.le_refl _)
  let plain := Blink.controller n r
  return obj [("cycleLength",toJson (n+1)),("solePulseAtLead",toJson q),
    ("reliable",showBit (Beacon.need (n-q) q)),("oneMissEver",showBit (n+1)),
    ("noticeSlots",toJson (r+1)),("labeled",showBit (r+1)),("unlabeled",showBit (Blink.size n r)),
    ("initialState",toJson 0),("tables",if b.includeTables then
      obj [("reliable",toJson (bitTable pulse)),("oneMissEver",toJson (bitTable clock)),
        ("labeled",toJson (leadTable labels r)),("unlabeled",toJson (bitTable plain))]
      else Json.null)]

deriving instance FromJson, ToJson for Relay.Observer
deriving instance FromJson, ToJson for Relay.Shift
deriving instance FromJson, ToJson for Relay.Brief

def relay (w : Relay.Brief) : Result Json := do
  validateTeam w.team
  names "resources" w.resources
  let k := w.resources.length
  let modes := w.shifts.map Relay.Shift.name
  names "shifts" modes
  requireThat (k > 0 && w.initial.length == k) "Provide one initial balance per resource"
  requireThat (w.perMessage.length == w.team.actors.length && w.perMessage.all (·.length == k))
    "Provide one row of charges per speaker and one column per account"
  let cases := w.team.scenarios.map Crew.Scenario.name
  for j in w.shifts do
    requireThat (modes.contains j.next) s!"Unknown successor of {j.name}"
    requireThat (j.allowance.length == k) s!"Provide one allowance per resource for {j.name}"
    names s!"cases for {j.name}" j.cases
    requireThat (!j.cases.isEmpty && j.cases.all cases.contains)
      s!"Provide a nonempty set of known cases for {j.name}"
    names s!"report sources for {j.name}" (j.channels.map Relay.Observer.name)
    for s in j.channels do
      requireThat (s.observations.length == cases.length)
        s!"{s.name} needs a label for every team scenario, in global order"
      requireThat (s.price.length == k) s!"Provide one charge per account for {s.name}"
  let start := modes.idxOf w.start
  if h : start < w.shifts.length then
    let u : Relay.Mode w := ⟨start,h⟩
    match Relay.run w u with
    | .error n => return obj [("title",toJson w.team.title),("status","unsustainable"),
        ("infeasibleByJob",toJson n)]
    | .ok rows =>
      let draw := fun i : Fin rows.length =>
        let z := rows.get i
        let s := z.2.1
        let codes := (Relay.labels s.1.observations).map (fun x => (x,toJson (s.2 x)))
        let jump := fun b => toJson (Relay.jump w rows i b)
        obj [("id",toJson i.val),("shift",toJson (w.shifts.get z.1.mode).name),
          ("requires",toJson ((List.finRange _).map z.1.balance)),
          ("protocol",privatePlan w.team z.2.2),("source",toJson s.1.name),
          ("report",obj codes),("false",jump false),("true",jump true)]
      return obj [("title",toJson w.team.title),("status","sustainable"),
        ("resources",toJson w.resources),
        ("initialRow",toJson (Energy.locate rows (Relay.initial w u))),
        ("controller",toJson ((List.finRange rows.length).map draw)),
        ("controllerBits",toJson (digits rows.length))]
  else throw s!"Unknown initial shift {w.start}"

structure Framing where
  workers : List String
  assignments : List String
  maxFrame : Nat
  deriving FromJson, ToJson

def frames {k : Nat} (jobs : List (Fin (k+1))) : List Nat → List Json
  | [] => []
  | n::ns =>
    let raw := jobs.take n
    let w : Batch.Events k raw.length := ⟨raw,rfl⟩
    let fee := Frames.price k raw.length
    let packet := Batch.write fee w
    let v := Batch.read k raw.length fee packet
    let uses := Frames.payment k raw.length packet
    let here := obj [("size",toJson n),("bits",toJson fee),
      ("packetValue",toJson (Bits.value _ packet)),
      ("counts",toJson (List.ofFn v)),("followUps",toJson (List.ofFn uses))]
    here :: frames (jobs.drop n) ns

def framing (w : Framing) : Result Json := do
  names "workers" w.workers
  requireThat (!w.workers.isEmpty && w.maxFrame > 0) "Provide workers and a positive frame limit"
  for a in w.assignments do
    requireThat (w.workers.contains a) s!"Unknown worker {a}"
  let k := w.workers.length - 1
  let encode := fun a =>
    let i := w.workers.idxOf a
    (if h : i < k+1 then ⟨i,h⟩ else 0 : Fin (k+1))
  let n := w.assignments.length
  let answer := Frames.best k w.maxFrame n
  return obj [("workers",toJson w.workers),("assignments",toJson n),
    ("minimumBits",toJson answer.1),("maxFrame",toJson w.maxFrame),
    ("immediateBits",toJson (n * Frames.price k 1)),
    ("singleFrameBitsWithoutLimit",toJson (Frames.price k n)),
    ("schedule",toJson (frames (w.assignments.map encode) answer.2))]

structure Routing where
  workers : Nat
  units : Nat
  followUps : Nat
  messages : Nat
  cycles : Nat
  deriving FromJson, ToJson

def routing (w : Routing) : Result Json := do
  requireThat (w.workers > 0 && w.messages > 0) "Use at least one worker and one message"
  let physical := w.workers * w.units
  let sizes := Buckets.width w.workers w.messages
  let reserved := sizes*w.units
  let recommended := (List.range w.workers).map (· % w.messages)
  let sensitive := obj [("largestGroup",toJson sizes),("reportByWorker",toJson recommended),
    ("maximumFollowUps",toJson (physical-reserved)),
    ("necessaryAndSufficientStock",toJson (w.cycles * (w.followUps + reserved - physical)))]
  let limited := obj [("maximumFollowUps",toJson 0),
    ("necessaryAndSufficientStock",toJson (w.cycles * w.followUps))]
  let batch := if w.workers == 2 then
      obj [("maximumFollowUps",toJson (w.units - w.units/w.messages)),
        ("necessaryAndSufficientStock",toJson (w.cycles * (w.followUps + w.units/w.messages - w.units)))]
    else Json.null
  return obj [("workers",toJson w.workers),("unitsPerWorker",toJson w.units),
    ("requestedFollowUps",toJson w.followUps),("cycles",toJson w.cycles),
    ("oneWorkerBilled",sensitive),("verdictAlone",limited),("splitBillBetweenTwoWorkers",batch)]

deriving instance FromJson, ToJson for CheckOrder.Check
deriving instance FromJson, ToJson for CheckOrder.Brief

def ratio (x y : Nat) :=
  let f := Nat.gcd x y
  obj [("numerator",toJson (x/f)),("denominator",toJson (y/f))]

def checks (b : CheckOrder.Brief) : Result Json := do
  requireThat (b.denominator > 0 && !b.checks.isEmpty) "Use at least one check and a positive denominator"
  requireThat (b.checks.all (0 < ·.time)) "All checks must have positive duration"
  names "checks" (b.checks.map CheckOrder.Check.name)
  let is := CheckOrder.list b
  let g := CheckOrder.suite b
  let toNames := fun xs : List (CheckOrder.CheckId b) => toJson (xs.map (CheckOrder.name b))
  let evidence := match CheckOrder.issue b with
    | none => Json.null
    | some xs => obj [("group",toNames xs),
        ("required",toJson (Completion.need g xs)),
        ("offered",toJson (Load.total xs (Detection.budget g (CheckOrder.original b))))]
  let delta := CheckOrder.change b
  let q := if b.preserveOrder then
      let k := CheckOrder.quota b
      obj [("maximumShare",ratio k.num k.den),
        ("limitingGroup",k.reason.map toNames |>.getD Json.null)]
    else Json.null
  let rows := if b.includeOrders then
      let l := CheckOrder.draw b
      let size := Lottery.size l
      let distribution := (l.filter (fun r => r.1 > 0)).map fun r =>
        obj [("probability",ratio r.1 size),("order",toNames r.2)]
      let targets := is.map fun i =>
        let num := Lottery.moment l (Completion.finish g i)
        obj [("check",toJson (CheckOrder.name b i)),
          ("target",ratio (b.checks.get i).target b.denominator),
          ("applied",ratio ((b.checks.get i).target + delta) b.denominator),
          ("expected",ratio num size)]
      obj [("draws",toJson distribution),("times",toJson targets)]
    else Json.null
  let t := Completion.duration g is
  let equal := obj [("minimum",ratio (Orbit.base g is) (2*t)),
    ("startInListedCycle",obj (is.map fun i => (CheckOrder.name b i,ratio (g.time i) t)))]
  let barriers := ((CheckOrder.cuts b).filter fun xs => !xs.isEmpty && xs.length < is.length).eraseDups
  let cuts := barriers.mergeSort (fun p q => p.length ≤ q.length)
  return obj [("title",toJson b.title),("status",if delta == 0 then "feasible" else "infeasible"),
    ("allClearTime",toJson t),("conflict",evidence),
    ("minimumCommonIncrease",ratio delta b.denominator),
    ("afterMinimumIncrease",obj [("mandatoryPrefixes",toJson (cuts.map toNames)),
      ("retainInputOrder",q),("policy",rows)]),("ifTargetsWereUniform",equal)]

structure View where
  name : String
  checks : List String
  deriving FromJson, ToJson

structure Publication where
  title : String
  actors : List View
  stages : List View
  rounds : Nat
  deriving FromJson, ToJson

def field (xs : List String) (j : Nat) := (xs[j]?).getD ""

def firstRoute (s : First.Staff String) (xs : List String) : Json :=
  let n := xs.length
  let path := First.route s n
  let trace := (path.zip path.tail).map fun (k,e) =>
    obj [("actor",toJson (First.speaker s n k e)),("through",toJson e),
      ("checks",toJson ((xs.drop k).take (e-k)))]
  let upto := path.getLast?.getD 0
  let complete := upto == n
  obj [("status",if complete then "feasible" else "infeasible"),
    ("minimumRounds",if complete then toJson trace.length else Json.null),
    ("ifStillGreen",toJson trace),("firstUnseen",toJson xs[upto]?)]

def publicPlan (w : Publication) : Result Json := do
  requireThat (w.rounds > 0 && !w.stages.isEmpty && !w.actors.isEmpty)
    "Provide positive rounds, stages and actors"
  names "actors" (w.actors.map View.name)
  names "stages" (w.stages.map View.name)
  let checks := w.stages.flatMap View.checks
  names "checks across stages" checks
  for g in w.stages do
    requireThat (!g.checks.isEmpty) s!"Empty stage {g.name}"
  for i in w.actors do
    names s!"checks for {i.name}" i.checks
    for x in i.checks do
      requireThat (checks.contains x) s!"Unknown check {x}"
  let lookup := fun i => ((w.actors.find? (·.name == i)).map View.checks).getD []
  let s : First.Staff String :=
    ⟨w.actors.map View.name,fun i j => (lookup i).contains (field checks j)⟩
  let a : First.Staff String :=
    ⟨s.people,fun i j => (w.stages[j]?.map (fun g => g.checks.all (lookup i).contains)).getD false⟩
  let n := checks.length
  let verdict := match First.makeCover s n with
    | none => obj [("status","infeasible")]
    | some cs =>
      let k := cs.length
      let groups := First.arrange cs (First.planSizes w.rounds k)
      obj [("status","feasible"),("allowedRounds",toJson w.rounds),
        ("strictlyBinaryPossible",toJson (k == 1)),
        ("minimumPublicRecords",toJson (First.minimum w.rounds k)),
        ("additionalRecordsIfCoverGrowsByOne",toJson (2^(k/w.rounds) : Nat)),
        ("minimumCover",toJson cs),("ifStillGreen",toJson (groups.filter (!·.isEmpty))),
        ("lowerBoundFromDisjointStarts",toJson (First.aloneAtStarts s n))]
  return obj [("title",toJson w.title),("firstCheckOnly",firstRoute s checks),
    ("firstStageOnly",firstRoute a (w.stages.map View.name)),("yesOrNoWithMinimumDisclosure",verdict)]

deriving instance FromJson, ToJson for Contamination.Check
deriving instance FromJson, ToJson for Contamination.Case
deriving instance FromJson, ToJson for Contamination.Work

def provenance (w : Contamination.Work) : Result Json := do
  names "sources" w.sources
  names "checks" (w.checks.map (·.name))
  names "cases" (w.cases.map (·.name))
  requireThat (!w.cases.isEmpty) "Declare at least one case"
  for x in w.checks do
    names s!"{x.name} dependencies" x.depends
    requireThat (x.depends.all w.sources.contains) s!"Unknown source for {x.name}"
  for x in w.cases do
    requireThat (!x.decision.trim.isEmpty && x.readings.length == w.checks.length)
      s!"{x.name} must have a decision and one reading per check"
  let meta := [("title",toJson w.title),("sourcesToRemove",toJson (Contamination.quota w))]
  match Contamination.missing w with
  | some (x,y,ds) =>
    let left := ds.take w.failures
    let right := if w.identified then left else ds.drop w.failures
    return obj (meta ++ [("status",toJson "impossible"),
      ("firstCase",toJson (w.cases.get x).name),("secondCase",toJson (w.cases.get y).name),
      ("badInFirst",toJson left),("badInSecond",toJson right)])
  | none =>
    match Contamination.solve w with
    | none => throw "Inconsistent provenance result"
    | some (v,d) =>
      let keep := ((List.finRange _).filter d).map fun i => (w.checks.get i).name
      return obj (meta ++ [("status",toJson "feasible"),("cost",toJson v),("choose",toJson keep)])

structure Faults where
  sources : List String
  replies : List Bool
  deriving FromJson, ToJson

def faults (q : Faults) : Result Json := do
  names "sources" q.sources
  let n := q.sources.length
  requireThat (3 ≤ n) "This experiment needs at least three sources"
  let mut p := Elimination.start n
  let limit := Elimination.cost p
  let mut trace := #[]
  let pair := fun (p : Elimination.Pool) =>
    let test := Elimination.next p
    [field q.sources test.1,field q.sources test.2].eraseDups
  for r in q.replies do
    requireThat (Elimination.cost p > 0) "A verdict was already reached before the last reply"
    let old := pair p
    p := Elimination.step p (Elimination.next p) r
    trace := trace.push (obj [("bypass",toJson old),("returned",toJson r),
      ("remainingWorstCase",toJson (Elimination.cost p))])
  let done := Elimination.cost p == 0
  let ids := fun xs => List.map (field q.sources) xs
  return obj [("fixedChecks",toJson (n*(n-1)/2)),("adaptiveLimit",toJson limit),
    ("trace",toJson trace),("remainingWorstCase",toJson (Elimination.cost p)),
    ("nextBypass",if done then .null else toJson (pair p)),
    ("verdict",if done then toJson p.no.isEmpty else .null),
    ("possibleIfTrue",toJson (ids (p.both ++ p.yes))),
    ("possibleIfFalse",toJson (ids (p.both ++ p.no)))]

deriving instance FromJson, ToJson for IndependentReadings.Group
deriving instance FromJson, ToJson for IndependentReadings.Work

def agreement (w : IndependentReadings.Work) : Result Json := do
  names "cases" w.cases
  requireThat (!w.cases.isEmpty) "Include at least one case"
  names "required" w.required
  names "forbidden" w.forbidden
  names "groups" (w.groups.map (·.name))
  requireThat ((w.required ++ w.forbidden).all w.cases.contains) "Undeclared forced case"
  for g in w.groups do
    names g.name g.members
    requireThat (g.members.all w.cases.contains) s!"Unknown case in {g.name}"
  let list := fun p => ((IndependentReadings.all w).filter p).map (fun x => w.cases.get x)
  let row := fun p => obj [("positive",toJson (list p)),("split",toJson
    ((w.groups.filter (CommonDecision.mixed (IndependentReadings.job w) p)).map (·.name)))]
  match IndependentReadings.solve w with
  | none => return obj [("title",toJson w.title),("status",toJson "impossible")]
  | some (v,_) =>
    let choices := IndependentReadings.winners w v
    let low := IndependentReadings.strict w choices
    let high := IndependentReadings.generous w choices
    return obj [("title",toJson w.title),("status",toJson "feasible"),("minimum",toJson v),
      ("optimalPolicies",toJson choices.length),
      ("conservative",row low),("permissive",row high),
      ("flexible",toJson (list (fun x => low x != high x)))]

deriving instance FromJson, ToJson for Architecture.State
deriving instance FromJson, ToJson for Architecture.Artifact
deriving instance FromJson, ToJson for Architecture.Work

structure ReadingTrial where
  reader : String
  identified : List String
  values : List String
  events : List String
  deriving FromJson, ToJson

structure TrialSet where
  job : Architecture.Work
  trials : List ReadingTrial
  deriving FromJson, ToJson

open Architecture in
def design (input : TrialSet) : Result Json := do
  let w := input.job
  let labels := w.states.map (·.name)
  let artifacts := w.artifacts.map (·.name)
  names "readers" w.readers
  names "events" w.events
  names "states" labels
  names "sources" w.sources
  names "artifacts" artifacts
  requireThat (!w.readers.isEmpty && !labels.isEmpty) "Include readers and possible states"
  for x in w.states do
    requireThat (x.next.length == w.events.length && x.next.all labels.contains)
      s!"Supply one defined next state per event for {x.name}"
    requireThat (x.allow.eraseDups == x.allow) s!"Duplicate permission in {x.name}"
  for a in w.artifacts do
    names s!"Readers of {a.name}" a.readers
    names s!"Sources of {a.name}" a.depends
    requireThat (a.readers.all w.readers.contains && a.depends.all w.sources.contains)
      s!"Undeclared reader or source on {a.name}"
    requireThat (a.values.length == w.states.length) s!"Supply one reading per state for {a.name}"
  for t in input.trials do
    names "identified" t.identified
    requireThat (w.readers.contains t.reader && t.values.length == w.artifacts.length &&
      t.events.all w.events.contains) "A trial needs a known reader, one value per artifact and known events"
    requireThat ((w.identified || t.identified.isEmpty) && t.identified.length ≤ w.failures &&
      t.identified.all w.sources.contains) "Invalid fault disclosure for this trial"
  match build w with
  | none => return obj [("title",toJson w.title),("status",toJson "impossible")]
  | some (v,p,d) =>
    let pick := fun (q : Installed w) => ((devices w).filter q).map (fun i => w.artifacts.get i |>.name)
    let repsList := reps w p
    let encode := fun x => Classes.label (relation w p) x repsList
    let ev := List.finRange w.events.length
    let table := repsList.map fun x => obj [("code",toJson (encode x)),("action",toJson (p x)),
      ("onEvent",toJson (ev.map fun e => encode (step w x e)))]
    let readers := w.readers.map fun r => obj [("reader",toJson r),
      ("reads",toJson (pick (active w d r)))]
    let assigned := (states w).map fun x => obj [("case",toJson (w.states.get x).name),
      ("action",toJson (p x)),("code",toJson (encode x))]
    let mut trials := #[]
    for t in input.trials do
      let z : Reading w := (t.identified,fun i => t.values[i.val]?.getD "")
      match initial w p d t.reader z with
      | none => trials := trials.push (obj [("reader",toJson t.reader),("status",toJson "inconsistent")])
      | some k =>
        let mut now := k
        let mut path := #[k]
        for e in t.events do
          if let some x := repsList[now]? then
            let j := w.events.idxOf e
            if ok : j < w.events.length then
              now := encode (step w x ⟨j,ok⟩)
              path := path.push now
        trials := trials.push (obj [("reader",toJson t.reader),("status",toJson "decoded"),
          ("path",toJson path),("actions",toJson (path.map fun i => repsList[i]?.map p))])
    return obj [("title",toJson w.title),("status",toJson "feasible"),("total",toJson v),
      ("installed",toJson (pick d)),("setup",toJson (fee w d)),("readers",toJson readers),
      ("bitsPerReader",toJson (width w p)),("states",toJson repsList.length),
      ("assignments",toJson assigned),("events",toJson w.events),("controller",toJson table),
      ("trials",toJson trials)]

structure Input where
  kind : String
  input : Json
  deriving FromJson, ToJson

def solve (value : Json) : Result Json := do
  let file : Input ← strict value
  match file.kind with
  | "design" => design (← strict file.input)
  | "portfolio" => portfolio (← strict file.input)
  | "framing" => framing (← strict file.input)
  | "routing" => routing (← strict file.input)
  | "public" => publicPlan (← strict file.input)
  | "checks" => checks (← strict file.input)
  | "relay" => relay (← strict file.input)
  | "signals" => signals (← strict file.input)
  | "capacity" => capacity (← strict file.input)
  | "frontier" => frontier (← strict file.input)
  | "team" => team (← strict file.input)
  | "quorum" => summarize (← strict file.input)
  | "latency" => latency (← strict file.input)
  | "joint" => joint (← strict file.input)
  | "calendar" => calendar (← strict file.input)
  | "rate" => rate (← strict file.input)
  | "dynamic" => stateful (← strict file.input)
  | "checkpoints" => checkpoints (← strict file.input)
  | "provenance" => provenance (← strict file.input)
  | "faults" => faults (← strict file.input)
  | "agreement" => agreement (← strict file.input)
  | "refresh" => refresh (← strict file.input)
  | "batches" => batches (← batchesInput file.input)
  | "rolling" => alarms (← strict file.input)
  | "migrate" => migrate (← strict file.input)
  | "context" => context (← strict file.input)
  | other => throw s!"Unknown study kind '{other}'"

def file (path : String) : IO Json := do
  let source ← IO.FS.readFile path
  match Json.parse source >>= solve with
  | .ok output => return output
  | .error msg => throw (.userError s!"{path}: {msg}")

def usage := "Usage: lab [--compact] FILE.json\n       lab --batch FILE.json ...\nSee docs/Lab.md and examples/ for study formats."

end Lab

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--help"] => IO.println Lab.usage
    | ["--compact",path] => IO.println (← Lab.file path).compress
    | ["--batch"] => IO.eprintln Lab.usage; return (2 : UInt32)
    | "--batch"::files => IO.println (toJson (← files.mapM Lab.file)).compress
    | [path] => IO.println (← Lab.file path).pretty
    | _ => IO.eprintln Lab.usage; return (2 : UInt32)
    return (0 : UInt32)
  catch e =>
    IO.eprintln s!"lab: {e}"
    return (1 : UInt32)
