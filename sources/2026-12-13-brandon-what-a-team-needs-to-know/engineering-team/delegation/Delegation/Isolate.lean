import Delegation.Maintenance

/-!
Independent failure domains. Each legal unit step has one public
acknowledgment, and each hidden state follows a deterministic transition.
A rank certificate gives the exact number of steps, regardless of
the order in which independent domains are serviced.
-/
namespace Delegation.Isolate
open Experiment Planner

structure Process where
  World : Type
  Command : Type
  Config : Type
  menu : List Command
  allow : Command → World → Bool
  effect : Command → World → World
  done : World → Bool
  cases : Config → List World
  start : Config
  tick : Config → Command → Config
  rank : Config → Nat

variable (p : Process)

def task : Task p.World p.Command Unit where
  actions := [()]
  moves := p.menu
  ok w _ := p.done w
  after q w b := if !b && p.allow q w then [p.effect q w] else []
  extra _ := 0

def Ready (x : p.Config) (q : p.Command) := ∀ w, w ∈ p.cases x → p.allow q w = true
def Done (x : p.Config) := ∀ w, w ∈ p.cases x → p.done w = true

structure Ranked : Prop where
  commands : ∀ q, q ∈ p.menu
  cleared : ∀ x, Done p x ↔ p.rank x = 0
  corresponds : ∀ x q, (p.cases x).map (p.effect q) = p.cases (p.tick x q)
  decrease : ∀ x q, Ready p x q → p.rank (p.tick x q) + 1 = p.rank x
  progress : ∀ x, 0 < p.rank x → ∃ q, Ready p x q

theorem full (cert : Ranked p) : Full (task p) :=
  ⟨fun a => by cases a; exact List.mem_cons_self,cert.commands⟩

theorem legal (x : p.Config) (q : p.Command) :
    (∀ w, w ∈ p.cases x → live (task p) q w = true) ↔ Ready p x q := by
  have same (w : p.World) : live (task p) q w = p.allow q w := by
    cases e : p.allow q w <;> simp [live,task,e]
  simp only [same,Ready]

theorem evolves (cert : Ranked p) (x : p.Config) (q : p.Command) (ready : Ready p x q) :
    update (task p) (p.cases x) q false = p.cases (p.tick x q) ∧
    update (task p) (p.cases x) q true = [] := by
  rw [← cert.corresponds x q]
  have changes (ws : List p.World) (ok : ∀ w, w ∈ ws → p.allow q w = true) :
      update (task p) ws q false = ws.map (p.effect q) ∧ update (task p) ws q true = [] := by
    induction ws with
    | nil => exact ⟨rfl,rfl⟩
    | cons w ws ih =>
      obtain ⟨l,r⟩ := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
      simp only [update,List.flatMap_cons] at l r ⊢
      rw [l,r]
      simp [task,ok w List.mem_cons_self]
  exact changes _ ready

theorem empty_done (cert : Ranked p) (x : p.Config) (pos : 0 < p.rank x) : p.cases x ≠ [] := by
  intro eq
  have zero := (cert.cleared x).mp (by simp [Done,eq])
  omega

theorem necessary (cert : Ranked p) {x : p.Config} {d : Nat} {r : Plan p.Command Unit}
    (ok : Sure (task p) (p.cases x) d r) : p.rank x ≤ d := by
  induction r generalizing x d with
  | stop a =>
    have zero : p.rank x = 0 := (cert.cleared x).mp (fun w hw => ok w hw)
    omega
  | ask q l r il ir =>
    by_cases pos : 0 < p.rank x
    · obtain ⟨allowed,paid,left,_⟩ := (residual _ (empty_done p cert x pos)).mp ok
      have can := (legal p x q).mp allowed
      rw [(evolves p cert x q can).1] at left
      have bound := il left
      have eq := cert.decrease x q can
      rw [fee] at bound paid
      omega
    · omega

theorem exact_time (cert : Ranked p) (x : p.Config) (d : Nat) :
    Possible (task p) (p.cases x) d ↔ p.rank x ≤ d := by
  refine ⟨fun ⟨_,ok⟩ => necessary p cert ok,?_⟩
  induction d generalizing x with
  | zero =>
    intro le
    exact ⟨.stop (),fun w hw => (cert.cleared x).mpr (by omega) w hw⟩
  | succ d ih =>
    intro le
    by_cases zero : p.rank x = 0
    · exact ⟨.stop (),fun w hw => (cert.cleared x).mpr zero w hw⟩
    have pos : 0 < p.rank x := by omega
    obtain ⟨q,allow⟩ := cert.progress x pos
    have eq := cert.decrease x q allow
    obtain ⟨l,ok⟩ := ih (p.tick x q) (by omega)
    obtain ⟨left,right⟩ := evolves p cert x q allow
    refine ⟨.ask q l (.stop ()),(residual _ (empty_done p cert x pos)).mpr
      ⟨(legal p x q).mpr allow,Nat.succ_le_succ (Nat.zero_le d),?_,?_⟩⟩
    · rw [left]; exact ok
    · rw [right]; intro w h; contradiction

def stack (n : Nat) : Process where
  World := Counter.Site n
  Command := Fin n
  Config := Counter.Flag n
  menu := List.finRange n
  allow q w := Counter.permitted q w.1 w.2
  effect q w := (w.1, Counter.write q w.1 w.2)
  done w := !w.2
  cases := Counter.current
  start := Counter.initial n
  tick := Counter.change
  rank := Counter.rank n

theorem stack_ranked (n : Nat) : Ranked (stack n) := by
  have eq (x : Counter.Flag n) (q : Fin n) :
      Ready (stack n) x q ↔ Counter.Ready x q := by
    change (∀ w, w ∈ Counter.current x → _) ↔ _
    rw [Counter.each]
    rfl
  refine ⟨Counting.all_fin,?_,?_,?_,?_⟩
  · intro x
    change (∀ w, w ∈ Counter.current x → (!w.2) = true) ↔ Counter.rank n x = 0
    rw [Counter.each,Counter.zero_iff]
    simp
  · intro x q
    simp [stack,Counter.current,List.map_map,Function.comp_def,Counter.change]
  · exact fun x q h => Counter.decreases x q ((eq _ _).mp h)
  · intro x pos
    obtain ⟨q,h⟩ := Counter.can_move x pos
    exact ⟨q,(eq _ _).mpr h⟩

end Delegation.Isolate
