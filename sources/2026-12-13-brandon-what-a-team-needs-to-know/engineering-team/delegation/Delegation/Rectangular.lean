import Delegation.Session

/-!
Why coordinatewise maxima are exact here. A history making one
particular account tight need not be tight on any other account.
Yet the next case can be chosen independently after that history.
A policy with only the public bit cannot treat those histories differently.
-/
namespace Delegation.Session
open Dickson Energy Pareto

variable {d k : Nat} {Q W M : Type} (t : Brief d k Q W)
variable {menu : Fin d → List Q} {n : Nat} {x : Position d k}
variable {a : Machine M Q} {m : M}

def Witnesses (a : Machine M Q) (n : Nat) (m : M) (x : Position d k) :=
  (∃ y, y.mode = x.mode ∧ Handles t a n m y) ∧
  ∀ i, ∃ y, y.mode = x.mode ∧ y.balance i ≤ x.balance i ∧ Handles t a n m y

theorem advance (live : viable t) (proof : Witnesses t a (n+1) m x)
    {p : Q} (better : Better t x.mode p (a.action m)) (b : Bool) :
    Can (game t menu) x p b ∧
      Witnesses t a n (a.next m b) (step (game t menu) x p b) := by
  have dest := (better b).1
  have pay := (better b).2
  have test (i : Fin k) :
      worst t x.mode p b i ≤ x.balance i + t.earn x.mode p b i ∧
      ∃ y, y.mode = t.target x.mode p b ∧
        y.balance i ≤ x.balance i + t.earn x.mode p b i - worst t x.mode p b i ∧
        Handles t a n (a.next m b) y := by
    obtain ⟨y,mode,balance,good⟩ := proof.2 i
    have valid := good.1
    obtain ⟨w,inCase,attained⟩ := reaches (fun v => t.spend y.mode (a.action m) v i)
      (live _ _ valid b)
    obtain ⟨can,next⟩ := good.2 b w inCase
    have possible := can i
    change t.spend y.mode _ w i = worst t y.mode _ b i at attained
    rw [attained,mode] at possible
    have := pay i
    refine ⟨by omega,actual t y (a.action m) b w,?_,?_,next⟩
    · change t.target y.mode _ b = _
      rw [mode,dest]
    · change y.balance i + t.earn y.mode _ b i - t.spend y.mode _ w i ≤ _
      rw [attained,mode]; omega
  refine ⟨fun i => (test i).1,?_,fun i => (test i).2⟩
  obtain ⟨y,mode,good⟩ := proof.1
  have ex : ∃ w, w ∈ t.cases y.mode (a.action m) b :=
    List.exists_mem_of_ne_nil _ (live _ _ good.1 b)
  obtain ⟨w,mem⟩ := ex
  refine ⟨_,?_,(good.2 b w mem).2⟩
  change t.target y.mode _ b = t.target x.mode p b
  rw [mode,dest]

theorem necessary (live : viable t) (full : Complete t menu)
    (proof : Witnesses t a n m x) : Alive (game t menu) n x := by
  induction n generalizing m x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,mode,good⟩ := proof.1
    have valid := good.1
    rw [mode] at valid
    obtain ⟨p,here,better⟩ := full.covers _ _ valid
    refine ⟨p,here,?_⟩
    intro b
    obtain ⟨can,next⟩ := advance t (menu := menu) live proof better b
    exact ⟨can,ih next⟩

theorem initial (h : Handles t a n m x) : Witnesses t a n m x :=
  ⟨⟨x,rfl,h⟩,fun _ => ⟨x,rfl,Nat.le_refl _,h⟩⟩

theorem finite (live : viable t) (full : Complete t menu) (x : Position d k) :
    (∀ h, ∃ M : Type, ∃ p : Machine M Q, ∃ start, Handles t p h start x) ↔
    (∃ c, ∃ p : Machine (Fin c) Q, ∃ start, Lasts t p start x) := by
  constructor
  · intro any
    have win : ∀ h, Alive (game t menu) h x := by
      intro h
      obtain ⟨_,_,_,proof⟩ := any h
      exact necessary t live full (initial _ proof)
    obtain ⟨c,p,s,all⟩ := (compact _ _).mpr win
    exact ⟨c,p,s,fun h => follows _ full (below_refl _) (all h)⟩
  · rintro ⟨c,p,s,ok⟩ h
    exact ⟨Fin c,p,s,ok h⟩

theorem synthesized (live : viable t) (full : Complete t menu) (x : Position d k) :
    (∃ rows, install (game t menu) x = .ok rows) ↔
      ∃ M : Type, ∃ p : Machine M Q, ∃ start, Lasts t p start x := by
  constructor
  · rintro ⟨rows,hit⟩
    obtain ⟨start,closed,_⟩ := installed _ hit
    have valid := keeps _ closed _ (located start)
    exact ⟨Fin _,_,_,fun h => follows _ full (below_refl _) (valid h)⟩
  · rintro ⟨M,p,s,all⟩
    cases result : install (game t menu) x with
    | ok rows => exact ⟨rows,rfl⟩
    | error h => exact (refused _ result (necessary _ live full (initial _ (all h)))).elim

theorem unavoidable (live : viable t) (full : Complete t menu)
    (fail : install (game t menu) x = .error n) : ¬ Handles t a n m x :=
  fun valid => refused _ fail (necessary _ live full (initial _ valid))

end Delegation.Session
