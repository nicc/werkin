import Delegation.Shortlist
import Delegation.Guarantee

/-!
Use threshold groups both to reject inconsistent targets and to find
the tight groups in the recursive construction. Listing every order
in the resulting mixture can still be expensive.
-/
namespace Delegation.Completion
open Subset Load Lottery

variable {X : Type} [DecidableEq X] (g : Suite X)
variable {ws xs : List X} {u : X → Nat} {i j : X}

def fixPair (i j : X) : Mask X := ⟨fun x => decide (x = i),fun x => decide (x = j)⟩

theorem eligible_pair (hi : i ∈ ws) (hj : j ∈ ws) :
    Eligible (fixPair i j) ws xs ↔ Part xs ws ∧ i ∈ xs ∧ j ∉ xs := by
  constructor
  · rintro ⟨part,rule⟩
    exact ⟨part,(rule i hi).1 (by simp [fixPair]),(rule j hj).2 (by simp [fixPair])⟩
  · rintro ⟨part,inc,exc⟩
    exact ⟨part,fun a _ => by simp [fixPair]; exact
      ⟨fun h => h.symm ▸ inc,fun h => h.symm ▸ exc⟩⟩

def scan (ws : List X) (u : X → Nat) (i j : X) :=
  let xs := shortlist g (fixPair i j) ws u
  (Score.best (xs.map (fun s => (gap g u s,s)))).getD (0,[])

theorem scanned (clean : ws.Nodup) (u : X → Nat)
    (hi : i ∈ ws) (hj : j ∈ ws) (diff : i ≠ j) :
    Cut g ws u i j (scan g ws u i j).1 (scan g ws u i j).2 := by
  let v := fixPair i j
  let xs := shortlist g v ws u
  let rows := xs.map fun s => (gap g u s,s)
  have head : (gap g u (group g v ws u 0),group g v ws u 0) ∈ rows :=
    List.mem_map.mpr ⟨_,listed g v ws u 0,rfl⟩
  obtain ⟨z,hit,_⟩ := Score.best_le head
  obtain ⟨mem,least⟩ := Score.best_spec hit
  obtain ⟨ys,here,rfl⟩ := List.mem_map.mp mem
  have consistent : ∀ x, x ∈ ws → v.must x → v.skip x = false := by
    intro x _ h
    have eq : x = i := of_decide_eq_true h
    simp [v,fixPair,eq,diff]
  obtain ⟨valid,inc,exc⟩ := (eligible_pair hi hj).mp (good_group g v clean consistent here)
  change Cut g ws u i j ((Score.best rows).getD (0,[])).1 ((Score.best rows).getD (0,[])).2
  rw [hit,Option.getD_some]
  refine ⟨valid,inc,exc,rfl,?_⟩
  intro as sub yes no
  have crit := improve g v clean ((eligible_pair hi hj).mpr ⟨sub,yes,no⟩) u
  have existsRow : (gap g u (group g v ws u (duration g as)),group g v ws u (duration g as)) ∈ rows :=
    List.mem_map.mpr ⟨_,listed g v ws u _,rfl⟩
  refine Nat.le_trans (least _ existsRow) ?_
  dsimp only [gap] at *
  omega

def fork (go : List X → (X → Nat) → Deck X) (ws : List X) (u : X → Nat) (i j : X) :=
  let l := scan g ws u i j
  let left := piece g go ws u i j l
  if l.1 = 0 then left else
    let r := scan g ws u j i
    let right := piece g go ws u j i r
    if r.1 = 0 then right else mix r.1 l.1 left right

theorem forked {go : List X → (X → Nat) → Deck X} (sub : Smaller g go ws)
    (clean : ws.Nodup) (ok : Legal g ws u) (hi : i ∈ ws) (hj : j ∈ ws) (ne : i ≠ j) :
    Meets g ws u (fork g go ws u i j) := by
  have a := scanned g clean u hi hj ne
  have b := scanned g clean u hj hi (Ne.symm ne)
  have l := peel g sub clean ok hj a
  have r := peel g sub clean ok hi b
  unfold fork
  dsimp only
  split
  · rename_i eq
    rw [eq,unchanged] at l; exact l
  · split
    · rename_i eq
      rw [eq,unchanged] at r; exact r
    · exact blend g l r (by omega) (fun x => Nat.le_of_eq (reverse (fits g a) (fits g b) x))

def build : Nat → List X → (X → Nat) → Deck X
  | 0,ws,_ => point ws
  | _+1,[],_ => point []
  | _+1,[i],_ => point [i]
  | n+1,i::j::xs,u => fork g (build n) (i::j::xs) u i j

theorem assembled {n : Nat} (room : ws.length ≤ n) (clean : ws.Nodup) (ok : Legal g ws u) :
    Meets g ws u (build g n ws u) := by
  induction n generalizing ws u with
  | zero => exact trivial_order g (by omega) ok
  | succ n ih =>
    have sub : Smaller g (build g n) ws := fun _ h c _ legal => ih (by omega) c legal
    match ws with
    | [] => exact trivial_order g (by simp) ok
    | [i] => exact trivial_order g (by simp) ok
    | i::j::xs =>
      have ne : i ≠ j := fun eq => (List.nodup_cons.mp clean).1 (by simp [eq])
      exact forked g sub clean ok (by simp) (by simp) ne

def run (ws : List X) (u : X → Nat) : Except (List X) (Deck X) :=
  match violation g ws u with
  | some xs => .error xs
  | none => .ok (build g ws.length ws u)

theorem found (clean : ws.Nodup) {l : Deck X} (hit : run g ws u = .ok l) :
    Meets g ws u l := by
  rw [run] at hit
  split at hit
  · contradiction
  · rename_i h
    cases hit
    exact assembled g (Nat.le_refl _) clean ((screen g clean).mp h)

theorem no_tree (clean : ws.Nodup) {h : X → Nat}
    (miss : run g ws (Detection.budget g h) = .error xs) :
    Part xs ws ∧ total xs (Detection.budget g h) < need g xs ∧
    ¬ ∃ l, Detection.Fair g ws h l := by
  rw [run] at miss
  split at miss
  · rename_i h
    cases miss
    obtain ⟨sub,small⟩ := evidence g clean h
    exact ⟨sub,small,fun ⟨_,fair⟩ => Nat.not_lt_of_le (Detection.required _ fair _ sub) small⟩
  · contradiction

end Delegation.Completion
