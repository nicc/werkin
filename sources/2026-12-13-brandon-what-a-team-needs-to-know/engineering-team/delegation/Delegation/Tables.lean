import Std

/-!
Finite function enumeration by lookup tables. The proof is extensional.
The default value is unconstrained outside the stated domain. The runtime
code never needs equality of functions or an oracle for function space.
-/
namespace Delegation.Tables

variable {X Y : Type} [DecidableEq X]

def patch (key : X) (v : Y) (f : X → Y) (x : X) : Y :=
  if key = x then v else f x

def enum (out : List Y) (fallback : Y) : List X → List (X → Y)
  | [] => [fun _ => fallback]
  | k::ks =>
    let tail := enum out fallback ks
    out.flatMap fun y => tail.map (patch k y)

theorem on_keys {ys : List Y} (fallback : Y) (keys : List X) (f : X → Y)
    (out : ∀ k, k ∈ keys → f k ∈ ys) :
    ∃ g, g ∈ enum ys fallback keys ∧ ∀ k, k ∈ keys → g k = f k := by
  induction keys with
  | nil => exact ⟨fun _ => fallback, List.mem_cons_self, by simp⟩
  | cons k ks ih =>
    obtain ⟨g,mem,ok⟩ := ih (fun l hl => out l (List.mem_cons_of_mem _ hl))
    refine ⟨patch k (f k) g, ?_, ?_⟩
    · rw [enum]
      exact List.mem_flatMap.mpr ⟨f k, out k List.mem_cons_self, List.mem_map.mpr ⟨g,mem,rfl⟩⟩
    · intro l hl
      by_cases h : k = l
      · simp [patch,h]
      · have lmem := (List.mem_cons.mp hl).resolve_left (Ne.symm h)
        simp [patch,h,ok l lmem]

theorem all_functions {ys : List Y} {keys : List X} (fallback : Y)
    (domain : ∀ k, k ∈ keys) (range : ∀ y, y ∈ ys) (f : X → Y) :
    f ∈ enum ys fallback keys := by
  obtain ⟨g,mem,point⟩ := on_keys (ys := ys) fallback keys f (fun _ _ => range _)
  have eq : g = f := funext fun x => point x (domain x)
  exact eq ▸ mem

/-- Any generated function uses outputs from the catalog on enumerated keys. -/
theorem only_values {ys : List Y} {keys : List X} {fallback : Y} {f : X → Y}
    (mem : f ∈ enum ys fallback keys) {k : X} (hk : k ∈ keys) : f k ∈ ys := by
  induction keys generalizing f with
  | nil => simp at hk
  | cons j js ih =>
    rw [enum] at mem
    obtain ⟨y,hy,t⟩ := List.mem_flatMap.mp mem
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp t
    by_cases h : j = k
    · simpa [patch,h] using hy
    · simpa [patch,h] using ih hg ((List.mem_cons.mp hk).resolve_left (Ne.symm h))

end Delegation.Tables
