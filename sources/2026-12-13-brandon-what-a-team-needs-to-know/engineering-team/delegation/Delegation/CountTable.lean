import Delegation.CountCache

/-! A tabulated policy. With r unobserved flags and j previous positive
answers, the entry gives the recommended width and optimal record count. -/
namespace Delegation.Symmetric.Cache
open Thresholds Retool

def choose (d m : Nat) (K : Keys) (f : Nat → Nat) :=
  if d = 0 then
    let b := if active m K then m else 0
    (b,f b)
  else cheapest f m

def step (N d : Nat) (K : Keys) (p : Policy) : Policy :=
  let a := curves N p
  tab N fun m => tab (N-m) fun j =>
    choose d m (offset K j) (fun b => atPoint a (m-b) b j)

def build (N : Nat) (K : Keys) : Nat → Policy
  | 0 => #[]
  | d+1 => step N d K (build N K d)

variable {N d r b j m : Nat} {p : Policy} {K : Keys}

theorem cheap_eq {f g : Nat → Nat} (same : ∀ i, i ≤ m → f i = g i) :
    cheapest f m = cheapest g m := by
  induction m with
  | zero => simp [cheapest,same _ (Nat.le_refl _)]
  | succ m ih =>
    rw [cheapest,cheapest,ih (fun i h => same i (by omega)),same _ (Nat.le_refl _)]

theorem choose_eq {f g : Nat → Nat} (same : ∀ i, i ≤ m → f i = g i) :
    choose d m K f = choose d m K g := by
  unfold choose
  split
  · cases h : active m K <;> simp [h,same m (Nat.le_refl _),same 0 (Nat.zero_le _)]
  · exact cheap_eq same

theorem update (h : Built N d K p) : Built N (d+1) K (step N d K p) := by
  intro m j fits
  rw [score,step,fetch (by omega : m ≤ N),fetch (by omega : j ≤ N-m)]
  rw [plan]
  apply choose_eq
  intro b le
  exact point h (by omega : m-b+b+j ≤ N)

theorem built (N : Nat) (K : Keys) (d : Nat) : Built N d K (build N K d) := by
  induction d with
  | zero =>
    intro r j _
    simp [build,score,entry,plan]
  | succ d ih => exact update ih

def result (n : Nat) (K : Keys) (d : Nat) := score (build n K d) n 0

theorem computed (n : Nat) (K : Keys) (d : Nat) : result n K d = plan d n K :=
  built n K d _ _ (Nat.le_refl n)

theorem right {A : Type} {f : Nat → A} (e : Changes f K) (n c : Nat) (pos : 0 < d) :
    Within n f d c ↔ (result n K d).2 ≤ c := by
  rw [computed,optimal e n pos]
  rfl

def tables (N : Nat) (K : Keys) : Nat → Array Policy
  | 0 => #[#[]]
  | d+1 =>
    let a := tables N K d
    a.push (step N d K (entry a d #[]))

theorem table_size (N : Nat) (K : Keys) (d : Nat) :
    (tables N K d).size = d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [tables,ih]

theorem each {t : Nat} (le : t ≤ d) (N : Nat) (K : Keys) :
    entry (tables N K d) t #[] = build N K t := by
  induction d generalizing t with
  | zero => rw [Nat.eq_zero_of_le_zero le]; rfl
  | succ d ih =>
    rw [tables,ih (Nat.le_refl _)]
    by_cases e : t = d+1
    · subst t
      simp only [entry,Array.getElem?_push,table_size,if_true,Option.getD_some,build]
    · unfold entry
      rw [Array.getElem?_push,table_size,if_neg e]
      exact ih (by omega)

end Delegation.Symmetric.Cache
