import Delegation.Halving

/-! A sharp worst-suite threshold in the parity-report grammar. -/
namespace Delegation.Fingerprint

def pad (n : Nat) : (d : Nat) → Bits n → Bits (n+d)
  | 0, x => x
  | d+1, x => (false,pad n d x)

theorem pad_inj (n d : Nat) (x y : Bits n) (e : pad n d x = pad n d y) : x = y := by
  induction d with
  | zero => exact e
  | succ d ih => exact ih (Prod.mk.inj e).2

theorem pad_zero (n d : Nat) : pad n d (zero n) = zero (n+d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (fun x => (false,x)) ih

theorem pad_delta (n d : Nat) (x y : Bits n) :
    pad n d (delta n x y) = delta (n+d) (pad n d x) (pad n d y) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (fun z => (false,z)) ih

def critical (k d : Nat) : List (Bits (k+1+d) × Bits (k+1+d)) :=
  ((Bits.all (k+1)).erase (zero (k+1))).map fun x => (pad (k+1) d x,zero _)

theorem critical_size (k d : Nat) : (critical k d).length = 2^(k+1) - 1 := by
  rw [critical,List.length_map,List.length_erase_of_mem (Bits.complete _),Bits.size]

theorem critical_diff (k d : Nat) : ∀ p, p ∈ critical k d → p.1 ≠ p.2 := by
  intro p mem eq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have xz := pad_inj (k+1) d x (zero _) (eq.trans (pad_zero _ _).symm)
  exact (Bits.distinct _).not_mem_erase (a := zero (k+1)) (xz ▸ hx)

/-- Test zero against all nonzero variations in k+1 independent bits.
Every possible k-row parity monitor misses at least one of these cases. -/
theorem critical_blind (k d : Nat) (r : Rows (k+1+d) k) :
    ∃ p, p ∈ critical k d ∧ sketch _ k r p.1 = sketch _ k r p.2 := by
  obtain ⟨x,y,ne,same⟩ := collision (Nat.lt_succ_self k)
      (fun z => sketch (k+1+d) k r (pad (k+1) d z))
  let u := delta (k+1) x y
  have nz : u ≠ zero (k+1) := fun eq => ne ((delta_zero x y).mp eq)
  refine ⟨(pad (k+1) d u,zero _),?_,?_⟩
  · exact List.mem_map.mpr ⟨u,(List.mem_erase_of_ne nz).mpr (Bits.complete u),rfl⟩
  · change sketch _ _ _ (pad _ d (delta _ x y)) = sketch _ _ _ (zero _)
    rw [pad_delta,sketch_zero,sketch_delta]
    exact same

def AllSuites (n k m : Nat) : Prop :=
  ∀ suite : List (Bits n × Bits n), suite.length ≤ m → (∀ p, p ∈ suite → p.1 ≠ p.2) →
    ∃ r : Rows n k, ∀ p, p ∈ suite → sketch n k r p.1 ≠ sketch n k r p.2

/-- For fixed n>k the worst-case suite threshold is exact, with no
independence condition on the listed pairs. The report may depend on the suite. -/
theorem parity_threshold (n k m : Nat) (lt : k < n) :
    AllSuites n k m ↔ m + 1 < 2^(k+1) := by
  constructor
  · intro h
    let d := n - (k+1)
    have substN : n = k+1+d := by unfold d; omega
    rw [substN] at h
    apply Classical.byContradiction
    intro large
    obtain ⟨r,ok⟩ := h (critical k d) (by rw [critical_size]; omega) (critical_diff k d)
    obtain ⟨p,hp,eq⟩ := critical_blind k d r
    exact ok p hp eq
  · intro small suite len diff
    exact ⟨pack n k (differences n suite),pack_suite n k suite diff (by omega)⟩

/-- A single extra *nonlinear* bit (is the variation zero?) distinguishes
the entire suite used for the linear lower bound. The language matters. -/
theorem nonlinear_one (k d : Nat) :
    ∃ f : Bits (k+1+d) → Bool, ∀ p, p ∈ critical k d → f p.1 ≠ f p.2 := by
  refine ⟨fun x => decide (x = zero _), ?_⟩
  intro p hp
  have ne := critical_diff k d _ hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  change pad (k+1) d x ≠ zero _ at ne
  simp [ne]

theorem eleven_bits :
    AllSuites 64 11 4094 ∧ ¬ AllSuites 64 11 4095 := by
  rw [parity_threshold 64 11 4094 (by decide),parity_threshold 64 11 4095 (by decide)]
  decide

end Delegation.Fingerprint
