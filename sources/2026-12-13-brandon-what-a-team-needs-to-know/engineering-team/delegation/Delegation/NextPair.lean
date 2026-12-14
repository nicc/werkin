import Delegation.Suspects

/-! Select a test to bypass a pair. Compare opposite candidates first.
If no such pair is available, classify two as-yet untouched sources.
Finish the odd residual by pairing it with a classified candidate. -/
namespace Delegation.Elimination

def next : Pool → Test
  | ⟨_,i::_,j::_⟩ => (i,j)
  | ⟨i::j::_,_,_⟩ => (i,j)
  | ⟨[i],j::_,[]⟩ => (i,j)
  | ⟨[i],[],j::_⟩ => (i,j)
  | ⟨[i],[],[]⟩ => (i,i)
  | _ => (0,0)

variable {p : Pool} {q : Test} {i j k : Nat}

theorem progress (h : Ideal p.both.length p.no.length p.yes.length i j k)
    (a : (touched q p.both).length = i) (b : (touched q p.no).length = j)
    (c : (touched q p.yes).length = k) (r : Bool) :
    cost (step p q r) < cost p := by
  have len (xs : List Nat) : (missed q xs).length = xs.length - (touched q xs).length := by
    have := sum q xs; omega
  unfold Ideal at h
  cases r <;> simp only [cost,step,if_true,Bool.false_eq_true,if_false,List.length_append,len,a,b,c] <;> omega

theorem paired (clean : Clean p) (h : Ideal p.both.length p.no.length p.yes.length i j k)
    (a : i ≤ (touched q p.both).length) (b : j ≤ (touched q p.no).length)
    (c : k ≤ (touched q p.yes).length) (eq : i+j+k = 2) (r : Bool) :
    cost (step p q r) < cost p := by
  have small := at_most clean q
  exact progress h (by omega) (by omega) (by omega) r

theorem first_hit (i j : Nat) (xs : List Nat) :
    1 ≤ (touched (i,j) (i::xs)).length := by simp [touched,hits,List.filter_cons]
theorem second_hit (i j : Nat) (xs : List Nat) :
    1 ≤ (touched (i,j) (j::xs)).length := by simp [touched,hits,List.filter_cons]
theorem both_hit (i j : Nat) (xs : List Nat) :
    2 ≤ (touched (i,j) (i::j::xs)).length := by simp [touched,hits,List.filter_cons]

theorem pick (clean : Clean p) (pos : 0 < cost p) (r : Bool) :
    cost (step p (next p) r) < cost p := by
  match p with
  | ⟨u,i::a,j::b⟩ =>
    rw [next]
    exact paired clean (mix u.length a.length b.length) (Nat.zero_le _)
      (first_hit i j a) (second_hit i j b) rfl r
  | ⟨i::j::u,a,b⟩ =>
    cases a with
    | nil => exact paired clean (two u.length 0 b.length) (both_hit i j u) (Nat.zero_le _) (Nat.zero_le _) rfl r
    | cons x xs =>
      cases b with
      | nil => exact paired clean (two u.length (xs.length+1) 0) (both_hit i j u) (Nat.zero_le _) (Nat.zero_le _) rfl r
      | cons y ys => exact paired clean (mix (u.length+2) xs.length ys.length) (Nat.zero_le _) (first_hit x y xs) (second_hit x y ys) rfl r
  | ⟨[i],j::a,[]⟩ =>
    exact paired clean (lone a.length) (first_hit i j []) (second_hit i j a) (Nat.zero_le _) rfl r
  | ⟨[i],[],j::b⟩ =>
    exact paired clean (one b.length) (first_hit i j []) (Nat.zero_le _) (second_hit i j b) rfl r
  | ⟨[i],[],[]⟩ =>
    exact progress (p := ⟨[i],[],[]⟩) (q := (i,i)) last (by simp [touched,next,hits]) rfl rfl r
  | ⟨[],[],_⟩ => simp [cost,price] at pos
  | ⟨[],_::_,[]⟩ => simp [cost,price] at pos

end Delegation.Elimination
