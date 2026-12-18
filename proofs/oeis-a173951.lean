import OMAStatements.S_oeis_a173951
import Mathlib

open OMA.S_oeis_a173951

private theorem B (n : ℕ) : b n + 4 = 4 * 9 ^ n := by
  induction n with
  | zero => rfl
  | succ n h => simp only [b, pow_succ]; omega

private theorem R (k : ℕ) (l : List ℕ) :
    Nat.ofDigits 3 (List.replicate k 2 ++ l) + 1 = 3 ^ k * (Nat.ofDigits 3 l + 1) := by
  induction k with
  | zero => simp
  | succ k h => rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, pow_succ]; linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a173951.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := B (m + 1)
  have e : Nat.digits 3 (b (m + 1)) = 2 :: 1 :: (List.replicate (2 * m) 2 ++ [0, 1]) := by
    rw [← Nat.digits_ofDigits 3 (by norm_num) (2 :: 1 :: (List.replicate (2 * m) 2 ++ [0, 1]))
      (by simp; omega) (by simp)]
    congr 1
    have := R (2 * m) [0, 1]
    simp [Nat.ofDigits_cons, pow_mul, pow_succ] at this h ⊢
    omega
  refine ⟨by simp [b], ?_⟩
  rw [e]
  have := R (2 * m) [1, 2]
  simp [Nat.ofDigits_cons, pow_mul, pow_succ] at this h ⊢
  omega
