import OMAStatements.S_mo_215368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215368.main := by
  intro n hn a b
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl | rfl⟩ <;> ring⟩
  have e : a^(2*n) = (|a|^n)^2 := by rw [pow_mul, ← sq_abs, ← pow_mul, mul_comm, pow_mul]
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  have h3 := sq_nonneg b
  have h0 : 0 ≤ |a|^n := by positivity
  suffices a = 3 by
    subst this
    exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h]; ring)⟩
  rw [e] at h
  rcases le_or_gt |a| 1 with g | g
  · have := pow_le_one₀ (n := n) (abs_nonneg a) g
    nlinarith
  · have k := pow_le_pow_right₀ (by omega : 1 ≤ |a|) (by omega : 3 ≤ n)
    have q : 4 ≤ |a|^2 := by nlinarith
    have k' := mul_le_mul_of_nonneg_left q (abs_nonneg a)
    have u : |b| < |a|^n+1 := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [sq_abs]; linarith)
    have v : |a|^n-1 < |b| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg b) (by rw [sq_abs]; linarith)
    have w : |b| = |a|^n := by omega
    rw [← sq_abs b, w] at h
    linarith
