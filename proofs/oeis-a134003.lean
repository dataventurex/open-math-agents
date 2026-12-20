import OMAStatements.S_oeis_a134003
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a134003.main := by
  rintro n hn hp ⟨a, b, ha, hb, h⟩
  have hP := Nat.prime_iff_prime_int.1 hp
  push_cast at hP
  zify at h hn ha hb
  generalize (n : ℤ) = N at *
  generalize (a : ℤ) = A at *
  generalize (b : ℤ) = B at *
  have hQ : 0 < N ^ 2 + (N + 5) ^ 2 := by positivity
  have key (e : ℤ) (he : e ^ 2 = (A - B) ^ 2)
      (hd : N ^ 2 + (N + 5) ^ 2 ∣ (A + B + 5) * (N + 5) + e * N) : False := by
    obtain ⟨k, hk⟩ := hd
    have hb' := abs_lt.1 (abs_lt_of_sq_lt_sq (show e ^ 2 < (A + B + 5) ^ 2 by
      nlinarith [mul_pos ha hb]) (by linarith))
    have hX : 0 < (A + B + 5) * (N + 5) + e * N := by
      nlinarith [mul_pos (by linarith : 0 < e + (A + B + 5)) hn]
    have t : (A + B + 5) ^ 2 + e ^ 2 = N ^ 2 + (N + 5) ^ 2 := by
      rw [he]; linear_combination (-2) * h
    have i : ((A + B + 5) * (N + 5) + e * N) ^ 2 + ((A + B + 5) * N - e * (N + 5)) ^ 2 =
        (N ^ 2 + (N + 5) ^ 2) ^ 2 := by
      linear_combination (N ^ 2 + (N + 5) ^ 2) * t
    rw [hk] at hX i
    obtain rfl : k = 1 := by
      have := (mul_pos_iff_of_pos_left hQ).1 hX
      have := le_of_mul_le_mul_left (by nlinarith [sq_nonneg ((A + B + 5) * N - e * (N + 5))] :
        (N ^ 2 + (N + 5) ^ 2) ^ 2 * k ^ 2 ≤ (N ^ 2 + (N + 5) ^ 2) ^ 2 * 1) (by positivity)
      nlinarith
    rw [mul_one] at hk i
    have hY := pow_eq_zero_iff two_ne_zero |>.1 (by linarith :
      ((A + B + 5) * N - e * (N + 5)) ^ 2 = 0)
    have hu : A + B + 5 = N + 5 :=
      mul_left_cancel₀ hQ.ne' (by linear_combination (N + 5) * hk + N * hY)
    obtain rfl : e = N := mul_left_cancel₀ hQ.ne' (by linear_combination N * hk - (N + 5) * hY)
    obtain rfl : e = A + B := by linarith
    nlinarith [mul_pos ha hb]
  rcases hP.dvd_or_dvd (⟨(A + B + 5) ^ 2 - N ^ 2, by linear_combination (2 * N ^ 2) * h⟩ :
    N ^ 2 + (N + 5) ^ 2 ∣ ((A + B + 5) * (N + 5) + (A - B) * N) *
      ((A + B + 5) * (N + 5) + (-(A - B)) * N)) with h1 | h1
  · exact key _ rfl h1
  · exact key _ (by ring) h1
