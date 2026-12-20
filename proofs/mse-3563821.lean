import OMAStatements.S_mse_3563821
import Mathlib

open OMA.S_mse_3563821

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : type_of% @OMA.S_mse_3563821.main := by
  intro p k m hp hp4 hm hperf h105
  have hq (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) (hd : q ∣ 105) : q ∣ m := by
    rcases hq.dvd_mul.1 (hd.trans h105) with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)) hqp
    · exact hq.dvd_of_dvd_pow h
  have h21 : 21 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
    (hq 3 (by norm_num) (by omega) (by norm_num)) (hq 7 (by norm_num) (by omega) (by norm_num))
  have hD : 2205 ∣ p^k*m^2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 5 441)
    ((by norm_num : 5 ∣ 105).trans h105) (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h21 2) _)
  have hA := Nat.abundant_iff_sum_divisors.1 ((Nat.abundant_iff_sum_divisors.2
    (by decide +kernel : 2*2205 < ∑ i ∈ Nat.divisors 2205, i)).of_dvd hD
      (by have := hp.pos; positivity))
  rw [ArithmeticFunction.sigma_one_apply] at hperf
  omega
