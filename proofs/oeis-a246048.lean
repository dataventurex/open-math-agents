import OMAStatements.S_oeis_a246048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a246048.main := by
  intro p k hp h
  have := Fact.mk hp
  have s (c j : ℕ) (hc : 0 < c) :
      (p - 1) * padicValNat p (p ^ j * c).factorial + (p.digits c).sum = p ^ j * c := by
    have h1 := sub_one_mul_padicValNat_factorial (p := p) (p ^ j * c)
    have h2 := Nat.digit_sum_le p (p ^ j * c)
    rw [Nat.digits_base_pow_mul hp.one_lt hc, List.sum_append, List.sum_replicate] at h1 h2
    simp at h1 h2
    omega
  have k1 := s 1 (k + 1) one_pos
  have k2 := s 2 (k + 1) two_pos
  have k3 := s 1 (2 * (k + 1)) one_pos
  have k4 := Nat.digit_sum_le p 2
  have k5 : 2 ≤ p ^ (k + 1) := hp.two_le.trans (Nat.le_self_pow k.succ_ne_zero p)
  rw [mul_one] at k1 k3
  rw [mul_comm 2, pow_mul] at k3
  rw [mul_comm (p ^ _)] at k2
  simp [Nat.digits_of_lt p 1 one_ne_zero hp.one_lt] at k1 k3
  generalize p ^ (k + 1) = A at *
  have hle := (padicValNat_dvd_iff_le (p := p) (Nat.factorial_ne_zero _)).1
    (dvd_trans pow_padicValNat_dvd h)
  rw [padicValNat.mul (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.pow] at hle
  have e := congrArg (A * ·) k1
  nlinarith [Nat.mul_le_mul_left (p - 1) hle]
