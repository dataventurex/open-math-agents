import OMAStatements.S_oeis_a062647
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a062647.main := by
  rintro k p hg hp hd
  have hpk : p = 81 ^ k - 80 ^ k := (Nat.prime_dvd_prime_iff_eq hp hg).1 hd
  have le (d : ℕ) : 80 ^ d ≤ 81 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have mono : StrictMono (fun d => 81 ^ d - 80 ^ d : ℕ → ℕ) := strictMono_nat_of_lt_succ fun d => by
    have := le d
    have := Nat.one_le_pow d 81 (by norm_num)
    simp only [pow_succ]
    omega
  have hk : k ≠ 0 := by rintro rfl; simp at hpk; exact hp.ne_zero hpk
  have := Fact.mk hp
  have c (d : ℕ) (h : (81 : ZMod p) ^ d = 80 ^ d) : p ∣ 81 ^ d - 80 ^ d :=
    (ZMod.natCast_eq_zero_iff _ _).1 (by rw [Nat.cast_sub (le d)]; push_cast; linear_combination h)
  have e : (81 : ZMod p) ^ k = 80 ^ k := by
    have := (ZMod.natCast_eq_zero_iff (81 ^ k - 80 ^ k) p).2 (hpk ▸ dvd_rfl)
    rw [Nat.cast_sub (le k)] at this
    push_cast at this
    linear_combination this
  have h80 : (80 : ZMod p) ≠ 0 := fun h => one_ne_zero (by
    have : (81 : ZMod p) = 0 := (pow_eq_zero_iff hk).1 (by rw [e, h, zero_pow hk])
    linear_combination this - h : (1 : ZMod p) = 0)
  have hx : ((81 : ZMod p) / 80) ^ k = 1 := by rw [div_pow, e, div_self (pow_ne_zero _ h80)]
  have hpos := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, hx⟩)
  have hdk : orderOf ((81 : ZMod p) / 80) = k := by
    by_contra hne
    have hlt := mono (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hk)
      (orderOf_dvd_of_pow_eq_one hx)) hne)
    have h1 := pow_orderOf_eq_one ((81 : ZMod p) / 80)
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ h80)] at h1
    have := Nat.le_of_dvd (by simpa using mono hpos) (c _ h1)
    simp only at hlt
    omega
  have h1 : k ∣ p - 1 := hdk ▸ ZMod.orderOf_dvd_card_sub_one
    (div_ne_zero (fun h => h80 ((pow_eq_zero_iff hk).1 (by rw [← e, h, zero_pow hk]))) h80)
  have h2 : 2 ∣ p - 1 := by
    have : Odd p := hpk ▸ Nat.Odd.sub_even (le k) (Odd.pow (by decide))
      ((Nat.even_pow.2 ⟨by decide, hk⟩))
    rcases this with ⟨r, rfl⟩
    simp
  have hko : Odd k := by
    by_contra hev
    obtain ⟨h, rfl⟩ := Nat.not_odd_iff_even.1 hev
    rw [← two_mul, mul_comm, pow_mul, pow_mul, Nat.sq_sub_sq] at hpk
    rcases Nat.prime_mul_iff.1 (hpk ▸ hp) with ⟨_, h3⟩ | ⟨_, h3⟩
    · obtain rfl : h = 1 := mono.injective (by simpa using h3)
      norm_num at hpk
      subst hpk
      norm_num at hp
    · have := Nat.one_le_pow h 81 (by norm_num)
      have := Nat.one_le_pow h 80 (by norm_num)
      omega
  obtain ⟨n, hn⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.2 hko) h2 h1
  have := hp.two_le
  exact ⟨n, Nat.pos_of_ne_zero (by rintro rfl; omega), by rw [mul_right_comm]; omega⟩
