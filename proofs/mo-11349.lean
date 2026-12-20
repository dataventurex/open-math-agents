import OMAStatements.S_mo_11349
import Mathlib

private theorem E {a b c : ℤ} (h : a^3+2*b^3+4*c^3=0) : ∃ d, a = 2*d ∧ b^3+2*c^3+4*d^3=0 := by
  obtain ⟨d, rfl⟩ := Int.prime_two.dvd_of_dvd_pow (⟨-(b^3+2*c^3), by linarith⟩ : 2 ∣ a^3)
  exact ⟨d, rfl, by linarith⟩

private theorem K (n : ℕ) : ∀ a b c : ℤ, a^3+2*b^3+4*c^3=0 → (2:ℤ)^n ∣ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro a b c h
    obtain ⟨a', rfl, i⟩ := E h
    obtain ⟨b', rfl, j⟩ := E i
    obtain ⟨c', rfl, k⟩ := E j
    rw [pow_succ']
    exact mul_dvd_mul_left 2 (ih _ _ _ k)

private theorem W (x y z : ℚ) (h : x^3+2*y^3+4*z^3=0) : x = 0 := by
  have h0 : x.num*y.den*z.den = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (K _ _ (y.num*x.den*z.den) (z.num*x.den*y.den) ?_)
      (by rw [← Int.natCast_natAbs]; exact_mod_cast Nat.lt_two_pow_self)
    qify
    rw [← x.mul_den_eq_num, ← y.mul_den_eq_num, ← z.mul_den_eq_num]
    linear_combination (x.den*y.den*z.den:ℚ)^3*h
  simpa [x.den_nz, y.den_nz, z.den_nz] using h0

theorem OMA.solution : type_of% @OMA.S_mo_11349.main := fun x y z h =>
  ⟨W x y z h, W y z (x/2) (by linear_combination h/2), W z (x/2) (y/2) (by linear_combination h/4)⟩
