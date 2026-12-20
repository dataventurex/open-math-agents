import OMAStatements.S_mo_452461
import Mathlib

private theorem A (z : ℤ) : ∀ d : ℕ, (d : ℤ) ∣ z^2+1 → (d : ZMod 4) ≠ 3 := by
  intro d
  induction d using induction_on_primes with
  | zero => intro _; decide
  | one => intro _; decide
  | prime_mul p n hp ih =>
    intro H
    have := Fact.mk hp
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2
      ((Int.natCast_dvd_natCast.2 (Dvd.intro n rfl)).trans H)
    push_cast at h0
    have h1 : (p : ZMod 4) ≠ 3 := fun hc =>
      ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (z : ZMod p)) (by linear_combination h0)
        ((ZMod.natCast_eq_natCast_iff' p 3 4).1 hc)
    have h2 := ih ((Int.natCast_dvd_natCast.2 (Dvd.intro_left p rfl)).trans H)
    rw [Nat.cast_mul]
    exact (by decide : ∀ a b : ZMod 4, a ≠ 3 → b ≠ 3 → a*b ≠ 3) _ _ h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_452461.main := by
  refine ⟨?_, 3/2, -1, 1/2, by norm_num⟩
  rintro ⟨x, y, z, h⟩
  have hy : y < 0 := by
    by_contra g
    nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg y, mul_nonneg (sq_nonneg x) (not_lt.1 g)]
  have he : 0 < x^2+y := by
    by_contra g
    nlinarith [sq_nonneg z, mul_nonneg_of_nonpos_of_nonpos hy.le (not_lt.1 g)]
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -y)
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le he.le
  have hp : (d : ℤ)*e = z^2+1 := by rw [← hd, ← he]; linear_combination -h
  have hs : (d : ℤ)+e = x^2 := by rw [← hd, ← he]; ring
  have hp4 := congrArg (Int.cast : ℤ → ZMod 4) hp
  have hs4 := congrArg (Int.cast : ℤ → ZMod 4) hs
  push_cast at hp4 hs4
  exact (by decide : ∀ a b X Z : ZMod 4, a ≠ 3 → b ≠ 3 → a*b = Z^2+1 → a+b = X^2 → False)
    _ _ _ _ (A z d (Dvd.intro _ hp)) (A z e (Dvd.intro_left _ hp)) hp4 hs4
