import OMAStatements.S_mo_251258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251258.main := by
  intro p _ h
  obtain ⟨k, j, hk⟩ : ∃ k j : ℕ, 5 * k = 1 + j * (p - 1) := by
    rcases h with h | h
    · exact ⟨4 * ((p - 1) / 5) + 1, 4, by omega⟩
    · exact ⟨2 * ((p - 1) / 5) + 1, 2, by omega⟩
  have hi (x : ZMod p) : (x^5)^k = x := by
    rw [← pow_mul, hk]
    by_cases hx : x = 0
    · rw [hx, zero_pow (by omega)]
    · rw [pow_add, pow_one, pow_mul', ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]
  have hi' (x : ZMod p) : (x^k)^5 = x := by rw [← pow_mul, mul_comm, pow_mul, hi]
  exact (Fintype.card_congr ⟨fun q => q.1.2, fun y => ⟨((y^2+1)^k, y), by simp [hi']⟩,
    fun ⟨⟨a, b⟩, hab⟩ => Subtype.ext (Prod.ext (by
      change (b^2+1)^k = a
      rw [show b^2 = a^5-1 from hab, sub_add_cancel, hi]) rfl), fun y => rfl⟩).trans (ZMod.card p)
