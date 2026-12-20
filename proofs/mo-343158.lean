import OMAStatements.S_mo_343158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343158.main := by
  rintro ⟨f, hf⟩
  have hQ : ∀ x : QuaternionGroup 2, x ^ 2 = 1 → x ≠ 1 → x = .a 2 := by decide
  have hsq : ∀ g h : QuaternionGroup 2, h * g^2 = g^2 * h := by decide
  have nc : ∀ g : QuaternionGroup 2, (∃ h, h * g ≠ g * h) → g ∉ Subgroup.center _ :=
    fun g ⟨x, hx⟩ h => hx (Subgroup.mem_center_iff.1 h x)
  have key (g : QuaternionGroup 2) (hg : g ∉ Subgroup.center _) : f (QuotientGroup.mk g) = .a 2 :=
    hQ _ (by rw [← map_pow, ← QuotientGroup.mk_pow,
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 (hsq g)), map_one])
      fun h => hg ((QuotientGroup.eq_one_iff g).1 (hf (h.trans (map_one f).symm)))
  have := hf ((key (.a 1) (nc _ (by decide))).trans (key (.xa 0) (nc _ (by decide))).symm)
  rw [QuotientGroup.eq] at this
  exact nc _ (by decide) this
