import OMAStatements.S_mo_168967
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168967.main) := by
  intro h
  let p : ZMod 3 →* ZMod 2 := ⟨⟨fun x => if x = 0 then 0 else 1, by decide⟩, by decide⟩
  let s : ZMod 2 →* ZMod 3 := ⟨⟨fun x => if x = 0 then 0 else 1, by decide⟩, by decide⟩
  obtain ⟨e⟩ := h _ _ p s (MonoidHom.ext fun x => by fin_cases x <;> rfl)
  have := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at this
  omega
