import OMAStatements.S_mo_405424
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405424.main) := by
  intro h
  let e : AddAut (ℤ × ZMod 2) :=
    ⟨⟨fun p => (p.1, p.2 + p.1), fun p => (p.1, p.2 + p.1),
      fun p => by simp [add_assoc, CharTwo.add_self_eq_zero],
      fun p => by simp [add_assoc, CharTwo.add_self_eq_zero]⟩,
      fun p q => by simp [Prod.ext_iff]; abel⟩
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (AddEquiv.refl (ℤ × ZMod 2) : AddAut _)).1 h
  have h1 := hy e fun he => by simpa [e] using congrArg (fun g : AddAut _ => (g (1, 0)).2) he
  have h2 := hy (AddEquiv.neg _) fun he => by
    simpa using congrArg (fun g : AddAut (ℤ × ZMod 2) => (g (1, 0)).1) he
  have := congrArg (fun g : AddAut (ℤ × ZMod 2) => (g (1, 0)).2) (h1.trans h2.symm)
  simp [e] at this
