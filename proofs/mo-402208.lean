import OMAStatements.S_mo_402208
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402208.main := by
  intro p n hp h5
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  dsimp only
  rw [← Nat.mul_mod_mod]
  have hr := Nat.mod_lt n hp.pos
  generalize n % p = r at *
  have hj := Nat.div_add_mod (6*r) p
  have hs := Nat.mod_lt (6*r) hp.pos
  have : 6*r/p < 6 := Nat.div_lt_of_lt_mul (by omega)
  generalize 6*r/p = j at *
  generalize 6*r%p = s at *
  interval_cases j <;> omega
