import OMAStatements.S_mo_354324
import Mathlib

private theorem pm {m n k : ℕ} {a : ZMod m} (ha : a^n = 1) (h : n ∣ k) : a^k = 1 := by
  obtain ⟨i,rfl⟩ := h
  rw [pow_mul, ha, one_pow]

private theorem st {m n x : ℕ} {a c e d : ZMod m} (hp : a^n = 1)
    (hmin : ∀ j : Fin n, 0 < j.val → a^j.val ≠ 1) (hc : c*e = 1)
    (h : e*(a^x-1) = d) (hd : d = 0) (hn : 0 < n := by decide) : n ∣ x := by
  rw [← (orderOf_eq_iff hn).2 ⟨hp, fun j hj hj' => hmin ⟨j,hj⟩ hj'⟩, orderOf_dvd_iff_pow_eq_one]
  linear_combination c*h + (1-a^x)*hc + c*hd

theorem OMA.solution : type_of% @OMA.S_mo_354324.main := by
  refine ⟨by norm_num, fun x y _ hy h => ?_⟩
  have r (m : ℕ) : (343 : ZMod m)*(7^x-1) = 243*(3^y-1) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod m) h
  have dx : 81 ∣ x := st (c := 226) (by decide +kernel) (by decide +kernel) (by decide) (r 243)
    (by rw [show (243 : ZMod 243) = 0 by decide, zero_mul])
  have dy : 810 ∣ y := st (c := 267) (by decide +kernel) (by decide +kernel) (by decide) (r 811).symm
    (by rw [pm (by decide +kernel : (7 : ZMod 811)^81 = 1) dx, sub_self, mul_zero])
  have dz : 1944 ∣ x := st (c := 771) (by decide +kernel) (by decide +kernel) (by decide) (r 3889)
    (by rw [pm (by decide +kernel : (3 : ZMod 3889)^810 = 1) dy, sub_self, mul_zero])
  have h' := r 729
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  rw [pm (by decide +kernel : (7 : ZMod 729)^1944 = 1) dz, sub_self, mul_zero, mul_sub, pow_succ',
    ← mul_assoc, show (243 : ZMod 729)*3 = 0 by decide, zero_mul] at h'
  exact (by decide : (0 : ZMod 729) ≠ 0-243*1) h'
