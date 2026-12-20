import OMAStatements.S_mo_484571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  have h1 : ∀ n, n < 25 → ((n : ℕ) : ZMod 4900)^422 = n^2 := by decide +kernel
  have hper (a : ZMod 4900) (h : a^422 = a^2) (k q : ℕ) : a^(k+2+420*q) = a^(k+2) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [← ih, show k+2+420*(q+1) = k+420*q+422 by ring, pow_add, h, ← pow_add]
      ring
  have hfin : ∀ r, r < 210 → r % 2 = 1 → r % 3 ≠ 0 →
      ∑ n ∈ Finset.Icc 1 24, ((n : ℕ) : ZMod 4900)^(2*r) = 0 := by decide +kernel
  refine ⟨by decide +kernel, fun p hp hp3 => ?_⟩
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  show 4900 ∣ _
  rw [← ZMod.natCast_eq_zero_iff, ← hfin (p % 210) (by omega) (by omega) (by omega)]
  push_cast
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨k, hk⟩ : ∃ k, 2*(p%210) = k+2 := ⟨2*(p%210)-2, by omega⟩
  rw [hk, ← hper _ (h1 n (by have := (Finset.mem_Icc.1 hn).2; omega)) k (p/210)]
  congr 1
  omega
