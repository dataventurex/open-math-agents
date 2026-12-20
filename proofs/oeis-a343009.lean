import OMAStatements.S_oeis_a343009
import Mathlib

-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a343009.main := by
  intro n hn
  have h9 : 9 ≤ n ^ 2 := by nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q + 1 = n ^ 2 := ⟨n ^ 2 - 1, by omega⟩
  have hF := geom_sum_mul_add Q n
  have ho : Odd n → Odd (∑ i ∈ Finset.range n, (Q + 1) ^ i) := fun ho => by
    rw [← ZMod.natCast_eq_one_iff_odd] at ho ⊢
    simp [hQ, ho]
  have ha : OMA.S_oeis_a343009.a n = ∑ i ∈ Finset.range n, (Q + 1) ^ i := by
    rw [OMA.S_oeis_a343009.a, if_neg (by omega), hQ, Nat.geomSum_eq (by omega) n, ← pow_mul]
  rw [ha]
  generalize ∑ i ∈ Finset.range n, (Q + 1) ^ i = N at *
  rw [hQ, ← pow_mul] at hF
  obtain ⟨Y, hY⟩ : ∃ Y, n ^ n = Y + 1 := ⟨n ^ n - 1, by have := Nat.one_le_pow n n (by omega); omega⟩
  have hQY : Q + 1 ≤ Y := by have := Nat.pow_lt_pow_right (show 1 < n by omega) hn; omega
  have e : N * Q = Y * (Y + 2) := by
    have : n ^ (2 * n) = (n ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    nlinarith
  have hN : Y + 2 < N := by by_contra g; nlinarith
  refine ⟨?_, fun hp => ?_, by omega⟩
  · show N ∣ n ^ (N - 1) - 1
    have h1 : n ^ 2 ∣ N - 1 := by
      have : N * n ^ 2 = N * Q + N := by rw [← hQ]; ring
      rw [show N - 1 = N * n ^ 2 - n ^ (2 * n) by omega]
      exact Nat.dvd_sub (dvd_mul_left _ _) (pow_dvd_pow n (by omega))
    obtain ⟨q, hq⟩ : 2 * n ∣ N - 1 := by
      rcases n.even_or_odd with ⟨t, rfl⟩ | h
      · exact Dvd.dvd.trans ⟨t, by ring⟩ h1
      · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.2 h)
          (by have := ho h; rcases this with ⟨r, rfl⟩; simp) ((dvd_pow_self n two_ne_zero).trans h1)
    rw [hq, pow_mul, ← hF]
    exact Dvd.dvd.trans ⟨Q, by omega⟩ (Nat.sub_one_dvd_pow_sub_one _ q)
  · rcases hp.dvd_mul.1 (e ▸ dvd_mul_right N Q) with h | h <;>
      have := Nat.le_of_dvd (by omega) h <;> omega
