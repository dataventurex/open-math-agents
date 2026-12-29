import OMAReductions.R_oeis_a384275_R1_H2_R1

/-!
A finite reduction of the old-prime branch of the A384275 fixed-point conjecture.
Scott R. Shannon posed this question in https://oeis.org/A384275.
The project statement credits Sudharsan Rajendiran.

The first step bounds every fixed point from index four onwards and the first
missing positive even number just before it. Its proof does not assume that
the prime divisors have appeared. The second step retains the parent branch's
assumptions on a finite range. No computation of that entire range is asserted.

This uses the parent reduction by @ZedingZhang (PR 249273). The use of a
missing even number to study fixed points builds on @HMunns9526's work
in PRs 378711 and 378871. This split does not depend on either PR.
-/
namespace OMA.R_oeis_a384275_R1_H2_R1_H1_R2
open OMA.S_oeis_a384275

/-- An unconditional finite bound on the index and its first missing even value. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → a n = n →
    n < 2^54 ∧ ∃ X : ℕ, 0 < X ∧ X < 2^54 ∧ 2 ∣ X ∧ X ∉ terms (n-4) ∧
      ∀ z, 0 < z → z < X → 2 ∣ z → z ∈ terms (n-4)

/-- The finite case with all prime factors previously seen. -/
def H2 : Prop := ∀ n X : ℕ, 128 < n → n < 2^54 → ¬n.Prime →
    0 < X → X < 2^54 → 2 ∣ X → X ∉ terms (n-4) →
    (∀ z, 0 < z → z < X → 2 ∣ z → z ∈ terms (n-4)) →
    (∀ p, p.Prime → p ∣ n → ∃ x ∈ terms (n-4), p ∣ x) → a n ≠ n

theorem main : H1 → H2 → OMA.R_oeis_a384275_R1_H2_R1.H1 := by
  intro bounds bounded n hn composite seen fixed
  obtain ⟨small,X,pos,cap,ev,miss,used⟩ := bounds n (by omega) fixed
  exact bounded n X hn small composite pos cap ev miss used seen fixed

end OMA.R_oeis_a384275_R1_H2_R1_H1_R2
