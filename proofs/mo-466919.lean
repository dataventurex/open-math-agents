import OMAStatements.S_mo_466919
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466919.main := by
  intro p q hp hq hpq
  have hc := (Nat.coprime_primes hp hq).2 hpq
  refine ⟨?_, by rw [hc.card_divisors_mul, hp.divisors, hq.divisors,
    Finset.card_pair hp.ne_one.symm, Finset.card_pair hq.ne_one.symm],
    by rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq]⟩
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, _⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.1 h
    rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
      rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> simp [hp.ne_zero, hq.ne_zero]
