import OMAStatements.S_mo_402357
import Mathlib

private lemma K {m n c : ℕ} (hp : n.Perfect) (hc : n ≡ c [MOD m])
    (H : ∀ x y : ZMod m, x*y = c → x+y = 0 ∧ x ≠ y) (h2 : (2*c : ZMod m) ≠ 0) : False := by
  have e := (ZMod.natCast_eq_natCast_iff n c m).2 hc
  rw [← e] at H h2
  have hk : ((∑ d ∈ n.divisors, d : ℕ) : ZMod m) = 0 := by
    push_cast
    refine Finset.sum_involution (fun d _ => n / d) (fun a ha => ?_) (fun a ha _ h => ?_)
      (fun a ha => ?_) (fun a ha => ?_) <;> have hd := Nat.dvd_of_mem_divisors ha <;>
      have hm := Nat.mul_div_cancel' hd
    · exact (H a (n / a : ℕ) (by rw [← Nat.cast_mul, hm])).1
    · exact (H a (n / a : ℕ) (by rw [← Nat.cast_mul, hm])).2 (by rw [h])
    · exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hd, (Nat.mem_divisors.1 ha).2⟩
    · exact Nat.div_div_self hd (Nat.mem_divisors.1 ha).2
  rw [(Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).1 hp] at hk
  exact h2 (by exact_mod_cast hk)

theorem OMA.solution : type_of% @OMA.S_mo_402357.main := by
  refine ⟨fun p k hp hperf => ?_, fun n hp h => K hp h (by decide) (by decide),
    fun n hp h => K hp h (by decide) (by decide)⟩
  have h := hperf.1
  rw [Nat.sum_properDivisors_prime_nsmul hp] at h
  have := Nat.geomSum_lt hp.two_le (fun x hx => Finset.mem_range.mp hx : ∀ x ∈ Finset.range k, x < k)
  omega
