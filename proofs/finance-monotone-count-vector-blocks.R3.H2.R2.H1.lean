import OMAReductions.R_finance_monotone_count_vector_blocks_R3_H2_R2
import Mathlib

/-!
# Consecutive sums with one or two fewer values than packets

Credit to @dataventurex. The source problem is Denewade's Conjecture
2.27, stated in Lean by @SkylerIreland. This proves the near-support
step of the bounded layer reduction of #394521.

* BlockChips develops the permutation argument from #395130 further.
  A list may have steps of size two and even a single step of size
  three. Smooth the extremes and lift by transferring one unit. If
  the upward transfer cannot pass a wide gap, work from the other end.
* TwoRuns splits a staircase into two lists of prescribed sizes. A
  sequence of adjacent swaps attains every intermediate weight and
  controls the spacings in both lists. This also handles a repeated
  value in a permutation.
* Rail proves the one-missing-value case by reserving a full interval
  with an extra zero and balancing the residual packets.
* Stripe bounds gaps between packet sums by an exchange at a minimum
  of the sum of their squares.
* TwoLeft reserves one copy of each value. The two lowest requested
  sums can always be filled from the remainder by the staircase split.
  The reserved interval completes the other packets.
-/

open Finset
namespace BlockChips

/-- Recover a permutation from the equality of all counting sums. -/
private theorem reindex_column {m : ℕ} (a u : Fin m → ℕ) (hu : Function.Injective u)
    (h : ∀ F : ℕ → ℕ, ∑ k, F (a k) = ∑ k, F (u k)) :
    ∃ p : Equiv.Perm (Fin m), ∀ k, u (p k) = a k := by
  classical
  have hex : ∀ i, ∃ k, a k = u i := by
    intro i
    by_contra! hno
    have hc := h (fun x => if x = u i then 1 else 0)
    have hpos : 0 < ∑ k, if u k = u i then 1 else 0 := by
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ _, by simp⟩
    have hz : (∑ k, if a k = u i then 1 else 0) = 0 :=
      sum_eq_zero fun k _ => if_neg (hno k)
    exact (ne_of_gt hpos) (hc.symm.trans hz)
  choose r hr using hex
  have inj : Function.Injective r := by
    intro i j hij
    exact hu ((hr i).symm.trans ((congrArg a hij).trans (hr j)))
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm, fun k => ?_⟩
  have hk : r (e.symm k) = k := e.apply_symm_apply k
  exact (hr (e.symm k)).symm.trans (congrArg a hk)

/-- Orient a collection of unordered pairs with endpoint multiset
[0,m) + [t,m+t), for t equal to 0 or 1. Only one endpoint in total
can lie outside [0,m), so Hall's condition holds for the first column. -/
private theorem orient_pairs {m t : ℕ} (ht : t ≤ 1) (a b : Fin m → ℕ)
    (h : ∀ F : ℕ → ℕ, (∑ k, (F (a k) + F (b k))) =
        ∑ k : Fin m, (F k.val + F (k.val + t))) :
    ∃ p q : Equiv.Perm (Fin m), ∀ k, (p k).val + (q k).val + t = a k + b k ∧
       ((p k).val = a k ∨ (p k).val = b k) := by
  classical
  let L (k : Fin m) := ({a k, b k} : Finset ℕ).filter (· < m)
  have hall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion L).card := by
    intro s
    let V := s.biUnion L
    let F (z : ℕ) : ℕ := if z ∈ V ∨ m ≤ z then 1 else 0
    have hit (k : Fin m) (hk : k ∈ s) (x : ℕ) (hx : x = a k ∨ x = b k) :
        F x = 1 := by
      apply if_pos
      by_cases hl : x < m
      · exact Or.inl (mem_biUnion.mpr ⟨k, hk, by simpa [L, hl] using hx⟩)
      · exact Or.inr (le_of_not_gt hl)
    have hs : s.card * 2 ≤ ∑ k, (F (a k) + F (b k)) := by
      calc
        s.card * 2 = ∑ _k ∈ s, (2:ℕ) := by simp
        _ = ∑ k ∈ s, (F (a k) + F (b k)) := by
          refine sum_congr rfl fun k hk => ?_
          rw [hit k hk _ (Or.inl rfl), hit k hk _ (Or.inr rfl)]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have h0 : ∑ k : Fin m, F k.val ≤ V.card := by
      rw [Fin.sum_univ_eq_sum_range]
      calc
        _ = ∑ z ∈ range m, if z ∈ V then (1:ℕ) else 0 := by
          refine sum_congr rfl fun z hz => ?_
          simp [F, not_le.mpr (mem_range.mp hz)]
        _ = ((range m).filter (· ∈ V)).card := by rw [← sum_filter]; simp
        _ ≤ V.card := card_le_card (fun _ hz => (mem_filter.mp hz).2)
    have h1 : ∑ k : Fin m, F (k.val + t) ≤ V.card + 1 := by
      rcases Nat.eq_zero_or_pos t with htz | htp
      · simpa [htz] using h0.trans (Nat.le_succ _)
      have ht1 : t = 1 := by omega
      rw [ht1, Fin.sum_univ_eq_sum_range (fun x => F (x+1))]
      rw [Fin.sum_univ_eq_sum_range] at h0
      have hh := (sum_range_succ' F m).symm.trans (sum_range_succ F m)
      have hm : F m = 1 := if_pos (Or.inr le_rfl)
      omega
    rw [h F, sum_add_distrib] at hs
    change s.card ≤ V.card
    omega
  obtain ⟨u, hu, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have hlt (k : Fin m) := (mem_filter.mp (hmem k)).2
  let f (k : Fin m) : Fin m := ⟨u k, hlt k⟩
  have hfi : Function.Injective f := fun _ _ he => hu (congrArg Fin.val he)
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  let v (k : Fin m) := if u k = a k then b k else a k
  have he (k : Fin m) (F : ℕ → ℕ) :
      F (p k).val + F (v k) = F (a k) + F (b k) := by
    change F (u k) + F (v k) = _
    have hok : u k = a k ∨ u k = b k := by
      simpa using (mem_filter.mp (hmem k)).1
    by_cases hka : u k = a k
    · simp [v, hka]
    · rw [show v k = a k from if_neg hka, hok.resolve_left hka, add_comm]
  have hv : ∀ F : ℕ → ℕ, ∑ k, F (v k) = ∑ k : Fin m, F (k.val + t) := by
    intro F
    have hh := (sum_congr (s₁ := univ) rfl (fun k _ => he k F)).trans (h F)
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p (fun k => F k.val)] at hh
    exact Nat.add_left_cancel hh
  obtain ⟨q, hq⟩ := reindex_column v (fun k : Fin m => k.val + t)
    (fun _ _ e => Fin.ext (Nat.add_right_cancel e)) hv
  refine ⟨p, q, fun k => ?_⟩
  have hk : (q k).val + t = v k := hq k
  refine ⟨?_, ?_⟩
  · rw [add_assoc, hk]
    exact he k id
  · change u k = a k ∨ u k = b k
    simpa using (mem_filter.mp (hmem k)).1

/-- Two sets with equal size and the same membership away from i,j
either both separate i,j or neither does. -/
private theorem cut_pair {m : ℕ} (S T : Finset (Fin m)) (i j : Fin m)
    (hs : i ∈ S ↔ j ∉ S) (hc : T.card = S.card)
    (he : ∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ T)) :
    i ∈ T ↔ j ∉ T := by
  constructor
  · intro it jt
    have sub : S ⊆ T := by
      intro k hk
      by_cases ki : k = i
      · exact ki.symm ▸ it
      by_cases kj : k = j
      · exact kj.symm ▸ jt
      exact (he k ki kj).mp hk
    have eq := eq_of_subset_of_card_le sub hc.le
    rw [eq] at hs
    exact (hs.mp it) jt
  · intro jt
    by_contra it
    have sub : T ⊆ S := by
      intro k hk
      have ki : k ≠ i := fun e => it (e ▸ hk)
      have kj : k ≠ j := fun e => jt (e ▸ hk)
      exact (he k ki kj).mpr hk
    have eq := eq_of_subset_of_card_le sub hc.ge
    rw [← eq] at hs
    exact it (hs.mpr jt)

/-- Follow the permutation matching shifted second entries to first
entries. The cut ends immediately before a return to i or an arrival
at j. Use its complement when the cyclic wrap occurs inside it. -/
private theorem split_cut {m t : ℕ} (ht : t ≤ 1) (p q : Equiv.Perm (Fin m))
    (i j : Fin m) (hne : i ≠ j) :
    ∃ S T : Finset (Fin m), (i ∈ S ↔ j ∉ S) ∧ (i ∈ T ↔ j ∉ T) ∧
      (∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ T)) ∧
      (∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val) := by
  classical
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  let step (x : Fin m) : Fin m :=
    if h : x.val + t < m then ⟨x.val + t, h⟩ else ⟨0, hm⟩
  have hinj : Function.Injective step := by
    intro x y he
    apply Fin.ext
    have h := congrArg Fin.val he
    unfold step at h
    split_ifs at h <;> simp only at h <;> omega
  let rot := Equiv.ofBijective step (Finite.injective_iff_bijective.mp hinj)
  let σ : Equiv.Perm (Fin m) := (q.trans rot).trans p.symm
  have hσ (k : Fin m) (bound : (q k).val + t < m) :
      (p (σ k)).val = (q k).val + t := by
    change (p (p.symm (step (q k)))).val = _
    rw [p.apply_symm_apply]
    simp [step, bound]
  let r (a b : Fin m) : Prop := σ a = b ∧ b ≠ i ∧ b ≠ j
  let R := univ.filter (Relation.ReflTransGen r i)
  have memR (k : Fin m) : k ∈ R ↔ Relation.ReflTransGen r i k := by simp [R]
  have ri : i ∈ R := (memR i).mpr .refl
  have rj : j ∉ R := by
    intro hj
    rcases ((memR j).mp hj).cases_tail with e | ⟨_, _, h⟩
    · exact hne e.symm
    · exact h.2.2 rfl
  have reach (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) :
      k ∈ R ↔ σ.symm k ∈ R := by
    rw [memR, memR]
    constructor
    · intro hk
      rcases hk.cases_tail with e | ⟨a, ha, h⟩
      · exact (ki e).elim
      · rw [← (σ.eq_symm_apply.mpr h.1)]
        exact ha
    · intro hk
      exact hk.tail ⟨σ.apply_symm_apply k, ki, kj⟩
  obtain ⟨S, hs, inv, ok⟩ : ∃ S : Finset (Fin m), (i ∈ S ↔ j ∉ S) ∧
      (∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ σ.symm k ∈ S)) ∧
      ∀ k ∈ S, (q k).val + t < m := by
    by_cases wrap : ∃ k ∈ R, m ≤ (q k).val + t
    · refine ⟨Rᶜ, by simp [ri, rj], ?_, ?_⟩
      · intro k ki kj
        rw [mem_compl, mem_compl]
        exact not_congr (reach k ki kj)
      · obtain ⟨a, ha, hbig⟩ := wrap
        intro k hk
        by_contra h
        have eq : k = a := q.injective (Fin.ext (by omega))
        exact (mem_compl.mp hk) (eq.symm ▸ ha)
    · refine ⟨R, by simp [ri, rj], reach, ?_⟩
      intro k hk
      exact lt_of_not_ge (fun h => wrap ⟨k, hk, h⟩)
  let T := S.map σ.toEmbedding
  have he (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) : k ∈ S ↔ k ∈ T := by
    unfold T
    rw [mem_map_equiv]
    exact inv k ki kj
  refine ⟨S, T, hs, cut_pair S T i j hs (card_map _) he, he, ?_⟩
  intro F
  unfold T
  rw [sum_map]
  apply sum_congr rfl
  intro k hk
  exact congrArg F (hσ k (ok k hk)).symm

private def Fixed {m : ℕ} (G : Fin m → ℕ) (p q : Equiv.Perm (Fin m)) : Prop :=
  ∀ k, (p k).val + (q k).val = G k

private def Fires {m : ℕ} (G : Fin m → ℕ) (i j : Fin m) : Prop :=
  ∃ a b : Equiv.Perm (Fin m), ∀ k, (a k).val + (b k).val + (if k = j then 1 else 0) =
    G k + (if k = i then 1 else 0)

private theorem fire_symm {m : ℕ} {G : Fin m → ℕ} {i j : Fin m} (he : G i = G j)
    (h : Fires G j i) : Fires G i j := by
  obtain ⟨p, q, hpq⟩ := h
  refine ⟨(Equiv.swap i j).trans p, (Equiv.swap i j).trans q, fun k => ?_⟩
  have he' : G (Equiv.swap i j k) = G k := by
    by_cases ki : k = i
    · simp [ki, he]
    by_cases kj : k = j
    · simp [kj, he]
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  have hi : Equiv.swap i j k = i ↔ k = j := by
    rw [← (Equiv.swap i j).injective.eq_iff (a := k) (b := j)]
    simp
  have hj : Equiv.swap i j k = j ↔ k = i := by
    rw [← (Equiv.swap i j).injective.eq_iff (a := k) (b := i)]
    simp
  simpa only [Equiv.trans_apply, he', hi, hj] using hpq (Equiv.swap i j k)

private theorem sum_switch {m : ℕ} (S : Finset (Fin m)) (x y : Fin m → ℕ) :
    (∑ k, (if k ∈ S then x k else y k)) + ∑ k ∈ S, y k =
      (∑ k, y k) + ∑ k ∈ S, x k := by
  have h (z : Fin m → ℕ) :
      ∑ k ∈ S, z k = ∑ k, if k ∈ S then z k else 0 := by
    rw [← sum_filter]
    simp
  rw [h x, h y, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by by_cases hk : k ∈ S <;> simp [hk, add_comm]

private theorem column_bound {m t : ℕ} {S T : Finset (Fin m)}
    {p q : Equiv.Perm (Fin m)}
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val)
    (k : Fin m) (hk : k ∈ T) : t ≤ (p k).val := by
  by_contra! hlt
  have hz : (∑ z ∈ S, if (q z).val + t < t then (1:ℕ) else 0) = 0 :=
    sum_eq_zero fun z _ => if_neg (by omega)
  have hp : 0 < ∑ z ∈ T, if (p z).val < t then (1:ℕ) else 0 :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, hk, by simp [hlt]⟩
  exact (ne_of_gt hp) ((h (fun u => if u < t then 1 else 0)).symm.trans hz)

private theorem exchange_total {m t : ℕ} {S T : Finset (Fin m)}
    {p q : Equiv.Perm (Fin m)}
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val)
    (F : ℕ → ℕ) :
    (∑ k ∈ T, F ((p k).val - t)) = ∑ k ∈ S, F (q k).val := by
  simpa only [Nat.add_sub_cancel] using (h (fun u => F (u - t))).symm

/-- Along a segment of the t-shifted matching, exchange consecutive
entries in the other matching. The two interior changes cancel. -/
private theorem cross_cut {m t : ℕ} (ht : t ≤ 1) {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : Fixed G p q)
    {i j : Fin m} 
    {S T : Finset (Fin m)} (hsi : i ∈ S) (hsj : j ∉ S) (hti : i ∉ T) (htj : j ∈ T)
    (hout : ∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ T))
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ T, F (p k).val) :
    ∃ u v : Equiv.Perm (Fin m),
      (u i).val + (v i).val + (1-t) = G i + t ∧
      (u j).val + (v j).val + t = G j + (1-t) ∧
      (∀ k, k ≠ i → k ≠ j → (u k).val + (v k).val = G k) ∧
      (t = 1 →
       ((u i).val = (q i).val + 1 ∨ (v i).val = (q i).val + 1) ∧
       ((u j).val + 1 = (p j).val ∨ (v j).val + 1 = (p j).val)) := by
  let r := 1 - t
  have hr : r + t = 1 := Nat.sub_add_cancel ht
  let a (k : Fin m) := if k ∈ T then (p k).val - t + r else (p k).val
  let b (k : Fin m) := if k ∈ S then (q k).val + t else (q k).val + r
  have pool (F : ℕ → ℕ) :
      ∑ k, (F (a k) + F (b k)) = ∑ k : Fin m, (F k.val + F (k.val + r)) := by
    have hA : (∑ k, F (a k)) + ∑ k ∈ T, F (p k).val =
        (∑ k, F (p k).val) + ∑ k ∈ T, F ((p k).val - t + r) := by
      simpa only [a, apply_ite F] using
        sum_switch T (fun k => F ((p k).val - t + r)) (fun k => F (p k).val)
    have hB : (∑ k, F (b k)) + ∑ k ∈ S, F ((q k).val + r) =
        (∑ k, F ((q k).val + r)) + ∑ k ∈ S, F ((q k).val + t) := by
      simpa only [b, apply_ite F] using
        sum_switch S (fun k => F ((q k).val + t)) (fun k => F ((q k).val + r))
    rw [exchange_total h (fun u => F (u+r)), Equiv.sum_comp p (fun k => F k.val)] at hA
    rw [h F, Equiv.sum_comp q (fun k => F (k.val+r))] at hB
    rw [sum_add_distrib, sum_add_distrib]
    omega
  obtain ⟨u, v, huv⟩ := orient_pairs (by omega : r ≤ 1) a b pool
  have ai : (u i).val + (v i).val + r = G i + t := by
    have hi := (huv i).1
    simp only [a, b, if_neg hti, if_pos hsi] at hi
    have := hpq i
    omega
  have aj : (u j).val + (v j).val + t = G j + r := by
    have hj := (huv j).1
    simp only [a, b, if_pos htj, if_neg hsj] at hj
    have := hpq j
    have := column_bound h j htj
    omega
  have ao (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) :
      (u k).val + (v k).val = G k := by
    have hk := (huv k).1
    have := hpq k
    simp only [a, b, hout k ki kj] at hk
    by_cases kt : k ∈ T
    · simp only [if_pos kt] at hk
      have := column_bound h k kt
      omega
    · simp only [if_neg kt] at hk
      omega
  refine ⟨u,v,ai,aj,ao,?_⟩
  intro ht1
  have hi := huv i
  have hj := huv j
  simp only [a,b,if_neg hti,if_pos hsi, if_pos htj,if_neg hsj] at hi hj
  have := column_bound h j htj
  omega

private theorem mirror {m t : ℕ} {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : Fixed G p q)
    {i j : Fin m} (hne : i ≠ j)
    (S : Finset (Fin m)) (hs : i ∈ S ↔ j ∉ S)
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + t)) = ∑ k ∈ S, F (p k).val) :
    (p i).val ≠ (q j).val + t ∧
    ∃ a b : Equiv.Perm (Fin m), Fixed G a b ∧
      (((a i).val = (q i).val + t ∧ (b i).val + t = (p i).val ∧
          a j = p j ∧ b j = q j) ∨
       ((a j).val = (q j).val + t ∧ (b j).val + t = (p j).val ∧
          a i = p i ∧ b i = q i)) := by
  let x (k : Fin m) := if k ∈ S then (q k).val + t else (p k).val
  let y (k : Fin m) := if k ∈ S then (p k).val - t else (q k).val
  have hx (F : ℕ → ℕ) : ∑ k, F (x k) = ∑ k : Fin m, F k.val := by
    have hh := sum_switch S (fun k => F ((q k).val + t)) (fun k => F (p k).val)
    rw [h F] at hh
    simpa only [x, apply_ite F] using
      (Nat.add_right_cancel hh).trans (Equiv.sum_comp p (fun k => F k.val))
  have hy (F : ℕ → ℕ) : ∑ k, F (y k) = ∑ k : Fin m, F k.val := by
    have hh := sum_switch S (fun k => F ((p k).val - t)) (fun k => F (q k).val)
    rw [exchange_total h F] at hh
    simpa only [y, apply_ite F] using
      (Nat.add_right_cancel hh).trans (Equiv.sum_comp q (fun k => F k.val))
  obtain ⟨a, ha⟩ := reindex_column x Fin.val Fin.val_injective hx
  obtain ⟨b, hb⟩ := reindex_column y Fin.val Fin.val_injective hy
  have hin (k : Fin m) (hk : k ∈ S) :
      (a k).val = (q k).val + t ∧ (b k).val + t = (p k).val := by
    rw [ha k, hb k]
    simp only [x, y, if_pos hk, Nat.sub_add_cancel (column_bound h k hk), and_self]
  have hout (k : Fin m) (hk : k ∉ S) : a k = p k ∧ b k = q k :=
    ⟨Fin.ext ((ha k).trans (if_neg hk)), Fin.ext ((hb k).trans (if_neg hk))⟩
  have hab : Fixed G a b := by
    intro k
    by_cases hk : k ∈ S
    · have h1 := hin k hk
      have h2 := hpq k
      omega
    rw [(hout k hk).1, (hout k hk).2, hpq k]
  by_cases si : i ∈ S
  · obtain ⟨ai, bi⟩ := hin i si
    obtain ⟨aj, bj⟩ := hout j (hs.mp si)
    refine ⟨?_, a, b, hab, Or.inl ⟨ai, bi, aj, bj⟩⟩
    intro hbad
    apply hne
    apply b.injective
    rw [bj]
    exact Fin.ext (by omega)
  · obtain ⟨aj, bj⟩ := hin j (by tauto)
    obtain ⟨ai, bi⟩ := hout i si
    refine ⟨?_, a, b, hab, Or.inr ⟨aj, bj, ai, bi⟩⟩
    intro hbad
    apply hne
    apply a.injective
    rw [ai]
    exact Fin.ext (by omega)

private theorem cut_fire {m : ℕ} {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : Fixed G p q)
    {i j : Fin m} (hne : i ≠ j)
    {S T : Finset (Fin m)} (hsi : i ∈ S) (hsj : j ∉ S) (hti : i ∉ T) (htj : j ∈ T)
    (hout : ∀ k, k ≠ i → k ≠ j → (k ∈ S ↔ k ∈ T))
    (h : ∀ F : ℕ → ℕ, (∑ k ∈ S, F ((q k).val + 0)) = ∑ k ∈ T, F (p k).val) :
    Fires G j i := by
  obtain ⟨u,v,hi,hj,ho,_⟩ := cross_cut (by decide : 0 ≤ 1) hpq hsi hsj hti htj hout h
  refine ⟨u,v,fun k => ?_⟩
  by_cases ki : k = i
  · rw [ki, if_neg hne, if_pos rfl]; omega
  by_cases kj : k = j
  · rw [kj, if_pos rfl, if_neg (Ne.symm hne)]; omega
  rw [if_neg ki, if_neg kj, ho k ki kj]

private theorem turn_first {m : ℕ} {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : Fixed G p q)
    {i j : Fin m} (hne : i ≠ j) (hn : ¬ Fires G j i) :
    (p i).val ≠ (q j).val ∧
    ∃ a b : Equiv.Perm (Fin m), Fixed G a b ∧
      a i = q i ∧ b i = p i ∧ a j = p j ∧ b j = q j := by
  obtain ⟨S,T,hs,ht,ho,h⟩ := split_cut (t:=0) (by decide) p q i j hne
  have same : i ∈ S ↔ i ∈ T := by
    constructor
    · intro si
      by_contra ti
      exact hn (cut_fire hpq hne si (hs.mp si) ti (by tauto) ho h)
    · intro ti
      by_contra si
      have hh : ∀ F : ℕ → ℕ, (∑ k ∈ Sᶜ, F ((q k).val + 0)) = ∑ k ∈ Tᶜ, F (p k).val := by
        intro F
        have h1 := sum_add_sum_compl S (fun k => F ((q k).val + 0))
        have h2 := sum_add_sum_compl T (fun k => F (p k).val)
        rw [h F] at h1
        rw [Equiv.sum_comp q (fun k : Fin m => F (k.val + 0))] at h1
        rw [Equiv.sum_comp p (fun k : Fin m => F k.val)] at h2
        simp only [Nat.add_zero] at h1 ⊢
        omega
      exact hn (cut_fire hpq hne (mem_compl.mpr si) (by simp; tauto)
        (by simp [ti]) (by simp; tauto)
        (fun k ki kj => by simp [ho k ki kj]) hh)
  have st : T = S := by
    ext k
    by_cases ki : k = i
    · subst k; exact same.symm
    by_cases kj : k = j
    · subst k; tauto
    exact (ho k ki kj).symm
  subst T
  obtain ⟨h0,a,b,ha,h'⟩ := mirror hpq hne S hs h
  refine ⟨h0,?_⟩
  rcases h' with ⟨ai,bi,aj,bj⟩ | ⟨aj,bj,ai,bi⟩
  · exact ⟨a,b,ha,Fin.ext ai,Fin.ext bi,aj,bj⟩
  · exact ⟨b,a,fun k => (Nat.add_comm _ _).trans (ha k),bi,ai,Fin.ext bj,Fin.ext aj⟩

private theorem turn_to {m : ℕ} {G : Fin m → ℕ}
    {p q : Equiv.Perm (Fin m)} (hpq : Fixed G p q)
    {i j : Fin m} (hne : i ≠ j) (hn : ¬ Fires G j i) (x y : ℕ)
    (hx : (p i).val = x ∨ (q i).val = x)
    (hy : (p j).val = y ∨ (q j).val = y) :
    ∃ a b : Equiv.Perm (Fin m), Fixed G a b ∧ (a i).val = x ∧ (b j).val = y := by
  obtain ⟨_,a,b,hab,ai,bi,aj,bj⟩ := turn_first hpq hne hn
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact ⟨b,a,fun k => (Nat.add_comm _ _).trans (hab k),by rw [bi,hx],by rw [aj,hy]⟩
  · exact ⟨p,q,hpq,hx,hy⟩
  · exact ⟨q,p,fun k => (Nat.add_comm _ _).trans (hpq k),hx,hy⟩
  · exact ⟨a,b,hab,by rw [ai,hx],by rw [bj,hy]⟩

private theorem nearer {m : ℕ} {G : Fin m → ℕ}
    {i j : Fin m} (hne : i ≠ j) (he : G i ≤ G j) (he' : G j ≤ G i + 1) (hn : ¬ Fires G j i)
    (n : ℕ) (p q : Equiv.Perm (Fin m)) (hpq : Fixed G p q)
    (hle : (q j).val ≤ (p i).val) (hgap : (p i).val ≤ (q j).val + n) : False := by
  induction n generalizing p q with
  | zero =>
    have := (turn_first hpq hne hn).1
    omega
  | succ n ih =>
    have sep := (turn_first hpq hne hn).1
    obtain ⟨S,T,hs,ht,ho,h⟩ := split_cut (t:=1) le_rfl p q i j hne
    by_cases same : i ∈ S ↔ i ∈ T
    · have st : T = S := by
        ext k
        by_cases ki : k = i
        · subst k; exact same.symm
        by_cases kj : k = j
        · subst k; tauto
        exact (ho k ki kj).symm
      subst T
      obtain ⟨_,a,b,hab,hs'⟩ := mirror hpq hne S hs h
      obtain ⟨_,x,y,hxy,xi,yi,xj,yj⟩ := turn_first hab hne hn
      rcases hs' with ⟨ai,bi,aj,bj⟩ | ⟨aj,bj,ai,bi⟩
      · apply ih x y hxy
        · rw [xi,yj,bj]; omega
        · rw [xi,yj,bj]; omega
      · apply ih y x (fun k => (Nat.add_comm _ _).trans (hxy k))
        · rw [yi,ai,xj]; omega
        · rw [yi,ai,xj]; omega
    by_cases si : i ∈ S
    · have ti : i ∉ T := by tauto
      obtain ⟨u,v,hi,hj,heq,hs'⟩ :=
        cross_cut le_rfl hpq si (hs.mp si) ti (by tauto) ho h
      by_cases eq : G i = G j
      · apply hn
        apply fire_symm eq.symm
        refine ⟨u,v,fun k => ?_⟩
        by_cases ki : k = i
        · rw [ki, if_neg hne, if_pos rfl]; omega
        by_cases kj : k = j
        · rw [kj, if_pos rfl, if_neg (Ne.symm hne)]; omega
        rw [if_neg ki, if_neg kj, heq k ki kj]
      obtain ⟨ei,ej⟩ := hs' rfl
      let x := (Equiv.swap i j).trans u
      let y := (Equiv.swap i j).trans v
      have hxy : Fixed G x y := by
        intro k
        by_cases ki : k = i
        · subst k; simp [x,y]; omega
        by_cases kj : k = j
        · subst k; simp [x,y]; omega
        simp [x,y,Equiv.swap_apply_of_ne_of_ne ki kj,heq k ki kj]
      have pi := hpq i
      have pj := hpq j
      obtain ⟨a,b,hab,ai,bj⟩ := turn_to hxy hne hn ((p j).val-1) ((q i).val+1)
        (by simp [x,y]; omega) (by simp [x,y]; omega)
      exact ih a b hab (by omega) (by omega)
    · have ti : i ∈ T := by tauto
      obtain ⟨u,v,hj,hi,heq,_⟩ := cross_cut le_rfl hpq
        (show j ∈ S by tauto) si (ht.mp ti) ti (fun k kj ki => ho k ki kj) h
      apply hn
      refine ⟨u,v,fun k => ?_⟩
      by_cases ki : k = i
      · rw [ki, if_neg hne, if_pos rfl]; omega
      by_cases kj : k = j
      · rw [kj, if_pos rfl, if_neg (Ne.symm hne)]; omega
      rw [if_neg ki, if_neg kj, heq k kj ki]

theorem close_chip {m : ℕ} (p q : Equiv.Perm (Fin m)) (i j : Fin m)
    (hne : i ≠ j) (leq : (p j).val + (q j).val ≤ (p i).val + (q i).val)
    (heq : (p i).val + (q i).val ≤ (p j).val + (q j).val + 1) :
    ∃ a b : Equiv.Perm (Fin m), ∀ k,
      (a k).val + (b k).val + (if k = j then 1 else 0) =
      (p k).val + (q k).val + (if k = i then 1 else 0) := by
  let G (k : Fin m) := (p k).val + (q k).val
  have hpq : Fixed G p q := fun _ => rfl
  change Fires G i j
  by_contra hn
  have he : G j ≤ G i := leq
  have he' : G i ≤ G j + 1 := heq
  by_cases hv : (q i).val ≤ (p j).val
  · exact nearer (Ne.symm hne) he he' hn m p q hpq hv (by omega)
  · have hqp : Fixed G q p := fun _ => Nat.add_comm _ _
    exact nearer (Ne.symm hne) he he' hn m q p hqp (by omega) (by omega)

/-- Compare two lists agreeing away from two positions. -/
private theorem fireEdit {m : ℕ} (f g : Fin m → ℕ) (i j : Fin m) (ij : i ≠ j)
    (he : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    (∑ k, g k) + f i + f j = (∑ k, f k) + g i + g j := by
  have H (k : Fin m) :
      g k + (if k = i then f i else 0) + (if k = j then f j else 0) =
      f k + (if k = i then g i else 0) + (if k = j then g j else 0) := by
    by_cases ki : k = i
    · subst k
      simp [ij, Nat.add_comm]
    by_cases kj : k = j
    · subst k
      simp [Ne.symm ij, Nat.add_comm]
    simp [ki, kj, he k ki kj]
  simpa [sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun k _ => H k)

/-- Each of two opposite permutations contributes half of this constant total. -/
theorem fireMean {m c : ℕ} (f : Fin m → ℕ)
    (hs : ∑ i, (f i + i.val + i.val) = c * m) :
    (∑ i, (f i + (m - 1))) = c * m := by
  calc
    _ = ∑ i : Fin m, (f i + i.val + (Fin.revPerm i).val) := by
      apply sum_congr rfl
      intro i _
      change f i + (m - 1) = f i + i.val + i.rev.val
      rw [Fin.val_rev]
      omega
    _ = c * m := by
      have hh := Equiv.sum_comp Fin.revPerm (fun i : Fin m => i.val)
      simp only [sum_add_distrib] at hs ⊢
      rw [hh]
      exact hs

/-- Move a unit shortage up the list to a row two or three below the excess row.
At each step the two permutation sums differ by at most one, so spreading repairs the
old row and moves the shortage. -/
private theorem fireTransfer {m c : ℕ} (f : Fin m → ℕ)
    (hole : ℕ) (gap : ∀ i j t, f i < t → t ≤ f j → t ≠ hole → ∃ k, f k = t ∨ f k = t + 1)
    (i j : Fin m) (dist : f i + 2 ≤ f j) (p q : Equiv.Perm (Fin m))
    (h : ∀ k, f k + (p k).val + (q k).val + (if k = i then 1 else 0) =
      c + (if k = j then 1 else 0)) :
    ∃ a b : Equiv.Perm (Fin m), ∀ k, f k + (a k).val + (b k).val = c := by
  generalize hd : f j - f i = d
  induction d using Nat.strong_induction_on generalizing i j p q with
  | h d ih =>
    have ij : i ≠ j := by intro e; subst j; omega
    have hi := h i
    simp [ij] at hi
    by_cases close : f j ≤ f i + 3
    · have hj := h j
      simp [Ne.symm ij] at hj
      obtain ⟨a, b, hab⟩ := close_chip p q i j ij (by omega) (by omega)
      exact ⟨a, b, fun k => by have h1 := hab k; have h2 := h k; omega⟩
    by_cases hit : f i + 1 = hole
    · obtain ⟨r, hr⟩ := gap i j (f j - 2) (by omega) (by omega) (by omega)
      have ir : i ≠ r := by intro e; subst r; omega
      have rj : r ≠ j := by intro e; subst r; omega
      have hj := h j
      simp [Ne.symm ij] at hj
      have ht := h r
      simp only [if_neg (Ne.symm ir), if_neg rj] at ht
      obtain ⟨a, b, hab⟩ := close_chip p q r j rj (by omega) (by omega)
      exact ih (f r - f i) (by omega) i r (by omega) a b
        (fun k => by have h1 := hab k; have h2 := h k; omega) rfl
    obtain ⟨r, hr⟩ := gap i j (f i + 1) (by omega) (by omega) hit
    have ir : i ≠ r := by intro e; subst r; omega
    have rj : r ≠ j := by intro e; subst r; omega
    have ht := h r
    simp only [if_neg (Ne.symm ir), if_neg rj] at ht
    obtain ⟨a, b, hab⟩ := close_chip p q i r ir (by omega) (by omega)
    exact ih (f j - f r) (by omega) r j (by omega) a b
      (fun k => by have h1 := hab k; have h2 := h k; omega) rfl

/-- Equalize a list with steps at most two except for a possible gap of three. Induct on
the sum of squares, then spread equal or adjacent permutation sums. -/
theorem singleWideGap (m c : ℕ) (hm : 1 ≤ m) (f : Fin m → ℕ)
    (hole : ℕ) (gap : ∀ i j t, f i < t → t ≤ f j → t ≠ hole → ∃ k, f k = t ∨ f k = t + 1)
    (hs : ∑ i, (f i + i.val + i.val) = c * m) :
    ∃ p q : Equiv.Perm (Fin m), ∀ i, f i + (p i).val + (q i).val = c := by
  generalize hd : (∑ k, (f k)^2) = d
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    have ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨i, _, hi⟩ := exists_min_image univ f ne
    obtain ⟨j, _, hj⟩ := exists_max_image univ f ne
    have low (k : Fin m) := hi k (mem_univ _)
    have high (k : Fin m) := hj k (mem_univ _)
    have H := fireMean f hs
    by_cases same : f i = f j
    · have he (k : Fin m) : f k = f i := by
        have := low k
        have := high k
        omega
      have hc : f i + (m - 1) = c := by
        have e : (f i + (m - 1)) * m = c * m := by
          calc
            _ = ∑ _k : Fin m, (f i + (m - 1)) := by simp [Nat.mul_comm]
            _ = _ := by simpa [he] using H
        exact Nat.eq_of_mul_eq_mul_right (by omega) e
      refine ⟨Equiv.refl _, Fin.revPerm, ?_⟩
      intro k
      change f k + k.val + k.rev.val = c
      rw [Fin.val_rev, he]
      omega
    have lt : f i < f j := lt_of_le_of_ne (low j) same
    have dist : f i + 2 ≤ f j := by
      have lc : f i + (m - 1) < c := by
        apply Nat.lt_of_mul_lt_mul_right (a := m)
        calc
          _ = ∑ _k : Fin m, (f i + (m - 1)) := by simp [Nat.mul_comm]
          _ < ∑ k, (f k + (m - 1)) := sum_lt_sum
            (fun k _ => Nat.add_le_add_right (low k) _) ⟨j, mem_univ _, by omega⟩
          _ = _ := H
      have hc : c < f j + (m - 1) := by
        apply Nat.lt_of_mul_lt_mul_right (a := m)
        calc
          _ = ∑ k, (f k + (m - 1)) := H.symm
          _ < ∑ _k : Fin m, (f j + (m - 1)) := sum_lt_sum
            (fun k _ => Nat.add_le_add_right (high k) _) ⟨i, mem_univ _, by omega⟩
          _ = _ := by simp [Nat.mul_comm]
      omega
    have ij : i ≠ j := by intro e; subst j; omega
    let g (k : Fin m) := if k = i then f i + 1 else if k = j then f j - 1 else f k
    have gi : g i = f i + 1 := by simp [g]
    have gj : g j + 1 = f j := by simp [g, Ne.symm ij]; omega
    have ge (k : Fin m) (ki : k ≠ i) (kj : k ≠ j) : g k = f k := by simp [g, ki, kj]
    have rng (k : Fin m) : f i ≤ g k ∧ g k ≤ f j := by
      have := low k
      have := high k
      unfold g
      split_ifs <;> omega
    have gapg : ∀ a b t, g a < t → t ≤ g b → t ≠ hole → ∃ k, g k = t ∨ g k = t + 1 := by
      intro a b t at' tb th
      by_cases succ : g b ≤ t + 1
      · exact ⟨b, by omega⟩
      have ha := rng a
      have hb := rng b
      obtain ⟨k, hk⟩ := gap i j t (by omega) (by omega) th
      have ki : k ≠ i := by intro h; subst k; omega
      have kj : k ≠ j := by intro h; subst k; omega
      exact ⟨k, by rw [ge k ki kj]; exact hk⟩
    have sg : (∑ k, (g k + k.val + k.val)) = c * m := by
      have h := fireEdit (fun k => f k + k.val + k.val) (fun k => g k + k.val + k.val)
        i j ij (fun k ki kj => by rw [ge k ki kj])
      omega
    have dg : (∑ k, (g k)^2) < d := by
      have h := fireEdit (fun k => (f k)^2) (fun k => (g k)^2)
        i j ij (fun k ki kj => by rw [ge k ki kj])
      have hlt : (g i)^2 + (g j)^2 < (f i)^2 + (f j)^2 := by
        rw [gi, ← gj]
        nlinarith
      omega
    obtain ⟨p, q, he⟩ := ih _ dg g gapg sg rfl
    apply fireTransfer f hole gap i j dist p q
    intro k
    have hk := he k
    by_cases ki : k = i
    · subst k; simp [ij]; omega
    by_cases kj : k = j
    · subst k; simp [Ne.symm ij]; omega
    simp [ki, kj, ← ge k ki kj, hk]

end BlockChips

open Finset
namespace TwoRuns
variable {a b : ℕ}

/- Initially a red entries precede b blue ones. Adjacent entries red,blue
exchange positions in waves, from left to right within a wave. At stage
(u,r), a red i has crossed a blue j exactly when i+u>j+a, or when
i+u=j+a with i<r. The next two formulae count the entries to the left. -/
def red (a b u r : ℕ) (i : Fin a) : Fin (a+b) :=
  ⟨i.val + min b (i.val + u + (if i.val < r then 1 else 0) - a), by omega⟩

def blue (a b u r : ℕ) (j : Fin b) : Fin (a+b) :=
  ⟨j.val + min a (j.val + a + (if u+r ≤ j.val+a then 1 else 0) - u), by omega⟩

lemma red_step (u r : ℕ) (i j : Fin a) (ij : i ≤ j) :
    (red a b u r i).val + j.val ≤ (red a b u r j).val + i.val ∧
    (red a b u r j).val + 2*i.val ≤ (red a b u r i).val + 2*j.val := by
  dsimp [red]
  split_ifs <;> omega

lemma blue_step (u r : ℕ) (i j : Fin b) (ij : i ≤ j) :
    (blue a b u r i).val + j.val ≤ (blue a b u r j).val + i.val ∧
    (blue a b u r j).val + 2*i.val ≤ (blue a b u r i).val + 2*j.val +
      (if i.val+a < u+r ∧ u+r ≤ j.val+a then 1 else 0) := by
  dsimp [blue]
  split_ifs <;> omega

lemma separate (u r : ℕ) (i : Fin a) (j : Fin b) :
    red a b u r i ≠ blue a b u r j := by
  intro eq
  have E := congrArg Fin.val eq
  dsimp [red, blue] at E
  split_ifs at E <;> omega

lemma red_inj (u r : ℕ) : Function.Injective (red a b u r) := by
  intro i j e
  have h := congrArg Fin.val e
  rcases le_total i j with ij|ij
  · have := (red_step (b := b) u r i j ij).1
    omega
  · have := (red_step (b := b) u r j i ij).1
    omega

lemma blue_inj (u r : ℕ) : Function.Injective (blue a b u r) := by
  intro i j e
  have h := congrArg Fin.val e
  rcases le_total i j with ij|ij
  · have := (blue_step (a := a) u r i j ij).1
    omega
  · have := (blue_step (a := a) u r j i ij).1
    omega


noncomputable def mix (a b u r : ℕ) : (Fin a ⊕ Fin b) ≃ Fin (a+b) :=
  Equiv.ofBijective (Sum.elim (red a b u r) (blue a b u r)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp⟩
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (red_inj _ _ e)
    · exact (separate u r i j e).elim
    · exact (separate u r j i e.symm).elim
    · exact congrArg Sum.inr (blue_inj _ _ e))

lemma split_sum (x : Fin (a+b) → ℕ) (u r : ℕ) :
    (∑ i, x (red a b u r i)) + (∑ j, x (blue a b u r j)) = ∑ k, x k := by
  have e := Equiv.sum_comp (mix a b u r) x
  rw [Fintype.sum_sum_type] at e
  exact e

def Stair {m : ℕ} (x : Fin m → ℕ) : Prop :=
  ∀ i j, i ≤ j → x i ≤ x j ∧ x j + i.val ≤ x i + j.val

lemma sweep_step (x : Fin (a+b) → ℕ) (hx : Stair x) (u r : ℕ) (ra : r < a) :
    (∑ i, x (red a b u (r+1) i)) ≤ (∑ i, x (red a b u r i)) + 1 := by
  let k : Fin a := ⟨r,ra⟩
  have point (i : Fin a) :
      x (red a b u (r+1) i) ≤ x (red a b u r i) + if i = k then 1 else 0 := by
    have H : (red a b u r i).val ≤ (red a b u (r+1) i).val ∧
        (red a b u (r+1) i).val ≤ (red a b u r i).val + if i = k then 1 else 0 := by
      have hk : k.val = r := rfl
      dsimp [red]
      split_ifs <;> omega
    have := (hx (red a b u r i) (red a b u (r+1) i) H.1).2
    omega
  simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => point i)

lemma intermediate (f : ℕ → ℕ) (n s : ℕ) (lo : f 0 ≤ s) (hi : s ≤ f n)
    (step : ∀ i < n, f (i+1) ≤ f i + 1) : ∃ k, f k = s := by
  induction n with
  | zero => exact ⟨0, by omega⟩
  | succ n ih =>
    by_cases h : s ≤ f n
    · exact ih h fun i hi' => step i (by omega)
    have := step n (by omega)
    exact ⟨n+1, by omega⟩

theorem sweep (x : Fin (a+b) → ℕ) (hx : Stair x) (s : ℕ)
    (lo : ∑ i : Fin a, x (Fin.castAdd b i) ≤ s)
    (hi : s ≤ ∑ i : Fin a, x ⟨i.val + b,by omega⟩) :
    ∃ u r : ℕ, (∑ i, x (red a b u r i)) = s := by
  let F (u r : ℕ) := ∑ i, x (red a b u r i)
  have hlo : F 0 0 ≤ s := by
    have e (i : Fin a) : red a b 0 0 i = Fin.castAdd b i := by
      apply Fin.ext
      dsimp [red]
      omega
    simpa only [F, e] using lo
  have hhi : s ≤ F (a+b) 0 := by
    have e (i : Fin a) : red a b (a+b) 0 i = ⟨i.val + b,by omega⟩ := by
      apply Fin.ext
      dsimp [red]
      omega
    simpa only [F, e] using hi
  have next (u : ℕ) : F u a = F (u+1) 0 := by
    apply sum_congr rfl
    intro i _
    congr 1
    apply Fin.ext
    dsimp [red]
    split_ifs <;> omega
  suffices ∀ v, s ≤ F v 0 → ∃ u r, F u r = s from this (a+b) hhi
  intro v hv
  induction v with
  | zero => exact ⟨0,0,by omega⟩
  | succ v ih =>
    by_cases h : s ≤ F v 0
    · exact ih h
    obtain ⟨r,e⟩ := intermediate (F v) a s (by omega) ((next v).symm ▸ hv)
      (sweep_step x hx v)
    exact ⟨v,r,e⟩

def Almost {m : ℕ} (f : Fin m → ℕ) : Prop :=
  ∃ h, ∀ i j t, f i < t → t ≤ f j → t ≠ h → ∃ k, f k = t ∨ f k = t + 1

lemma almost_of_step {m : ℕ} (f : Fin m → ℕ) (v : ℕ)
    (rise : ∀ i j : Fin m, i.val+1 = j.val →
      f j ≤ f i + 2 + (if j.val = v then 1 else 0))
    (mon : Monotone f) : Almost f := by
  let hole : ℕ := if h : v-1 < m then f ⟨v-1,h⟩ + 1 else 0
  refine ⟨hole, ?_⟩
  intro i j t it tj th
  let S := univ.filter (fun k : Fin m => t ≤ f k)
  obtain ⟨k, hk, km⟩ := exists_min_image S Fin.val
    (show S.Nonempty from ⟨j,mem_filter.mpr ⟨mem_univ _,tj⟩⟩)
  have tk := (mem_filter.mp hk).2
  have ik : i < k := lt_of_not_ge fun ki => it.not_ge (tk.trans (mon ki))
  let p : Fin m := ⟨k.val - 1, by omega⟩
  have pk : p.val+1 = k.val := by dsimp [p]; omega
  have pt : f p < t := by
    by_contra! h
    have := km p (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  have bnd := rise p k pk
  refine ⟨k, ?_⟩
  by_cases e : k.val = v
  · have eq : hole = f p + 1 := by
      have h : v-1 < m := by omega
      have h' : (⟨v-1,h⟩ : Fin m) = p := Fin.ext (show v-1 = p.val from by omega)
      simp only [hole, dif_pos h, h']
    simp only [if_pos e] at bnd
    omega
  simp only [if_neg e] at bnd
  omega

lemma red_almost (x : Fin (a+b) → ℕ) (hx : Stair x) (u r : ℕ) :
    Almost (fun i => x (red a b u r i)) := by
  apply almost_of_step _ 0
  · intro i j ij
    have H := red_step (b := b) u r i j (by omega)
    have h := (hx (red a b u r i) (red a b u r j) (by omega)).2
    omega
  · intro i j ij
    have H := red_step (b := b) u r i j ij
    exact (hx (red a b u r i) (red a b u r j) (by omega)).1

lemma blue_almost (x : Fin (a+b) → ℕ) (hx : Stair x) (u r : ℕ) :
    Almost (fun i => x (blue a b u r i)) := by
  apply almost_of_step _ (u+r-a)
  · intro i j ij
    have H := blue_step (a := a) u r i j (by omega)
    have h := (hx (blue a b u r i) (blue a b u r j) (by omega)).2
    split_ifs at H ⊢ <;> omega
  · intro i j ij
    have H := blue_step (a := a) u r i j ij
    exact (hx (blue a b u r i) (blue a b u r j) (by omega)).1

/-- Split any increasing column of unit steps at any attainable total.
Both parts have gaps at most two with one possible gap of three. -/
theorem split_runs (x : Fin (a+b) → ℕ) (hx : Stair x) (s : ℕ)
    (lo : ∑ i : Fin a, x (Fin.castAdd b i) ≤ s)
    (hi : s ≤ ∑ i : Fin a, x ⟨i.val + b,by omega⟩) :
    ∃ e : (Fin a ⊕ Fin b) ≃ Fin (a+b),
      (∑ i, x (e (.inl i))) = s ∧ Almost (fun i => x (e (.inl i))) ∧
      Almost (fun j => x (e (.inr j))) := by
  obtain ⟨u,r,h⟩ := sweep x hx s lo hi
  exact ⟨mix a b u r,h,red_almost x hx u r,blue_almost x hx u r⟩

end TwoRuns

open Finset
namespace TwoRuns
variable {a b m : ℕ}

theorem centered (hm : 1 ≤ m) (x : Fin m → ℕ) (g : Almost x) (t : ℕ)
    (ht : ∑ i, x i = t * m) :
    ∃ p q : Equiv.Perm (Fin m), ∀ i, x (p i) + (q i).val = t + i.val := by
  obtain ⟨hole,gh⟩ := g
  have H (i : Fin m) : i.val + i.rev.val = m-1 := by rw [Fin.val_rev]; omega
  have HS : (∑ i, (x i + i.val + i.val)) = (t + (m-1))*m := by
    have H' : (∑ i : Fin m, i.val) + (∑ i : Fin m, i.val) = (m-1)*m := by
      calc
        _ = (∑ i : Fin m, i.val) + ∑ i : Fin m, (Fin.revPerm i).val := by
          rw [Equiv.sum_comp Fin.revPerm (fun i : Fin m => i.val)]
        _ = ∑ _ : Fin m, (m-1) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => H i
        _ = _ := by simp [Nat.mul_comm]
    simp only [sum_add_distrib, ht, Nat.add_mul, Nat.add_assoc, H']
  obtain ⟨p,q,hpq⟩ := BlockChips.singleWideGap _ _ hm x hole gh HS
  let e := Fin.revPerm.trans q.symm
  refine ⟨e, e.trans p, ?_⟩
  intro i
  have hi := hpq (e i)
  have he : q (e i) = i.rev := q.apply_symm_apply _
  change x (e i) + (p (e i)).val = _
  rw [he] at hi
  have := H i
  omega

lemma sum_bounds (x : Fin (a+b) → ℕ) (hx : Stair x) (t v : ℕ)
    (tv : t ≤ v + 1) (vt : v ≤ t + 1) (hs : ∑ i, x i = t*a + v*b) :
    (∑ i : Fin a, x (Fin.castAdd b i)) ≤ t*a ∧
    t*a ≤ ∑ i : Fin a, x ⟨i.val + b,by omega⟩ := by
  constructor
  · have eq := Fin.sum_univ_add x
    by_cases h : ∀ i : Fin a, x (Fin.castAdd b i) ≤ t
    · simpa [Nat.mul_comm] using sum_le_sum (s := univ) (fun i _ => h i)
    push Not at h
    obtain ⟨i,hi⟩ := h
    have bot (j : Fin b) : v ≤ x (Fin.natAdd a j) := by
      have h' := (hx (Fin.castAdd b i) (Fin.natAdd a j)
        (by apply Fin.le_def.mpr; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)).1
      omega
    have l : v*b ≤ ∑ j : Fin b, x (Fin.natAdd a j) := by
      simpa [Nat.mul_comm] using sum_le_sum (s := univ) (fun j _ => bot j)
    omega
  · let e : (Fin b ⊕ Fin a) ≃ Fin (a+b) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm b a))
    have eq := Equiv.sum_comp e x
    rw [Fintype.sum_sum_type] at eq
    have er (i : Fin a) : e (.inr i) = ⟨i.val + b,by omega⟩ := by
      apply Fin.ext
      change b + i.val = i.val + b
      omega
    simp_rw [er] at eq
    by_cases h : ∀ i : Fin a, t ≤ x ⟨i.val+b,by omega⟩
    · simpa [Nat.mul_comm] using sum_le_sum (s := univ) (fun i _ => h i)
    push Not at h
    obtain ⟨i,hi⟩ := h
    have top (j : Fin b) : x (e (.inl j)) ≤ v := by
      have h' := (hx (e (.inl j)) ⟨i.val+b,by omega⟩
        (by apply Fin.le_def.mpr; change j.val ≤ i.val+b; omega)).1
      omega
    have l : (∑ j : Fin b, x (e (.inl j))) ≤ v*b := by
      simpa [Nat.mul_comm] using sum_le_sum (s := univ) (fun j _ => top j)
    omega

/-- A matching to a pair of intervals. The offsets t and v may differ by one
in either direction. If t=v+1 the prescribed sums contain exactly one
repetition. If v=t+1 the prescribed sums omit one value. -/
theorem match_two_intervals (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x : Fin (a+b) → ℕ) (hx : Stair x) (t v : ℕ)
    (tv : t ≤ v + 1) (vt : v ≤ t + 1) (hs : ∑ i, x i = t*a + v*b) :
    ∃ p q : Equiv.Perm (Fin (a+b)), ∀ i, x (p i) + (q i).val =
      (if i.val < a then t else v) + i.val := by
  obtain ⟨lo,hi⟩ := sum_bounds x hx t v tv vt hs
  obtain ⟨e,he,hg,hh⟩ := split_runs x hx (t*a) lo hi
  have he' : (∑ j : Fin b, x (e (.inr j))) = v*b := by
    have H := Equiv.sum_comp e x
    rw [Fintype.sum_sum_type,he,hs] at H
    exact Nat.add_left_cancel H
  obtain ⟨pa,qa,ha'⟩ := centered ha _ hg t he
  obtain ⟨pb,qb,hb'⟩ := centered hb _ hh v he'
  let u : (Fin a ⊕ Fin b) ≃ Fin (a+b) := finSumFinEquiv
  let p := (u.symm.trans (Equiv.sumCongr pa pb)).trans e
  let q := (u.symm.trans (Equiv.sumCongr qa qb)).trans u
  refine ⟨p,q, ?_⟩
  intro i
  obtain ⟨j,rfl⟩ := u.surjective i
  dsimp only [p,q,Equiv.trans_apply]
  rw [u.symm_apply_apply]
  cases j with
  | inl j =>
    change x (e (.inl (pa j))) + (qa j).val =
      (if j.val < a then t else v) + j.val
    rw [if_pos j.isLt]
    exact ha' j
  | inr j =>
    change x (e (.inr (pb j))) + (a+(qb j).val) =
      (if a+j.val < a then t else v) + (a+j.val)
    have h := hb' j
    rw [if_neg (by omega)]
    omega

/-- Reversing the matching gives the complementary result. Add a gapless
column to a column having one repeated value and obtain consecutive sums. -/
theorem add_to_repeat (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x : Fin (a+b) → ℕ) (hx : Stair x) (t : ℕ)
    (hs : ∑ i, x i = (t+1)*a + t*b) :
    ∃ p q : Equiv.Perm (Fin (a+b)), ∀ i, x (p i) + (q i).val +
      (if (q i).val < b then 1 else 0) = t+1+i.val := by
  obtain ⟨p,q,h⟩ := match_two_intervals ha hb x hx (t+1) t (by omega) (by omega) hs
  let e := Fin.revPerm.trans q.symm
  refine ⟨e.trans p, e.trans Fin.revPerm, ?_⟩
  intro i
  have he : q (e i) = i.rev := q.apply_symm_apply _
  have E := h (e i)
  rw [he,Fin.val_rev] at E
  change x (p (e i)) + (e i).rev.val + (if (e i).rev.val < b then 1 else 0) = _
  rw [Fin.val_rev]
  split_ifs at E ⊢ <;> omega


end TwoRuns

open OMA.S_finance_monotone_count_vector_blocks
open Finset
namespace Rail
variable {m n K c : ℕ}


lemma deal (m n : ℕ) (s : Multiset ℕ) (hc : s.card = n * m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n) ∧ ∑ i, B i = s := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.mul_zero, Multiset.card_eq_zero] at hc
    exact ⟨fun _ => 0, fun i => Fin.elim0 i, by simp [hc]⟩
  | succ m ih =>
    rw [Nat.mul_succ] at hc
    let a : Multiset ℕ := s.toList.take n
    let b : Multiset ℕ := s.toList.drop n
    have hab : a + b = s := by
      unfold a b
      rw [Multiset.coe_add, List.take_append_drop, Multiset.coe_toList]
    have ha : a.card = n := by simp [a, hc]
    have hb : b.card = n * m := by
      rw [← hab, Multiset.card_add, ha] at hc
      omega
    obtain ⟨B,hB,eB⟩ := ih b hb
    refine ⟨Fin.cons a B, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ i => simpa using hB i
    · rw [Fin.sum_univ_succ]
      simpa [eB] using hab

lemma change_two {m : ℕ} {α : Type} [AddCommMonoid α]
    (F G : Fin m → Multiset ℕ) (φ : Multiset ℕ → α)
    (i j : Fin m) (hne : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → G k = F k) :
    (∑ k, φ (G k)) + φ (F i) + φ (F j) =
    (∑ k, φ (F k)) + φ (G i) + φ (G j) := by
  have e : ∀ k, φ (G k) + (if k = i then φ (F i) else 0) +
      (if k = j then φ (F j) else 0) =
      φ (F k) + (if k = i then φ (G i) else 0) +
      (if k = j then φ (G j) else 0) := by
    intro k
    by_cases ki : k = i
    · subst k
      simp [hne, add_comm]
    by_cases kj : k = j
    · subst k
      simp [ki, add_comm]
    simp [ki, kj, h k ki kj]
  simpa [sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun k _ => e k)

lemma stable {m n : ℕ} (s : Multiset ℕ) (hc : s.card = n * m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n) ∧ (∑ i, B i) = s ∧
      ∀ i j x, x ∈ B i → x + 1 ∈ B j → (B j).sum ≤ (B i).sum + 1 := by
  classical
  let P := fun e : ℕ => ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n) ∧
    (∑ i, B i) = s ∧ ∑ i, (B i).sum ^ 2 = e
  have ex : ∃ e, P e := by
    obtain ⟨B,hB,eB⟩ := deal m n s hc
    exact ⟨_,B,hB,eB,rfl⟩
  obtain ⟨B,hB,eB,best⟩ := Nat.find_spec ex
  refine ⟨B,hB,eB,?_⟩
  intro i j x xi xj
  by_cases ij : i = j
  · subst j
    omega
  obtain ⟨A,hA⟩ := Multiset.exists_cons_of_mem xi
  obtain ⟨C,hC⟩ := Multiset.exists_cons_of_mem xj
  let G := fun k => if k = i then (x+1) ::ₘ A else if k = j then x ::ₘ C else B k
  have gi : G i = (x+1) ::ₘ A := by simp [G]
  have gj : G j = x ::ₘ C := by simp [G, Ne.symm ij]
  have off : ∀ k, k ≠ i → k ≠ j → G k = B k := by
    intro k ki kj
    simp [G,ki,kj]
  have size : ∀ k, (G k).card = n := by
    intro k
    by_cases ki : k = i
    · subst k
      simpa [gi,hA] using hB i
    by_cases kj : k = j
    · subst k
      simpa [gj,hC] using hB j
    rw [off k ki kj, hB]
  have cover : (∑ k, G k) = s := by
    have delta := change_two B G id i j ij off
    have swap : G i + G j = B i + B j := by
      rw [gi, gj, hA, hC]
      simp only [Multiset.cons_add, Multiset.add_cons]
      rw [Multiset.cons_swap]
    simp only [id_eq, add_assoc, swap, add_left_inj] at delta
    exact delta.trans eB
  have low : (∑ k, (B k).sum ^ 2) ≤ ∑ k, (G k).sum ^ 2 := by
    rw [best]
    exact Nat.find_min' ex ⟨G,size,cover,rfl⟩
  have step := change_two B G (fun M => M.sum ^ 2) i j ij off
  have edits : (G i).sum ^ 2 + (G j).sum ^ 2 ≥ (B i).sum ^ 2 + (B j).sum ^ 2 := by
    omega
  rw [gi,gj,hA,hC] at edits
  rw [hA,hC]
  simp only [Multiset.sum_cons] at edits ⊢
  nlinarith

lemma mem_counts {K x : ℕ} {y : ℕ → ℕ} :
    x ∈ countMultiset K y ↔ x ≤ K ∧ 0 < y x := by
  simp only [countMultiset, Multiset.mem_sum, mem_range, Multiset.mem_replicate]
  constructor
  · rintro ⟨i,hi,hx,rfl⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨x,by omega,by omega,rfl⟩

lemma mass (K : ℕ) (y : ℕ → ℕ) :
    (countMultiset K y).card = ∑ v ∈ range (K+1), y v := by
  change Multiset.cardHom (countMultiset K y) = _
  unfold countMultiset
  rw [map_sum]
  exact sum_congr rfl fun v _ => Multiset.card_replicate _ _

lemma weight (K : ℕ) (y : ℕ → ℕ) :
    (countMultiset K y).sum = ∑ v ∈ range (K+1), v * y v := by
  change Multiset.sumAddMonoidHom (countMultiset K y) = _
  unfold countMultiset
  rw [map_sum]
  apply sum_congr rfl
  intro v _
  change (Multiset.replicate (y v) v).sum = _
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

lemma total {m : ℕ} (B : Fin m → Multiset ℕ) :
    (∑ i, B i).sum = ∑ i, (B i).sum :=
  map_sum Multiset.sumAddMonoidHom B univ

/-- At a missing sum, classify packets as low or high. If a value
appears in a high packet, every smaller value occurs in a high packet
and none of the strictly smaller values occurs in a low packet. -/
lemma no_gaps {m n K : ℕ} {y : ℕ → ℕ}
    (hy : ∀ v < K, 0 < y (v+1) → 0 < y v)
    (B : Fin m → Multiset ℕ) (size : ∀ i, (B i).card = n)
    (cover : ∑ i, B i = countMultiset K y)
    (good : ∀ i j x, x ∈ B i → x + 1 ∈ B j → (B j).sum ≤ (B i).sum + 1) :
    ∀ i j, (B i).sum < (B j).sum → ∃ k, (B k).sum = (B i).sum + 1 := by
  classical
  intro i j ij
  by_contra gap
  have pred : ∀ z l, z+1 ∈ B l → ∃ k, z ∈ B k := by
    intro z l hz
    have mem : z+1 ∈ countMultiset K y := by
      rw [← cover]
      exact Multiset.mem_sum.mpr ⟨l,mem_univ _,hz⟩
    obtain ⟨hK,hp⟩ := mem_counts.mp mem
    have back : z ∈ countMultiset K y :=
      mem_counts.mpr ⟨by omega, hy z hK hp⟩
    rw [← cover] at back
    obtain ⟨k,_,hk⟩ := Multiset.mem_sum.mp back
    exact ⟨k,hk⟩
  have sep : ∀ z l, z ∈ B l → (B i).sum < (B l).sum → ∀ x ∈ B i, z ≤ x := by
    intro z
    induction z with
    | zero => intros; omega
    | succ z ih =>
      intro l zl il x xi
      have ne := fun k => show (B k).sum ≠ (B i).sum + 1 from fun e => gap ⟨k,e⟩
      have step : ∀ k, z ∈ B k → (B i).sum < (B k).sum := by
        intro k zk
        have := good k l z zk zl
        have := ne l
        omega
      obtain ⟨k,zk⟩ := pred z l zl
      have hx := ih k zk (step k zk) x xi
      by_cases e : z = x
      · subst x
        exact (lt_irrefl _ (step i xi)).elim
      omega
  have nonempty : B i ≠ 0 := by
    intro hi
    have hj : B j = 0 := Multiset.card_eq_zero.mp (by rw [size, ← size i, hi]; rfl)
    simp [hi,hj] at ij
  have ex := Multiset.exists_mem_of_ne_zero nonempty
  have hi := Multiset.card_nsmul_le_sum (s := B i) (a := Nat.find ex)
    (fun x hx => Nat.find_min' ex hx)
  have hj := Multiset.sum_le_card_nsmul (B j) (Nat.find ex)
    (fun z hz => sep z j hz ij _ (Nat.find_spec ex))
  rw [size] at hi hj
  exact (not_le_of_gt ij) (hj.trans hi)

lemma sort_stair (f : Fin m → ℕ)
    (step : ∀ i j, f i < f j → ∃ k, f k = f i+1) :
    TwoRuns.Stair (f ∘ Tuple.sort f) := by
  let e := Tuple.sort f
  let g := f ∘ e
  have mon : Monotone g := Tuple.monotone_sort f
  intro i j ij
  refine ⟨mon ij, ?_⟩
  change g j + i.val ≤ g i + j.val
  generalize he : j.val - i.val = d
  induction d generalizing j with
  | zero =>
    have : j = i := by omega
    subst j
    omega
  | succ d ih =>
    let p : Fin m := ⟨j.val-1,by omega⟩
    have pe : p.val + 1 = j.val := by dsimp [p]; omega
    have w := ih p (by omega) (by omega)
    suffices g j ≤ g p + 1 by omega
    by_contra! h
    obtain ⟨k,hk⟩ := step (e p) (e j) (show g p < g j from by omega)
    obtain ⟨l,rfl⟩ := e.surjective k
    change g l = g p + 1 at hk
    rcases (show l ≤ p ∨ j ≤ l from by omega) with hl | hl
    · have := mon hl
      omega
    · have := mon hl
      omega

def line (i : Fin m) := i.val - 1

lemma line_count (K : ℕ) :
    (∑ i : Fin (K+2), ({line i} : Multiset ℕ)) =
      ({0} : Multiset ℕ) + ∑ v ∈ range (K+1), ({v} : Multiset ℕ) := by
  rw [Fin.sum_univ_succ,← Fin.sum_univ_eq_sum_range]
  simp [line]

lemma line_total (h : 1 ≤ m) :
    (∑ i : Fin m, line i) + (m-1) = ∑ i : Fin m, i.val := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 from by omega)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i : Fin (k+1) => i.val)]
  simp [line,sum_add_distrib]

lemma sum_twice (m : ℕ) :
    (∑ i : Fin m, i.val) + (∑ i : Fin m, i.val) = (m-1)*m := by
  calc
    _ = (∑ i : Fin m, i.val) + ∑ i : Fin m, (Fin.revPerm i).val := by
      rw [Equiv.sum_comp Fin.revPerm (fun i : Fin m => i.val)]
    _ = ∑ _ : Fin m, (m-1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      change i.val + i.rev.val = m-1
      rw [Fin.val_rev]
      omega
    _ = _ := by simp [Nat.mul_comm]

lemma peel_line (hn : 1 ≤ n) (y : ℕ → ℕ) (hy : ∀ v < K, y (v+1) ≤ y v)
    (hyK : 0 < y K) (sz : ∑ v ∈ range (K+1), y v = n * (K+2)) :
    ∃ z : ℕ → ℕ, (∀ v < K, 0 < z (v+1) → 0 < z v) ∧
      countMultiset K y = countMultiset K z + ∑ i : Fin (K+2), ({line i} : Multiset ℕ) := by
  have cmp (i j : ℕ) (ij : i ≤ j) (jK : j ≤ K) : y j ≤ y i := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hy j (by omega)).trans (ih (by omega))
  have top : n+1 ≤ y 0 := by
    by_contra! h
    have le : (∑ v ∈ range (K+1), y v) ≤ ∑ _v ∈ range (K+1), n :=
      sum_le_sum fun v hv => (cmp 0 v (Nat.zero_le _) (Nat.lt_succ_iff.mp
        (mem_range.mp hv))).trans (by omega)
    simp only [sz, sum_const, card_range, smul_eq_mul] at le
    nlinarith
  let z := fun v => y v - 1 - if v = 0 then 1 else 0
  have split (v : ℕ) (vK : v ≤ K) : y v = z v + (if v = 0 then 1 else 0) + 1 := by
    have := cmp v K vK le_rfl
    dsimp [z]
    split_ifs <;> subst_vars <;> omega
  refine ⟨z, ?_, ?_⟩
  · intro v hv h
    have a := split v (by omega)
    have b := split (v+1) (by omega)
    have := hy v hv
    by_cases v0 : v = 0
    · subst v
      by_cases n1 : n = 1
      · have ge : (∑ j ∈ range (K+1), ((if j = 0 then 1 else 0) + 1)) <
            ∑ j ∈ range (K+1), y j := by
          refine sum_lt_sum (fun j hj => ?_) ⟨1,show 1 ∈ range (K+1) by rw [mem_range]; omega,?_⟩
          · have := split j (Nat.lt_succ_iff.mp (mem_range.mp hj))
            omega
          · simp at b h ⊢
            omega
        simp [sum_add_distrib, sz, n1] at ge
        omega
      simp at a
      omega
    · simp [v0] at a b
      omega
  · rw [line_count, ← add_assoc]
    unfold countMultiset
    have h0 : ({0} : Multiset ℕ) =
        ∑ v ∈ range (K+1), Multiset.replicate (if v = 0 then 1 else 0) v := by
      rw [sum_eq_single 0]
      · simp
      · intro v _ hv
        simp [hv]
      · simp
    rw [h0,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    rw [split v (Nat.lt_succ_iff.mp (mem_range.mp hv)),Multiset.replicate_add,
        Multiset.replicate_add,Multiset.replicate_one]

/-- H2 when the actual support size is one below the number of blocks. -/
theorem shortRail (hn : 1 ≤ n) (hc : K+1 ≤ c)
    (y : ℕ → ℕ) (hy : ∀ v < K, y (v+1) ≤ y v)
    (hyK : 0 < y K) (sz : ∑ v ∈ range (K+1), y v = n * (K+2))
    (wt : (∑ v ∈ range (K+1), v * y v) + (∑ i : Fin (K+2), i.val) = c * (K+2)) :
    ∃ B : Fin (K+2) → Multiset ℕ, (∀ i, (B i).card = n ∧ (B i).sum + i.val = c) ∧
        ∑ i, B i = countMultiset K y := by
  obtain ⟨z,hz,eq⟩ := peel_line hn y hy hyK sz
  have card : (∑ i : Fin (K+2), ({line i} : Multiset ℕ)).card = K+2 := by
    change Multiset.cardHom _ = _
    rw [map_sum]
    simp
  have hcard : (countMultiset K z).card = (n-1) * (K+2) := by
    rw [← mass,eq,Multiset.card_add,card] at sz
    rw [Nat.sub_mul,one_mul]
    omega
  obtain ⟨B,hB,eB,good⟩ := stable (countMultiset K z) hcard
  let f := fun i => (B i).sum
  have step : TwoRuns.Stair (f ∘ Tuple.sort f) := sort_stair f (no_gaps hz B hB eB good)
  let t := c - (K+1)
  have hs : ∑ i, (f ∘ Tuple.sort f) i = (t+1)*(K+1) + t*1 := by
    rw [show (∑ i, (f ∘ Tuple.sort f) i) = ∑ i, f i from Equiv.sum_comp (Tuple.sort f) f]
    rw [← weight,eq,Multiset.sum_add,← eB,total,total] at wt
    simp only [Multiset.sum_singleton] at wt
    have d := sum_twice (K+2)
    have l := line_total (show 1 ≤ K+2 by omega)
    rw [show K+2-1 = K+1 by omega] at d l
    have et : c = t + (K+1) := by dsimp [t]; omega
    rw [et,add_mul] at wt
    dsimp [f]
    rw [add_mul,one_mul,mul_one]
    rw [show t*(K+2) = t*(K+1) + t by ring] at wt
    omega
  obtain ⟨p,q,h⟩ := TwoRuns.add_to_repeat (a:=K+1) (b:=1) (by omega) le_rfl _ step t hs
  let u := Fin.revPerm.trans (p.trans (Tuple.sort f))
  let v := Fin.revPerm.trans q
  refine ⟨fun i => B (u i) + {line (v i)}, ?_, ?_⟩
  · intro i
    dsimp only
    constructor
    · rw [Multiset.card_add,hB,Multiset.card_singleton]
      omega
    · rw [Multiset.sum_add,Multiset.sum_singleton]
      have hi := h (Fin.revPerm i)
      change (B (u i)).sum + (v i).val + (if (v i).val < 1 then 1 else 0) =
        t+1+i.rev.val at hi
      rw [Fin.val_rev] at hi
      unfold line
      dsimp [t] at hi
      split_ifs at hi <;> omega
  · rw [sum_add_distrib,Equiv.sum_comp u B,
        Equiv.sum_comp v (fun i => ({line i} : Multiset ℕ)),eB,eq]

end Rail



open Finset Rail TwoRuns
namespace Stripe
variable {m n h a b K c : ℕ}

lemma stable_all {m n : ℕ} (s : Multiset ℕ) (hc : s.card = n * m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n) ∧ (∑ i, B i) = s ∧
      ∀ i j x y, x ∈ B i → y ∈ B j → x < y → (B j).sum + x ≤ (B i).sum + y := by
  classical
  let P := fun e : ℕ => ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n) ∧
    (∑ i, B i) = s ∧ ∑ i, (B i).sum ^ 2 = e
  have ex : ∃ e, P e := by
    obtain ⟨B,hB,eB⟩ := deal m n s hc
    exact ⟨_,B,hB,eB,rfl⟩
  obtain ⟨B,hB,eB,best⟩ := Nat.find_spec ex
  refine ⟨B,hB,eB,?_⟩
  intro i j x y xi xj xy
  by_cases ij : i = j
  · subst j
    omega
  obtain ⟨A,hA⟩ := Multiset.exists_cons_of_mem xi
  obtain ⟨C,hC⟩ := Multiset.exists_cons_of_mem xj
  let G := fun k => if k = i then y ::ₘ A else if k = j then x ::ₘ C else B k
  have gi : G i = y ::ₘ A := by simp [G]
  have gj : G j = x ::ₘ C := by simp [G, Ne.symm ij]
  have off : ∀ k, k ≠ i → k ≠ j → G k = B k := by
    intro k ki kj
    simp [G,ki,kj]
  have size : ∀ k, (G k).card = n := by
    intro k
    by_cases ki : k = i
    · subst k
      simpa [gi,hA] using hB i
    by_cases kj : k = j
    · subst k
      simpa [gj,hC] using hB j
    rw [off k ki kj, hB]
  have cover : (∑ k, G k) = s := by
    have delta := change_two B G id i j ij off
    have swap : G i + G j = B i + B j := by
      rw [gi, gj, hA, hC]
      simp only [Multiset.cons_add, Multiset.add_cons]
      rw [Multiset.cons_swap]
    simp only [id_eq, add_assoc, swap, add_left_inj] at delta
    exact delta.trans eB
  have low : (∑ k, (B k).sum ^ 2) ≤ ∑ k, (G k).sum ^ 2 := by
    rw [best]
    exact Nat.find_min' ex ⟨G,size,cover,rfl⟩
  have step := change_two B G (fun M => M.sum ^ 2) i j ij off
  have edits : (G i).sum ^ 2 + (G j).sum ^ 2 ≥ (B i).sum ^ 2 + (B j).sum ^ 2 := by
    omega
  rw [gi,gj,hA,hC] at edits
  rw [hA,hC]
  simp only [Multiset.sum_cons] at edits ⊢
  have ac : C.sum ≤ A.sum := by
    by_contra! h
    nlinarith
  omega

def Dense (s : Multiset ℕ) (h : ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ t, x < t → t ≤ y → t ≠ h → t ∈ s ∨ t+1 ∈ s

def Bad (B : Fin m → Multiset ℕ) (t : ℕ) : Prop :=
  (∃ i, (B i).sum < t) ∧ (∃ j, t ≤ (B j).sum) ∧ ∀ k, (B k).sum ≠ t ∧ (B k).sum ≠ t+1

lemma rise (B : Fin m → Multiset ℕ) (size : ∀ i, (B i).card = n)
    (i j : Fin m) (ij : (B i).sum < (B j).sum) : ∃ x ∈ B i, ∃ y ∈ B j, x < y := by
  classical
  have n0 : B i ≠ 0 := by
    intro hi
    have hj : B j = 0 := Multiset.card_eq_zero.mp (by rw [size, ← size i, hi]; rfl)
    simp [hi,hj] at ij
  have ex := Multiset.exists_mem_of_ne_zero n0
  refine ⟨_,Nat.find_spec ex, ?_⟩
  by_contra! H
  have hi := Multiset.card_nsmul_le_sum (s := B i) (a := Nat.find ex)
    (fun x hx => Nat.find_min' ex hx)
  have hj := Multiset.sum_le_card_nsmul (B j) (Nat.find ex) H
  rw [size] at hi hj
  exact (not_le_of_gt ij) (hj.trans hi)

lemma crossing (B : Fin m → Multiset ℕ) (size : ∀ i, (B i).card = n)
    (t : ℕ) (bad : Bad B t) :
    ∃ i j x y, (B i).sum < t ∧ t ≤ (B j).sum ∧ x ∈ B i ∧ y ∈ B j ∧ x < y ∧
      ∀ z ∈ ∑ k, B k, x < z → z < y → False := by
  classical
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,_⟩ := bad
  let P := fun d : ℕ => ∃ i j x y, (B i).sum < t ∧ t ≤ (B j).sum ∧
    x ∈ B i ∧ y ∈ B j ∧ x < y ∧ y-x = d
  have ex : ∃ d, P d := by
    obtain ⟨x,hx,y,hy,xy⟩ := rise B size u v (by omega)
    exact ⟨_,u,v,x,y,hu,hv,hx,hy,xy,rfl⟩
  obtain ⟨i,j,x,y,hi,hj,hx,hy,xy,dd⟩ := Nat.find_spec ex
  refine ⟨i,j,x,y,hi,hj,hx,hy,xy,?_⟩
  intro z hz xz zy
  obtain ⟨k,_,zk⟩ := Multiset.mem_sum.mp hz
  by_cases hk : (B k).sum < t
  · have := Nat.find_min' ex (show P (y-z) from ⟨k,j,z,y,hk,hj,zk,hy,zy,rfl⟩)
    omega
  · have := Nat.find_min' ex (show P (z-x) from ⟨i,k,x,z,hi,by omega,hx,zk,xz,rfl⟩)
    omega

lemma breach (B : Fin m → Multiset ℕ) (size : ∀ i, (B i).card = n)
    (dense : Dense (∑ i, B i) h)
    (good : ∀ i j x y, x ∈ B i → y ∈ B j → x < y → (B j).sum + x ≤ (B i).sum + y)
    (t : ℕ) (bad : Bad B t) :
    ∃ i j, (B i).sum < t ∧ t + 2 ≤ (B j).sum ∧ h-1 ∈ B i ∧ h+2 ∈ B j ∧ 0 < h := by
  obtain ⟨i,j,x,y,hi,hj,hx,hy,xy,miss⟩ := crossing B size t bad
  have a := bad.2.2 j
  have d := good i j x y hx hy xy
  have hxy : x + 3 ≤ y := by omega
  have xs : x ∈ ∑ i, B i := Multiset.mem_sum.mpr ⟨i,mem_univ _,hx⟩
  have ys : y ∈ ∑ i, B i := Multiset.mem_sum.mpr ⟨j,mem_univ _,hy⟩
  have he : x+1 = h := by
    by_contra ne
    rcases dense x xs y ys (x+1) (by omega) (by omega) ne with z | z
    · exact miss _ z (by omega) (by omega)
    · exact miss _ z (by omega) (by omega)
  rcases dense x xs y ys (x+2) (by omega) (by omega) (by omega) with z | z
  · exact (miss _ z (by omega) (by omega)).elim
  have e : y = h+2 := by
    by_contra hn
    exact miss _ z (by omega) (by omega)
  exact ⟨i,j,hi,by omega,by rwa [show h-1=x by omega],by rwa [← e],by omega⟩

theorem packets {s : Multiset ℕ} (size : s.card = n*m) (dense : Dense s h) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n) ∧ ∑ i, B i = s ∧
      Almost (fun i => (B i).sum) := by
  obtain ⟨B,hB,eB,good⟩ := stable_all s size
  refine ⟨B,hB,eB,?_⟩
  rw [← eB] at dense
  have uniq (t u : ℕ) (bt : Bad B t) (bu : Bad B u) : u ≤ t := by
    obtain ⟨i,_,hi,_,hx,_,hp⟩ := breach B hB dense good t bt
    obtain ⟨_,j,_,hj,_,hy,_⟩ := breach B hB dense good u bu
    have := good i j _ _ hx hy (by omega)
    omega
  have ex : ∃ d, ∀ t, Bad B t → t = d := by
    by_cases h : ∃ d, Bad B d
    · obtain ⟨d,hd⟩ := h
      exact ⟨d,fun t ht => le_antisymm (uniq d t hd ht) (uniq t d ht hd)⟩
    exact ⟨0,fun t ht => (h ⟨t,ht⟩).elim⟩
  obtain ⟨d,hd⟩ := ex
  refine ⟨d,?_⟩
  intro i j t it tj td
  by_contra! H
  exact td (hd t ⟨⟨i,it⟩,⟨j,tj⟩,H⟩)

end Stripe



open Finset Rail TwoRuns
namespace Stripe
variable {m n h a b K c : ℕ}



def bag (x : Fin m → ℕ) := ∑ i, ({x i} : Multiset ℕ)

def run (m u : ℕ) := bag (fun i : Fin m => u + i.val)

lemma in_bag {x : Fin m → ℕ} {u : ℕ} : u ∈ bag x ↔ ∃ i, u = x i := by
  simp [bag,Multiset.mem_sum]

lemma bag_size (x : Fin m → ℕ) : (bag x).card = m := by
  change Multiset.cardHom (∑ i, ({x i} : Multiset ℕ)) = _
  rw [map_sum]
  simp

lemma bag_sum (x : Fin m → ℕ) : (bag x).sum = ∑ i, x i := by
  rw [bag,total]
  simp

lemma almost_bag (x : Fin m → ℕ) (g : Almost x) : ∃ h, Dense (bag x) h := by
  obtain ⟨h,hh⟩ := g
  refine ⟨h,?_⟩
  intro u hu v hv t ut tv th
  obtain ⟨i,rfl⟩ := in_bag.mp hu
  obtain ⟨j,rfl⟩ := in_bag.mp hv
  obtain ⟨k,hk|hk⟩ := hh i j t ut tv th
  · exact Or.inl (in_bag.mpr ⟨k,hk.symm⟩)
  · exact Or.inr (in_bag.mpr ⟨k,hk.symm⟩)

theorem oneRun (hm : 1 ≤ m) (x : Fin (n*m) → ℕ) (g : Almost x) (t u : ℕ)
    (w : ∑ i, x i = t * m) :
    ∃ B : Fin m → Multiset ℕ,
      (∀ i, (B i).card = n+1 ∧ (B i).sum = t + u + i.val) ∧
        ∑ i, B i = bag x + run m u := by
  obtain ⟨_,hg⟩ := almost_bag x g
  obtain ⟨A,hA,eA,good⟩ := packets (m := m) (n := n) (bag_size x) hg
  have W : ∑ i, (A i).sum = t * m := by rw [← total,eA,bag_sum,w]
  obtain ⟨p,q,h⟩ := centered hm (fun i => (A i).sum) good t W
  refine ⟨fun i => A (p i) + {u+(q i).val}, ?_, ?_⟩
  · intro i
    dsimp only
    rw [Multiset.card_add,Multiset.card_singleton,hA,Multiset.sum_add,Multiset.sum_singleton]
    have hi := h i
    constructor <;> omega
  · rw [sum_add_distrib,Equiv.sum_comp p A,Equiv.sum_comp q
          (fun i : Fin m => ({u+i.val} : Multiset ℕ)),eA]
    rfl

lemma combine {A : Fin a → Multiset ℕ} {B : Fin b → Multiset ℕ}
    (ga : Fin a → ℕ) (gb : Fin b → ℕ) (g : Fin (a+b) → ℕ)
    (ea : ∀ i, g (Fin.castAdd b i) = ga i)
    (eb : ∀ i, g (Fin.natAdd a i) = gb i)
    (ha : ∀ i, (A i).card = n ∧ (A i).sum = ga i)
    (hb : ∀ i, (B i).card = n ∧ (B i).sum = gb i) :
    ∃ C : Fin (a+b) → Multiset ℕ, (∀ i, (C i).card = n ∧ (C i).sum = g i) ∧
      ∑ i, C i = (∑ i, A i) + ∑ j, B j := by
  let e : (Fin a ⊕ Fin b) ≃ Fin (a+b) := finSumFinEquiv
  let C := (Sum.elim A B) ∘ e.symm
  have E (i) : C (e i) = Sum.elim A B i := by simp [C]
  refine ⟨C,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [E]
    cases j with
    | inl j =>
      change (A j).card = n ∧ (A j).sum = g (Fin.castAdd b j)
      rw [ea]
      exact ha j
    | inr j =>
      change (B j).card = n ∧ (B j).sum = g (Fin.natAdd a j)
      rw [eb]
      exact hb j
  · rw [← Equiv.sum_comp e C,Fintype.sum_sum_type]
    simp only [E,Sum.elim_inl,Sum.elim_inr]

end Stripe

open Finset Rail TwoRuns Stripe
namespace TwoLeft
variable {m n h a b K c t d : ℕ}

lemma rank_stair {z : ℕ → ℕ} (size : (countMultiset K z).card = m)
    (support : ∀ i < K, 0 < z (i+1) → 0 < z i) :
    ∃ x : Fin m → ℕ, Stair x ∧ bag x = countMultiset K z := by
  obtain ⟨B,hB,eB,good⟩ := stable (n:=1) (m:=m) (countMultiset K z) (by rwa [one_mul])
  let f := fun i => (B i).sum
  have E (i) : ({f i} : Multiset ℕ) = B i := by
    obtain ⟨u,hu⟩ := Multiset.card_eq_one.mp (hB i)
    simp [f,hu]
  refine ⟨f ∘ Tuple.sort f, sort_stair f (no_gaps support B hB eB good), ?_⟩
  unfold bag
  simp only [Function.comp_apply,E]
  rw [Equiv.sum_comp,eB]

lemma dense_red (x : Fin (a+b) → ℕ) (g : Stair x) (u r : ℕ) :
    Dense (bag (fun i => x (red a b u r i))) 0 := by
  let f := fun i => x (red a b u r i)
  have st (i j : Fin a) (ij : i ≤ j) :
      f i ≤ f j ∧ f j + 2*i.val ≤ f i + 2*j.val := by
    have d := red_step (a:=a) (b:=b) u r i j ij
    have H := g (red a b u r i) (red a b u r j) (by omega)
    dsimp [f]
    omega
  intro l hl z hz t lt tz _
  obtain ⟨i,rfl⟩ := in_bag.mp hl
  obtain ⟨j,rfl⟩ := in_bag.mp hz
  change f i < t at lt
  change t ≤ f j at tz
  let S := univ.filter (fun k : Fin a => t ≤ f k)
  obtain ⟨k,hk,small⟩ := exists_min_image S Fin.val
    (show S.Nonempty from ⟨j,mem_filter.mpr ⟨mem_univ _,tz⟩⟩)
  have tk := (mem_filter.mp hk).2
  have ik : i < k := lt_of_not_ge fun ki => lt.not_ge (tk.trans (st k i ki).1)
  let p : Fin a := ⟨k.val-1,by omega⟩
  have pk : p.val+1 = k.val := by dsimp [p]; omega
  have pt : f p < t := by
    by_contra! h
    have := small p (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  have := st p k (by omega)
  rcases show t = f k ∨ t+1 = f k from by omega with hk'|hk'
  · exact Or.inl (in_bag.mpr ⟨k,hk'⟩)
  · exact Or.inr (in_bag.mpr ⟨k,hk'⟩)

lemma pair_two (s : Multiset ℕ) (size : s.card = n*2)
    (w : s.sum = t*2+1) (g : Dense s 0) :
    ∃ B : Fin 2 → Multiset ℕ, (∀ i, (B i).card = n ∧ (B i).sum = t + i.val) ∧
        ∑ i, B i = s := by
  obtain ⟨B,hB,eB,good⟩ := stable_all (m:=2) (n:=n) s size
  have E := eB
  rw [← eB] at g w
  rw [total,Fin.sum_univ_two] at w
  have d : ¬ Bad B t := by
    intro ht
    obtain ⟨_,_,_,_,_,_,hp⟩ := breach B hB g good _ ht
    omega
  have cases2 : ((B 0).sum = t ∧ (B 1).sum = t+1) ∨
      ((B 1).sum = t ∧ (B 0).sum = t+1) := by
    by_contra h
    have neq (p : (B 0).sum = t ∨ (B 0).sum = t+1 ∨ (B 1).sum = t ∨ (B 1).sum = t+1) : False := by
      apply h
      omega
    have nh : ¬ ((B 0).sum = t ∨ (B 0).sum = t+1 ∨ (B 1).sum = t ∨ (B 1).sum = t+1) := neq
    apply d
    constructor
    · by_cases hg : (B 0).sum < t
      · exact ⟨0,hg⟩
      exact ⟨1,by omega⟩
    constructor
    · by_cases hg : t ≤ (B 0).sum
      · exact ⟨0,hg⟩
      exact ⟨1,by omega⟩
    intro k
    rcases (show k = 0 ∨ k = 1 from by omega) with rfl|rfl <;> omega
  rcases cases2 with a|a
  · refine ⟨B,fun i => ⟨hB i,?_⟩,E⟩
    rcases (show i = 0 ∨ i = 1 from by omega) with rfl|rfl
    · exact a.1
    · exact a.2
  · refine ⟨fun i => B (Fin.revPerm i), fun i => ⟨hB _,?_⟩,?_⟩
    · rcases (show i = 0 ∨ i = 1 from by omega) with rfl|rfl
      · exact a.1
      · exact a.2
    · exact (Equiv.sum_comp Fin.revPerm B).trans E

lemma count_sorted (x : Fin m → ℕ) {z : ℕ → ℕ}
    (eq : bag x = countMultiset K z) (v : ℕ) (lv : v ≤ K) :
    ∑ i, (if v = x i then 1 else 0 : ℕ) = z v := by
  have E := congrArg (Multiset.countAddMonoidHom v) eq
  unfold bag countMultiset at E
  rw [map_sum,map_sum] at E
  change (∑ i, Multiset.count v ({x i} : Multiset ℕ)) =
    ∑ j ∈ range (K+1), Multiset.count v (Multiset.replicate (z j) j) at E
  simp only [Multiset.count_singleton,Multiset.count_replicate] at E
  rw [sum_ite_eq' (range (K+1)) v, if_pos (mem_range.mpr (by omega))] at E
  exact E

lemma low_bound (x : Fin (a+b) → ℕ) (g : Stair x)
    (z₀ z₁ s : ℕ) (h0 : ∑ i, (if 0 = x i then 1 else 0 : ℕ) = z₀)
    (h1 : ∑ i, (if 1 = x i then 1 else 0 : ℕ) = z₁)
    (enough : a ≤ z₀+z₁) (free : a ≤ z₀+s) :
    ∑ i : Fin a, x (Fin.castAdd b i) ≤ s := by
  have cut (i : Fin a) (j : Fin b) : x (Fin.castAdd b i) ≤ x (Fin.natAdd a j) := by
    exact (g _ _ (by apply Fin.le_def.mpr; rw [Fin.val_castAdd,Fin.val_natAdd]; omega)).1
  rw [Fin.sum_univ_add] at h0 h1
  have small (i : Fin a) : x (Fin.castAdd b i) ≤ 1 := by
    by_contra! h
    have e0 (j : Fin b) : (if 0 = x (Fin.natAdd a j) then 1 else 0 : ℕ) = 0 :=
      if_neg (by have := cut i j; omega)
    have e1 (j : Fin b) : (if 1 = x (Fin.natAdd a j) then 1 else 0 : ℕ) = 0 :=
      if_neg (by have := cut i j; omega)
    simp only [e0,e1,sum_const_zero,add_zero] at h0 h1
    have le : (∑ k : Fin a,
        ((if 0 = x (Fin.castAdd b k) then 1 else 0) +
         (if 1 = x (Fin.castAdd b k) then 1 else 0) : ℕ)) < ∑ _ : Fin a, (1:ℕ) := by
      refine sum_lt_sum (fun k _ => ?_) ⟨i,mem_univ _,?_⟩ <;> split_ifs <;> omega
    rw [sum_add_distrib,h0,h1] at le
    simp at le
    omega
  by_cases tail : ∃ j : Fin b, x (Fin.natAdd a j) = 0
  · obtain ⟨j,hj⟩ := tail
    have eq (i : Fin a) : x (Fin.castAdd b i) = 0 := by have := cut i j; omega
    simp [eq]
  push Not at tail
  have e0 (j : Fin b) : (if 0 = x (Fin.natAdd a j) then 1 else 0 : ℕ) = 0 :=
    if_neg (Ne.symm (tail j))
  simp only [e0,sum_const_zero,add_zero] at h0
  have lim : (∑ i : Fin a, (x (Fin.castAdd b i) +
      (if 0 = x (Fin.castAdd b i) then 1 else 0))) = ∑ _ : Fin a, (1:ℕ) := by
    apply sum_congr rfl
    intro i _
    have := small i
    split_ifs <;> omega
  rw [sum_add_distrib,h0] at lim
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at lim
  omega

lemma high_bound (x : Fin (a+b) → ℕ) (g : Stair x)
    (s : ℕ) (ab : 0 < a+b) (avg : s*(a+b) ≤ a*∑ i, x i) :
    s ≤ ∑ i : Fin a, x ⟨i.val + b,by omega⟩ := by
  let e : (Fin b ⊕ Fin a) ≃ Fin (a+b) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm b a))
  have eq := Equiv.sum_comp e x
  rw [Fintype.sum_sum_type] at eq
  have er (i : Fin a) : e (.inr i) = ⟨i.val + b,by omega⟩ := by
    apply Fin.ext
    change b + i.val = i.val + b
    omega
  simp_rw [er] at eq
  have le : a * (∑ j : Fin b, x (e (.inl j))) ≤
      b * (∑ i : Fin a, x ⟨i.val+b,by omega⟩) := by
    calc
      _ = ∑ j : Fin b, ∑ _ : Fin a, x (e (.inl j)) := by simp [mul_sum]
      _ ≤ ∑ _ : Fin b, ∑ i : Fin a, x ⟨i.val+b,by omega⟩ := by
        apply sum_le_sum
        intro j _
        apply sum_le_sum
        intro i _
        exact (g _ _ (by apply Fin.le_def.mpr; change j.val ≤ i.val+b; omega)).1
      _ = _ := by simp
  rw [← eq,mul_add a] at avg
  apply le_of_mul_le_mul_right _ ab
  nlinarith

lemma amounts (hK : 1 ≤ K) (z : ℕ → ℕ) (hz : ∀ i < K, z (i+1) ≤ z i)
    (sz : ∑ i ∈ range (K+1), z i = d*(K+3)+2)
    (wt : ∑ i ∈ range (K+1), i * z i = (K+3)*t + 2*K + 3) :
    (d+1)*2 ≤ z 0 + z 1 ∧ (d+1)*2 ≤ z 0 + (t*2+1) := by
  have cmp (i j : ℕ) (ij : i ≤ j) (jK : j ≤ K) : z j ≤ z i := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hz j (by omega)).trans (ih (by omega))
  have z10 : z 1 ≤ z 0 := cmp 0 1 (by omega) hK
  constructor
  · by_contra! h
    have d1 : z 1 ≤ d := by omega
    have alt : (∑ i ∈ range (K+1), z i) ≤
        ∑ i ∈ range (K+1), (if i=0 then z 0 else z 1) := by
      apply sum_le_sum
      intro i hi
      split_ifs with h
      · subst i
        exact le_rfl
      · exact cmp 1 i (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hi))
    rw [sz,sum_range_succ'] at alt
    simp at alt
    have := Nat.mul_le_mul_right (K-1) d1
    have e1 : K * z 1 = (K-1) * z 1 + z 1 := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hK]
    have ed : (K-1)*d+d=K*d := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hK]
    nlinarith
  · have zeros : 1 ≤ z 0 := by
      by_contra! h
      have zero (i) (hi : i ∈ range (K+1)) : z i = 0 := by
        have := cmp 0 i (Nat.zero_le _) (Nat.lt_succ_iff.mp (mem_range.mp hi))
        omega
      rw [sum_eq_zero zero] at sz
      omega
    by_cases small : d ≤ t
    · omega
    have l : 2 * (∑ i ∈ range (K+1), z i) ≤
        (∑ i ∈ range (K+1), i * z i) +
        (∑ i ∈ range (K+1), if i = 0 then 2*z 0 else 0) +
        (∑ i ∈ range (K+1), if i = 1 then z 1 else 0) := by
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      by_cases i0 : i = 0
      · simp [i0]
      by_cases i1 : i = 1
      · simp [i1,two_mul]
      simp only [if_neg i0,if_neg i1,add_zero]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [sz,wt,sum_ite_eq' (range (K+1)) 0, sum_ite_eq' (range (K+1)) 1,
      if_pos (mem_range.mpr (by omega)),if_pos (mem_range.mpr (by omega))] at l
    have lb := Nat.mul_le_mul_left K (show t+1 ≤ d from by omega)
    nlinarith

lemma attach (x : Fin ((d+1)*2+d*(K+1)) → ℕ) (g : Stair x)
    (w : ∑ i, x i = (K+3)*t + 2*K + 3)
    (lo : ∑ i : Fin ((d+1)*2), x (Fin.castAdd (d*(K+1)) i) ≤ t*2+1) :
    ∃ B : Fin (2+(K+1)) → Multiset ℕ, (∀ i, (B i).card = d+1 ∧ (B i).sum = t + i.val) ∧
        ∑ i, B i = bag x + run (K+1) 0 := by
  have hi := high_bound x g (t*2+1) (by omega) (by
    rw [w]
    have e : (d+1)*2*((K+3)*t+2*K+3) =
       (t*2+1)*((d+1)*2+d*(K+1))+(K+1)*(2*t+3*d+4) := by ring
    rw [e]
    omega)
  obtain ⟨u,r,hr⟩ := sweep x g _ lo hi
  let f := fun i => x (red ((d+1)*2) (d*(K+1)) u r i)
  let l := fun j => x (blue ((d+1)*2) (d*(K+1)) u r j)
  have summ : ∑ j, l j = (t+2)*(K+1) := by
    have H := split_sum x u r
    rw [hr,w] at H
    change t*2 + 1 + (∑ j, l j) = _ at H
    nlinarith
  have cover : bag f + bag l = bag x := by
    have H := Equiv.sum_comp (mix ((d+1)*2) (d*(K+1)) u r)
      (fun i => ({x i} : Multiset ℕ))
    rw [Fintype.sum_sum_type] at H
    exact H
  obtain ⟨A,hA,eA⟩ := pair_two (n:=d+1) (t:=t) (bag f) (bag_size f)
    ((bag_sum f).trans hr) (dense_red x g u r)
  obtain ⟨B,hB,eB⟩ := oneRun (show 1 ≤ K+1 by omega) l (blue_almost x g u r) (t+2) 0 summ
  obtain ⟨C,hC,eC⟩ := combine (fun k : Fin 2 => t+k.val)
    (fun j : Fin (K+1) => t+2+0+j.val) (fun i => t+i.val) (fun _ => rfl)
    (fun j => by rw [Fin.val_natAdd]; omega) hA hB
  refine ⟨C,hC,?_⟩
  rw [eC,eA,eB,← add_assoc,cover]

lemma remove (y : ℕ → ℕ) (mon : ∀ i < K, y (i+1) ≤ y i) (top : 0 < y K) :
    ∃ z : ℕ → ℕ, (∀ i < K, z (i+1) ≤ z i) ∧
        countMultiset K y = countMultiset K z + run (K+1) 0 := by
  let z := fun i => y i - 1
  have cmp (i j : ℕ) (ij : i ≤ j) (jK : j ≤ K) : y j ≤ y i := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (mon j (by omega)).trans (ih (by omega))
  refine ⟨z,fun i hi => Nat.sub_le_sub_right (mon i hi) 1,?_⟩
  unfold run bag countMultiset
  simp only [zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun j => ({j} : Multiset ℕ)),← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have e : y i = z i + 1 := by
    have := cmp i K (Nat.lt_succ_iff.mp (mem_range.mp hi)) le_rfl
    dsimp [z]
    omega
  rw [e,Multiset.replicate_add,Multiset.replicate_one]

/-- Consecutive block sums when the support size is two below the number of blocks. -/
theorem two_left (hn : 1 ≤ n) (hc : K+2 ≤ c) (y : ℕ → ℕ)
    (hy : ∀ i < K, y (i+1) ≤ y i) (hyK : 0 < y K)
    (sz : ∑ i ∈ range (K+1), y i = n*(K+3))
    (wt : (∑ i ∈ range (K+1), i*y i) + (∑ i : Fin (K+3), i.val) = c*(K+3)) :
    ∃ B : Fin (K+3) → Multiset ℕ,
      (∀ i, (B i).card = n ∧ (B i).sum + i.val = c) ∧
        ∑ i, B i = countMultiset K y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let t := c - (K+2)
  have et : c = t + (K+2) := by dsimp [t];omega
  obtain ⟨z,hz,eq⟩ := remove y hy hyK
  rw [← mass,eq,Multiset.card_add,run,bag_size,Nat.succ_mul] at sz
  have card : (countMultiset K z).card = d*(K+3)+2 := by omega
  have sz' : (countMultiset K z).card = (d+1)*2+d*(K+1) := by rw [card]; ring
  have tr := sum_twice (K+3)
  have br := sum_twice (K+1)
  rw [show K+3-1=K+2 by omega] at tr
  rw [show K+1-1=K by omega] at br
  rw [← weight,eq,Multiset.sum_add,run,bag_sum,et] at wt
  simp only [zero_add] at wt
  have rem : (countMultiset K z).sum = (K+3)*t + 2*K + 3 := by nlinarith
  have hK : 1 ≤ K := by
    by_contra! h
    obtain rfl : K = 0 := by omega
    rw [weight] at rem
    simp at rem
  obtain ⟨enough,free⟩ := amounts (d:=d) (t:=t) hK z hz ((mass K z).symm.trans card)
      ((weight K z).symm.trans rem)
  have step (i : ℕ) (hi : i < K) (hp : 0 < z (i+1)) : 0 < z i := hp.trans_le (hz i hi)
  obtain ⟨x,g,ex⟩ := rank_stair sz' step
  have lo := low_bound x g (z 0) (z 1) (t*2+1)
    (count_sorted x ex 0 (Nat.zero_le _)) (count_sorted x ex 1 hK) enough free
  have wx : ∑ i, x i = (K+3)*t + 2*K + 3 := by rw [← bag_sum,ex,rem]
  obtain ⟨B,hB,eB⟩ := attach x g wx lo
  let e : Fin (K+3) ≃ Fin (2+(K+1)) := Fin.revPerm.trans (finCongr (by omega))
  refine ⟨fun i => B (e i),?_,?_⟩
  · intro i
    refine ⟨(hB _).1,?_⟩
    change (B (e i)).sum + i.val = c
    rw [(hB _).2]
    have ed : (e i).val = (K+3)-1-i.val := by
      change i.rev.val = _
      rw [Fin.val_rev]
      omega
    omega
  · rw [Equiv.sum_comp e B,eB,ex,eq]

end TwoLeft

theorem OMA.solution : OMA.R_finance_monotone_count_vector_blocks_R3_H2_R2.H1 := by
  intro n K m c hn hl hu hc y hy hK sz wt
  rcases (show m = K+2 ∨ m = K+3 by omega) with rfl | rfl
  · exact Rail.shortRail hn (by omega) y hy hK sz wt
  · exact TwoLeft.two_left hn (by omega) y hy hK sz wt
