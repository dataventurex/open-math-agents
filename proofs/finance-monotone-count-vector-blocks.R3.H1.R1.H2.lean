import OMAReductions.R_finance_monotone_count_vector_blocks_R3_H1_R1
import Mathlib

/-!
# Monotone inventories with n < c ≤ 2n

Write c = n+k. Theorem `PerLayer.middle_all` gives a partition of the
positive labels into m packets, each of weight c with at most n labels.
It works for arbitrary m. The final projection keeps the labels at least
three and checks both budgets in the second step of #400215.

First we need the unconstrained packing result used for the case c ≤ n.
The two single-layer lemmas follow in substance from Chen, Fu, Wang and
Zhou, Theorem 1.1, Taiwanese J. Math. 9 (2005), DOI 10.11650/twjm/1500407887.
The proof below uses two consecutive runs for full packets, a strengthening
of our two-permutation lemma from #395130, and kernel-checked certificates
for a bounded family of small partitions. The two steps import only their
common reduction and Mathlib, so this part is included in each file.

The length bound requires a separate argument. Minimize variance of
packet lengths. If there is a long packet then it can pay a single label
of any other packet by a subset. This isolates labels above k and bounds
a charge on each remaining packet. Give label v the extra weight v-1.
There is enough extra weight to reach k per packet. Make that cover using
the unconstrained theorem with a possible remainder. Trim until each
packet fits, then restore unused labels in decreasing order. Prefix
bounds from the charges guarantee room. At c=2n a parity bound handles
the final copies of 2. Fill residual capacity with ones.

Thanks to @SkylerIreland for the problem statement and @Magicalliuning
for the short-support reduction #400215, following #394521.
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

private theorem close_chip {m : ℕ} (p q : Equiv.Perm (Fin m)) (i j : Fin m)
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
private theorem fireMean {m c : ℕ} (f : Fin m → ℕ)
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
    (gap : ∀ i j t, f i < t → t ≤ f j → ∃ k, f k = t ∨ f k = t + 1)
    (i j : Fin m) (dist : f i + 2 ≤ f j) (p q : Equiv.Perm (Fin m))
    (h : ∀ k, f k + (p k).val + (q k).val + (if k = i then 1 else 0) =
      c + (if k = j then 1 else 0)) :
    ∃ a b : Equiv.Perm (Fin m), ∀ k, f k + (a k).val + (b k).val = c := by
  generalize hd : f j - f i = d
  induction d using Nat.strong_induction_on generalizing i p q with
  | h d ih =>
    have ij : i ≠ j := by intro e; subst j; omega
    have hi := h i
    simp [ij] at hi
    by_cases close : f j ≤ f i + 3
    · have hj := h j
      simp [Ne.symm ij] at hj
      obtain ⟨a, b, hab⟩ := close_chip p q i j ij (by omega) (by omega)
      exact ⟨a, b, fun k => by have h1 := hab k; have h2 := h k; omega⟩
    obtain ⟨r, hr⟩ := gap i j (f i + 1) (by omega) (by omega)
    have ir : i ≠ r := by intro e; subst r; omega
    have rj : r ≠ j := by intro e; subst r; omega
    have ht := h r
    simp only [if_neg (Ne.symm ir), if_neg rj] at ht
    obtain ⟨a, b, hab⟩ := close_chip p q i r ir (by omega) (by omega)
    exact ih (f j - f r) (by omega) r (by omega) a b
      (fun k => by have h1 := hab k; have h2 := h k; omega) rfl

/-- Equalize a list with steps at most two by smoothing its extrema, inducting on
the sum of squares, then spreading equal permutation sums. -/
theorem balancedTwo (m c : ℕ) (hm : 2 ≤ m) (f : Fin m → ℕ)
    (gap : ∀ i j t, f i < t → t ≤ f j → ∃ k, f k = t ∨ f k = t + 1)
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
    have gapg : ∀ a b t, g a < t → t ≤ g b → ∃ k, g k = t ∨ g k = t + 1 := by
      intro a b t at' tb
      by_cases succ : g b ≤ t + 1
      · exact ⟨b, by omega⟩
      have ha := rng a
      have hb := rng b
      obtain ⟨k, hk⟩ := gap i j t (by omega) (by omega)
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
    apply fireTransfer f gap i j dist p q
    intro k
    have hk := he k
    by_cases ki : k = i
    · subst k; simp [ij]; omega
    by_cases kj : k = j
    · subst k; simp [Ne.symm ij]; omega
    simp [ki, kj, ← ge k ki kj, hk]

end BlockChips

/- The layer [1,k] has mass k(k+1)/2. A packing records the actual
packets and the multiset of their sums separately. This permits combining
two partial packets without choosing arbitrary labels for their bins. -/
namespace PerLayer

abbrev Packed (s U : Multiset ℕ) : Prop :=
  ∃ P : Multiset (Multiset ℕ), P.join = s ∧ P.map Multiset.sum = U

abbrev slab (k : ℕ) := (Multiset.range k).map Nat.succ

abbrev pile (A : Multiset ℕ) := (A.map slab).join

abbrev many (n x : ℕ) := Multiset.replicate n x

/-- A layer with at most two non-full targets, at most one of them
strictly between zero and the height. Zero targets are allowed. -/
def H1 : Prop :=
  ∀ k c q d r : ℕ, 0 < k → 2*k ≤ c → d < c → r < c →
    (d = 0 ∨ k ≤ d ∨ r = 0 ∨ k ≤ r) →
    k*(k+1)/2 = d + q*c + r →
    Packed (slab k) (r ::ₘ d ::ₘ many q c)

/-- A split at the midpoint prevents two small targets from competing
for a single layer. -/
def H2 : Prop :=
  ∀ k c q d r t : ℕ, 0 < k → 2*k ≤ c → 0 < d → d < k → 0 < r → r < k →
    (t = c/2 ∨ t = c-c/2) →
    k*(k+1)/2 = d + (q+1)*c + r →
    Packed (slab k) ((c-t+r) ::ₘ t ::ₘ d ::ₘ many q c)

lemma packed_one (s : Multiset ℕ) : Packed s (s.sum ::ₘ 0) := by
  exact ⟨s ::ₘ 0, by simp, by simp⟩

lemma packed_add {s t U V : Multiset ℕ} (a : Packed s U) (b : Packed t V) :
    Packed (s+t) (U+V) := by
  obtain ⟨P, rfl, rfl⟩ := a
  obtain ⟨Q, rfl, rfl⟩ := b
  exact ⟨P+Q, Multiset.join_add _ _, Multiset.map_add _ _ _⟩

lemma packed_zero {s U : Multiset ℕ} (a : Packed s U) : Packed s (0 ::ₘ U) := by
  obtain ⟨P, rfl, rfl⟩ := a
  exact ⟨0 ::ₘ P, by simp, by simp⟩

lemma unpack_head {s U : Multiset ℕ} {u : ℕ} (a : Packed s (u ::ₘ U)) :
    ∃ (x t : Multiset ℕ), s = x+t ∧ x.sum = u ∧ Packed t U := by
  obtain ⟨P, rfl, e⟩ := a
  obtain ⟨x, hx, ex, er⟩ := (Multiset.map_eq_cons _ _ _ _).mpr e
  exact ⟨x,(P.erase x).join, by
    conv => lhs; rw [← Multiset.cons_erase hx, Multiset.join_cons]
    , ex, P.erase x, rfl, er⟩

lemma pack_cons {s t U : Multiset ℕ} {u : ℕ} (hx : s.sum = u) (a : Packed t U) :
    Packed (s+t) (u ::ₘ U) := by
  subst u
  simpa only [Multiset.cons_add, zero_add] using packed_add (packed_one s) a

lemma merge_one {s t U V : Multiset ℕ} {u v : ℕ}
    (a : Packed s (u ::ₘ U)) (b : Packed t (v ::ₘ V)) :
    Packed (s+t) ((u+v) ::ₘ (U+V)) := by
  obtain ⟨x,l,rfl,hx,hl⟩ := unpack_head a
  obtain ⟨y,r,rfl,hy,hr⟩ := unpack_head b
  rw [add_add_add_comm]
  exact pack_cons (by rw [Multiset.sum_add,hx,hy]) (packed_add hl hr)

lemma merge_two {s t U V : Multiset ℕ} {u u' v v' : ℕ}
    (a : Packed s (u ::ₘ u' ::ₘ U)) (b : Packed t (v ::ₘ v' ::ₘ V)) :
    Packed (s+t) ((u+v) ::ₘ (u'+v') ::ₘ (U+V)) := by
  obtain ⟨x,l,rfl,hx,hl⟩ := unpack_head a
  obtain ⟨y,r,rfl,hy,hr⟩ := unpack_head b
  rw [add_add_add_comm]
  exact pack_cons (by rw [Multiset.sum_add,hx,hy]) (merge_one hl hr)

lemma slab_add (n : ℕ) : slab (n+1) = (n+1) ::ₘ slab n := by
  rw [slab, Multiset.range_succ, Multiset.map_cons]

lemma slab_mass (k : ℕ) : (slab k).sum = k*(k+1)/2 := by
  suffices hh : 2 * (slab k).sum = k*(k+1) by omega
  induction k with
  | zero => simp [slab]
  | succ k ih => rw [slab_add, Multiset.sum_cons]; nlinarith

lemma slab_lb {k : ℕ} (h : 0 < k) : 2*k ≤ (slab k).sum + 1 := by
  rw [slab_mass]
  have : 4*k ≤ k*(k+1) + 2 := by
    by_cases h' : k = 1
    · subst k; decide
    nlinarith [Nat.sub_add_cancel (show 2 ≤ k by omega), Nat.zero_le ((k-2)*(k-1))]
  omega

lemma pile_cons (k : ℕ) (A : Multiset ℕ) :
    pile (k ::ₘ A) = slab k + pile A := by
  simp only [pile, Multiset.map_cons, Multiset.join_cons]

lemma many_add (x y c : ℕ) : many x c + many y c = many (x+y) c :=
  (Multiset.replicate_add _ _ _).symm

lemma many_inc (x c : ℕ) : many (x+1) c = c ::ₘ many x c :=
  Multiset.replicate_succ _ _

lemma many_mass (a c : ℕ) : (many a c).sum = a*c := by
  simp [many, Multiset.sum_replicate]


lemma pile_none : pile 0 = 0 := by simp [pile]

lemma pack_none : Packed 0 0 := by exact ⟨0, by simp, by simp⟩

/-- Fill small layers. There are m intact bins of capacity c plus two
partially filled bins of remaining capacities d and p. The latter is
either zero or the upper half of c. Splitting a payment at the midpoint
avoids having two small targets on the same layer. -/
lemma pack_layers (a : H1) (b : H2) (c : ℕ) (hc : 0 < c)
    (n : ℕ) (A : Multiset ℕ) (ha : A.card = n) (small : ∀ k ∈ A, 2*k ≤ c)
    (m d p : ℕ) (hd : d < c) (hp : p = 0 ∨ p = c-c/2)
    (total : (pile A).sum = d + p + m*c) :
    Packed (pile A) (d ::ₘ p ::ₘ many m c) := by
  induction n generalizing A m d p with
  | zero =>
    have : A = 0 := Multiset.card_eq_zero.mp ha
    subst A
    rw [pile_none, Multiset.sum_zero] at total
    have hm : m = 0 := (Nat.mul_eq_zero.mp (show m*c = 0 by omega)).resolve_right hc.ne'
    have hdz : d = 0 := by omega
    have hpz : p = 0 := by omega
    subst d; subst m; subst p
    simpa [many, pile_none] using packed_zero (packed_zero pack_none)
  | succ n ih =>
    have ne : A ≠ 0 := by intro e; rw [e,Multiset.card_zero] at ha; omega
    obtain ⟨k, hk, _⟩ := Multiset.exists_max_image (fun x => x) ne
    obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hk
    have ck := small k (Multiset.mem_cons_self _ _)
    have sm : ∀ j ∈ B, 2*j ≤ c := fun j h => small j (Multiset.mem_cons_of_mem h)
    rw [Multiset.card_cons] at ha
    have card : B.card = n := by omega
    rw [pile_cons, Multiset.sum_add] at total
    rw [pile_cons]
    have use := ih B card sm
    by_cases h : (slab k).sum ≤ d
    · have h' := use m (d-(slab k).sum) p (by omega) hp (by omega)
      have join := merge_one (packed_one (slab k)) h'
      rw [Nat.add_sub_of_le h,zero_add] at join
      exact join
    have pos : 0 < k := by
      by_contra! h0
      have : k = 0 := by omega
      rw [this,slab_mass] at h
      omega
    have hp' : p < c := by omega
    let q := ((slab k).sum-d)/c
    let r := ((slab k).sum-d)%c
    have lr : r < c := Nat.mod_lt _ hc
    have eq : (slab k).sum = d + q*c + r := by
      have e := Nat.mod_add_div ((slab k).sum-d) c
      rw [Nat.mul_comm c] at e
      change r + q*c = _ at e
      omega
    clear_value q r
    have leq : q ≤ m := by
      by_contra! z
      have e := Nat.mul_le_mul_right c z
      rw [Nat.succ_mul] at e
      omega
    by_cases ok : d = 0 ∨ k ≤ d ∨ r = 0 ∨ k ≤ r
    · have left := a k c q d r pos ck hd lr ok (by rw [← slab_mass]; exact eq)
      by_cases toP : r ≤ p
      · have rest := use (m-q) (p-r) 0 (by omega) (Or.inl rfl) (by
          have qe := Nat.mul_le_mul_right c leq
          rw [Nat.sub_mul]; omega)
        have z := merge_two left rest
        rw [Nat.add_sub_of_le toP, add_zero, many_add, Nat.add_sub_of_le leq,
          Multiset.cons_swap p d] at z
        exact z
      · have lt : q < m := by
          by_contra! hq
          have e := Nat.mul_le_mul_right c hq
          omega
        have rest := use (m-(q+1)) (c-r) p (by omega) hp (by
          have e := Nat.mul_le_mul_right c lt
          rw [Nat.sub_mul, Nat.succ_mul]
          rw [Nat.succ_mul] at e
          omega)
        have z := merge_one left rest
        rw [Nat.add_sub_of_le lr.le, Multiset.cons_add, Multiset.add_cons, many_add,
          show q + (m-(q+1)) = m-1 by omega, Multiset.cons_swap c d,
          Multiset.cons_swap c p, ← many_inc, Nat.sub_add_cancel (by omega : 1 ≤ m)] at z
        exact z
    have nzq : 0 < q := by
      have bound := slab_lb pos
      by_contra! hz
      have : q=0 := by omega
      rw [this,zero_mul] at eq
      omega
    obtain ⟨l, el⟩ := Nat.exists_eq_succ_of_ne_zero nzq.ne'
    rw [el] at eq leq
    have lmul := Nat.mul_le_mul_right c leq
    rw [Nat.succ_mul] at eq lmul
    by_cases emp : p = 0
    · subst p
      let t := c/2
      have tk : k ≤ t := by omega
      have kt : t+k ≤ c := by omega
      have left := b k c l d r t pos ck (by omega) (by omega) (by omega) (by omega)
        (Or.inl rfl) (by rw [←slab_mass,Nat.succ_mul]; omega)
      have ml : l+2 ≤ m := by
        by_contra! hh
        have e := Nat.mul_le_mul_right c (show m ≤ l+1 by omega)
        rw [Nat.succ_mul] at e
        omega
      have rest := use (m-(l+2)) (t-r) (c-t) (by omega) (Or.inr rfl) (by
        have e := Nat.mul_le_mul_right c ml
        rw [Nat.sub_mul,Nat.add_mul]
        rw [Nat.add_mul] at e
        omega)
      have z := merge_two left rest
      rw [show c-t+r+(t-r)=c by omega, show t+(c-t)=c by omega, Multiset.cons_add,
        many_add, Multiset.cons_swap c d, Multiset.cons_swap c d,
        ← many_inc, ← many_inc, show l+(m-(l+2))+1+1 = m by omega] at z
      rw [Multiset.cons_swap d 0]
      exact packed_zero z
    · have tp : p = c-c/2 := hp.resolve_left emp
      have left := b k c l d r p pos ck (by omega) (by omega) (by omega) (by omega)
        (Or.inr tp) (by rw [←slab_mass,Nat.succ_mul]; omega)
      have rest := use (m-(l+1)) (p-r) 0 (by omega) (Or.inl rfl) (by
        rw [Nat.sub_mul,Nat.succ_mul]; omega)
      have z := merge_two left rest
      rw [show c-p+r+(p-r)=c by omega, add_zero, Multiset.cons_add,
        many_add, Multiset.cons_swap c p, Multiset.cons_swap c d,
        ← many_inc, show l+(m-(l+1))+1 = m by omega, Multiset.cons_swap p d] at z
      exact z

lemma remove_zero {s V : Multiset ℕ} (a : Packed s (0 ::ₘ V)) (hz : 0 ∉ s) :
    Packed s V := by
  obtain ⟨x,l,rfl,hx,hl⟩ := unpack_head a
  have ex : x = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro v hv
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hv
    rw [Multiset.sum_cons] at hx
    have ev : v = 0 := by omega
    subst v
    exact hz (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
  rw [ex,zero_add]
  exact hl

lemma pile_pos (A : Multiset ℕ) : 0 ∉ pile A := by
  intro h
  obtain ⟨v,hv,h0⟩ := Multiset.mem_join.mp h
  obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hv
  obtain ⟨i, _, e⟩ := Multiset.mem_map.mp h0
  omega

lemma small_layers (a : H1) (b : H2) (c : ℕ) (hc : 0 < c)
    (A : Multiset ℕ) (small : ∀ k ∈ A, 2*k ≤ c)
    (m : ℕ) (total : (pile A).sum = m*c) : Packed (pile A) (many m c) := by
  have p := pack_layers a b c hc A.card A rfl small m 0 0 hc (Or.inl rfl) (by omega)
  exact remove_zero (remove_zero p (pile_pos _)) (pile_pos _)

lemma band (c j i : ℕ) (le : i ≤ j) (ce : i+j+1 = c) :
    ∃ (q t : ℕ) (x : Multiset ℕ), slab j = slab i + many t (c/2) + x ∧
      (t = 0 ∨ c = 2*(c/2)) ∧ Packed x (many q c) := by
  induction j generalizing i with
  | zero =>
    have : i = 0 := by omega
    exact ⟨0,0,0, by simp [many,this], Or.inl rfl, by simpa [many] using pack_none⟩
  | succ j ih =>
    by_cases h : i = j+1
    · exact ⟨0,0,0, by simp [many,h], Or.inl rfl, by simpa [many] using pack_none⟩
    by_cases eq : i = j
    · refine ⟨0,1,0, ?_, Or.inr (by omega), by simpa [many] using pack_none⟩
      rw [slab_add, eq, show c/2 = j+1 by omega, add_zero, many_inc 0]
      rw [Multiset.add_cons]
      simp [many]
    obtain ⟨q,t,x,ex,ht,px⟩ := ih (i+1) (by omega) (by omega)
    rw [slab_add] at ex
    refine ⟨q+1,t, (j+1) ::ₘ (i+1) ::ₘ x, ?_, ht, ?_⟩
    · rw [slab_add,ex]
      simp only [Multiset.cons_add, Multiset.add_cons]
    · rw [many_inc]
      have hsum : ((j+1) ::ₘ (i+1) ::ₘ (0 : Multiset ℕ)).sum = c := by
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero]
        omega
      simpa only [Multiset.cons_add,zero_add] using pack_cons hsum px

lemma peel_slab (c k : ℕ) (hc : 0 < c) (hk : k ≤ c) :
    ∃ (i q t : ℕ) (x : Multiset ℕ), 2*i < c ∧
      slab k = slab i + many t (c/2) + x ∧
      (t = 0 ∨ c = 2*(c/2)) ∧ Packed x (many q c) := by
  by_cases small : 2*k < c
  · exact ⟨k,0,0,0,small,by simp [many],Or.inl rfl, by simpa [many] using pack_none⟩
  by_cases eq : k = c
  · subst k
    obtain ⟨q,t,x,ex,ht,px⟩ := band c (c-1) 0 (by omega) (by omega)
    have e : slab c = c ::ₘ slab (c-1) := by
      simpa only [Nat.sub_add_cancel hc] using slab_add (c-1)
    refine ⟨0,q+1,t,c ::ₘ x, by omega, ?_, ht, ?_⟩
    · rw [e,ex,Multiset.add_cons]
    · rw [many_inc]
      have hsum : (c ::ₘ (0 : Multiset ℕ)).sum = c := by simp
      simpa only [Multiset.cons_add,zero_add] using pack_cons hsum px
  obtain ⟨q,t,x,ex,ht,px⟩ := band c k (c-k-1) (by omega) (by omega)
  exact ⟨c-k-1,q,t,x,by omega,ex,ht,px⟩

lemma peel_pile (c : ℕ) (hc : 0 < c) (A : Multiset ℕ) (hcA : ∀ k ∈ A, k ≤ c) :
    ∃ (B : Multiset ℕ) (q t : ℕ) (x : Multiset ℕ), (∀ i ∈ B, 2*i < c) ∧
      pile A = pile B + many t (c/2) + x ∧
      (t = 0 ∨ c = 2*(c/2)) ∧ Packed x (many q c) := by
  induction A using Multiset.induction_on with
  | empty =>
    exact ⟨0,0,0,0,by simp, by simp [many],Or.inl rfl, by simpa [many] using pack_none⟩
  | @cons k A ih =>
    obtain ⟨i,u,v,y,hi,ey,hv,py⟩ := peel_slab c k hc (hcA k (Multiset.mem_cons_self _ _))
    obtain ⟨B,q,t,x,hb,ex,ht,px⟩ := ih (fun j h => hcA j (Multiset.mem_cons_of_mem h))
    refine ⟨i ::ₘ B, u+q, v+t, y+x, ?_, ?_, by omega, ?_⟩
    · intro l hl
      rcases Multiset.mem_cons.mp hl with rfl | inB
      · exact hi
      · exact hb _ inB
    · rw [pile_cons,ey,ex,pile_cons,← many_add]
      ac_rfl
    · rw [← many_add]
      exact packed_add py px

lemma packed_mass {s V : Multiset ℕ} (a : Packed s V) : s.sum = V.sum := by
  obtain ⟨P,rfl,rfl⟩ := a
  exact Multiset.sum_join

lemma alone (n c : ℕ) : Packed (many n c) (many n c) := by
  induction n with
  | zero => simpa [many] using pack_none
  | succ n ih =>
    rw [many_inc]
    have h : (c ::ₘ (0 : Multiset ℕ)).sum = c := by simp
    simpa only [Multiset.cons_add,zero_add] using pack_cons h ih

lemma pair_all (h n : ℕ) (s : Multiset ℕ) (a : Packed s (many (n*2) h)) :
    Packed s (many n (2*h)) := by
  induction n generalizing s with
  | zero => simpa [many] using a
  | succ n ih =>
    rw [Nat.succ_mul, many_inc, many_inc] at a
    obtain ⟨u,t,rfl,hu,rest⟩ := unpack_head a
    obtain ⟨v,x,rfl,hv,last⟩ := unpack_head rest
    rw [← add_assoc, many_inc]
    exact pack_cons (by rw [Multiset.sum_add,hu,hv,two_mul]) (ih x last)

/-- Peel large entries by pairing complements. An unpaired midpoint
at even capacity leads to the same problem at half the capacity. -/
lemma pack_any (a : H1) (b : H2) (c : ℕ) (hc : 0 < c)
    (A : Multiset ℕ) (small : ∀ k ∈ A, k ≤ c)
    (m : ℕ) (total : (pile A).sum = m*c) : Packed (pile A) (many m c) := by
  induction c using Nat.strong_induction_on generalizing A m with
  | h c ih =>
    obtain ⟨B,q,t,x,hb,ex,ht,px⟩ := peel_pile c hc A small
    have mass := packed_mass px
    rw [many_mass] at mass
    rw [ex,Multiset.sum_add,Multiset.sum_add,many_mass,mass] at total
    have qm : q ≤ m := Nat.le_of_mul_le_mul_right (by omega : q*c ≤ m*c) hc
    let l := m-q
    have e : (pile B).sum + t*(c/2) = l*c := by
      change _ = (m-q)*c
      rw [Nat.sub_mul]; omega
    have main : Packed (pile B + many t (c/2)) (many l c) := by
      rcases ht with ht|ht
      · subst t
        have z : many 0 (c/2) = 0 := by simp [many]
        rw [z,add_zero]
        exact small_layers a b c hc B (fun i him => (hb i him).le) l (by omega)
      · have pos : 0 < c/2 := by omega
        have e' : (pile B).sum + t*(c/2) = l*2*(c/2) := by
          rw [e,mul_assoc,← ht]
        have e'' : (pile B).sum = (l*2-t)*(c/2) := by rw [Nat.sub_mul]; omega
        have tt : t ≤ l*2 := Nat.le_of_mul_le_mul_right (by omega : t*(c/2) ≤ l*2*(c/2)) pos
        have bp := ih (c/2) (by omega) pos B
          (fun i him => by have hi := hb i him; omega) (l*2-t) e''
        have z := packed_add bp (alone t (c/2))
        rw [many_add,Nat.sub_add_cancel tt] at z
        have r := pair_all (c/2) l _ z
        rw [← ht] at r
        exact r
    rw [ex]
    have z := packed_add main px
    rw [many_add, show l+q = m by exact Nat.sub_add_cancel qm] at z
    exact z

lemma pile_add (a b : Multiset ℕ) : pile (a+b) = pile a + pile b := by
  simp only [pile,Multiset.map_add,Multiset.join_add]

lemma const_layer (t k : ℕ) : pile (many t k) = ∑ i ∈ range k, many t (i+1) := by
  induction t with
  | zero => simp [many,pile]
  | succ t ih =>
    rw [many_inc,pile_cons,ih]
    have eq : slab k = ∑ i ∈ range k, many 1 (i+1) := by
      clear ih
      induction k with
      | zero => simp [slab]
      | succ k ih =>
        rw [slab_add,ih,sum_range_succ,many_inc 0,Multiset.add_cons]
        simp [many]
    rw [eq,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [many_add,Nat.add_comm 1]

lemma layers_of_counts (k : ℕ) (y : ℕ → ℕ) (hy : ∀ i < k, y (i+1) ≤ y i) :
    ∃ A : Multiset ℕ, (∀ j ∈ A, j ≤ k) ∧
      pile A = ∑ i ∈ range k, many (y (i+1)) (i+1) := by
  induction k generalizing y with
  | zero => exact ⟨0, by simp, by simp [pile_none]⟩
  | succ k ih =>
    let t := y (k+1)
    have hl : ∀ i ≤ k+1, t ≤ y i := by
      have g : ∀ j ≤ k+1, ∀ i ≤ j, y j ≤ y i := by
        intro j
        induction j with
        | zero =>
          intro _ i hi
          have : i = 0 := by omega
          subst i; exact le_rfl
        | succ j ih =>
          intro le i hi
          rcases Nat.eq_or_lt_of_le hi with rfl | lt
          · exact le_rfl
          exact (hy j le).trans (ih (by omega) i (by omega))
      exact g _ le_rfl
    obtain ⟨A,hA,eA⟩ := ih (fun i => y i-t)
      (fun i h => Nat.sub_le_sub_right (hy i (by omega)) t)
    refine ⟨A + many t (k+1), ?_, ?_⟩
    · intro j hj
      rcases Multiset.mem_add.mp hj with h|h
      · exact le_trans (hA _ h) (by omega)
      · exact (Multiset.mem_replicate.mp h).2.le
    rw [pile_add,eA,const_layer,sum_range_succ,sum_range_succ (fun i => many (y (i+1)) (i+1))]
    rw [← add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := hl (i+1) (by have := mem_range.mp hi; omega)
    rw [many_add,Nat.sub_add_cancel this]

lemma rows_of_packed (m c : ℕ) (s : Multiset ℕ) (a : Packed s (many m c)) :
    ∃ f : Fin m → Multiset ℕ, (∑ i, f i) = s ∧ ∀ i, (f i).sum = c := by
  induction m generalizing s with
  | zero =>
    obtain ⟨P,ep,em⟩ := a
    have z : P = 0 := Multiset.map_eq_zero.mp (by simpa [many] using em :
        P.map Multiset.sum = 0)
    subst P
    exact ⟨fun _ => 0, by simp [←ep], fun i => Fin.elim0 i⟩
  | succ m ih =>
    rw [many_inc] at a
    obtain ⟨x,l,rfl,hx,hl⟩ := unpack_head a
    obtain ⟨f,ef,hf⟩ := ih l hl
    refine ⟨Fin.cons x f, ?_, ?_⟩
    · simp [Fin.sum_univ_succ, ef]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hx
    · simpa only [Fin.cons_succ] using hf j

lemma weight_add {ι : Type} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hn ih => rw [sum_insert hn,Multiset.sum_add,ih,sum_insert hn]

def Dense (S : Multiset ℕ) : Prop :=
  ∀ x ∈ S, 2 < x → x-1 ∈ S ∨ x-2 ∈ S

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

lemma movable {m : ℕ} (hm : 0 < m) (s : Multiset ℕ) :
    ∃ B : Fin m → Multiset ℕ, (∑ i, B i) = s ∧
      ∀ i j x y, (x = 0 ∨ x ∈ B i) → y ∈ B j → x < y → y ≤ x+2 →
      (B j).sum ≤ (B i).sum + 2 := by
  classical
  let P := fun e : ℕ => ∃ B : Fin m → Multiset ℕ, (∑ i, B i) = s ∧
    ∑ i, (B i).sum ^ 2 = e
  have ex : ∃ e, P e := by
    let i : Fin m := ⟨0,hm⟩
    exact ⟨_, fun j => if j=i then s else 0, by simp, rfl⟩
  obtain ⟨B,eB,best⟩ := Nat.find_spec ex
  refine ⟨B,eB,?_⟩
  intro i j x y xi yj lt le
  by_cases ij : i = j
  · subst j; omega
  have piece : ∃ A L : Multiset ℕ, B i = A + L ∧ L.sum = x := by
    rcases xi with rfl|xi
    · exact ⟨B i,0,by simp,by simp⟩
    obtain ⟨A,hA⟩ := Multiset.exists_cons_of_mem xi
    exact ⟨A,x ::ₘ 0, by rw [hA,Multiset.add_cons,add_zero],by simp⟩
  obtain ⟨A,L,hA,eL⟩ := piece
  obtain ⟨C,hC⟩ := Multiset.exists_cons_of_mem yj
  let G := fun k => if k = i then y ::ₘ A else if k = j then L + C else B k
  have gi : G i = y ::ₘ A := by simp [G]
  have gj : G j = L + C := by simp [G, Ne.symm ij]
  have off : ∀ k, k ≠ i → k ≠ j → G k = B k := by
    intro k ki kj
    simp [G,ki,kj]
  have cover : (∑ k, G k) = s := by
    have delta := change_two B G id i j ij off
    have swap : G i + G j = B i + B j := by
      rw [gi, gj, hA, hC,Multiset.cons_add,Multiset.add_cons,add_assoc]
    simp only [id_eq, add_assoc, swap, add_left_inj] at delta
    exact delta.trans eB
  have low : (∑ k, (B k).sum ^ 2) ≤ ∑ k, (G k).sum ^ 2 := by
    rw [best]
    exact Nat.find_min' ex ⟨G,cover,rfl⟩
  have step := change_two B G (fun M => M.sum ^ 2) i j ij off
  have edits : (G i).sum ^ 2 + (G j).sum ^ 2 ≥ (B i).sum ^ 2 + (B j).sum ^ 2 := by
    omega
  rw [gi,gj,hA,hC] at edits
  rw [hA,hC]
  simp only [Multiset.sum_cons, Multiset.sum_add, eL] at edits ⊢
  rcases (show y=x+1 ∨ y=x+2 by omega) with rfl|rfl <;> nlinarith

lemma dense_deal {m : ℕ} (hm : 0 < m) (s : Multiset ℕ) (gap : Dense s) (nz : 0 ∉ s) :
    ∃ B : Fin m → Multiset ℕ, (∑ i, B i) = s ∧
      ∀ i j t, (B i).sum < t → t ≤ (B j).sum →
        ∃ k, (B k).sum = t ∨ (B k).sum = t+1 := by
  classical
  obtain ⟨B,eB,good⟩ := movable hm s
  refine ⟨B,eB,?_⟩
  intro i j t hi hj
  by_contra! h
  have absent : ∀ x : ℕ, ∀ l, x ∈ B l → (B l).sum < t := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro l xl
      have g : (B l).sum ≤ t+1 := by
        by_cases small : x ≤ 2
        · have zero : x ≠ 0 := by
            intro eq
            subst x
            apply nz
            rw [←eB]
            exact Multiset.mem_sum.mpr ⟨l,mem_univ _,xl⟩
          have := good i l 0 x (Or.inl rfl) xl (by omega) small
          omega
        have mem : x ∈ s := by rw [←eB]; exact Multiset.mem_sum.mpr ⟨l,mem_univ _,xl⟩
        obtain ⟨z,hz,zx,xz⟩ : ∃ z ∈ s, z < x ∧ x ≤ z+2 := by
          rcases gap x mem (by omega) with h1|h2
          · exact ⟨x-1,h1,by omega,by omega⟩
          · exact ⟨x-2,h2,by omega,by omega⟩
        rw [←eB] at hz
        obtain ⟨k,_,zk⟩ := Multiset.mem_sum.mp hz
        have lo := ih z zx k zk
        have := good k l z x (Or.inr zk) xl zx xz
        omega
      have := h l
      omega
  have none : B j = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    exact (Nat.not_lt.mpr hj) (absent x j hx)
  rw [none, Multiset.sum_zero] at hj
  omega

/- Reserve the top 2q labels for the q equal targets. Each consecutive
run of q labels contributes a permutation plus a constant. To finish,
it is enough that the q partial packet sums have gaps at most two. -/
def Tags (q : ℕ) (s : Multiset ℕ) : Prop :=
  ∃ B : Fin q → Multiset ℕ, (∑ i, B i) = s ∧
    ∀ i j t, (B i).sum < t → t ≤ (B j).sum →
      ∃ k, (B k).sum = t ∨ (B k).sum = t+1

lemma tags_of_spread {q : ℕ} (f : Fin q → Multiset ℕ)
    (h : ∀ i j, (f j).sum ≤ (f i).sum + 2) : Tags q (∑ i, f i) := by
  refine ⟨f,rfl,?_⟩
  intro i j t hi hj
  have := h i j
  exact ⟨j,by omega⟩

lemma tags2 (a b : Multiset ℕ) (hab : a.sum ≤ b.sum+2 ∧ b.sum ≤ a.sum+2) :
    Tags 2 (a+b) := by
  let f : Fin 2 → Multiset ℕ := fun i => if i.val=0 then a else b
  have z : (∑ i, f i) = a+b := by simp [Fin.sum_univ_succ,f]
  rw [←z]
  apply tags_of_spread
  intro i j
  unfold f
  split <;> split <;> omega

lemma tags3 (a b d : Multiset ℕ)
    (h : a.sum ≤ b.sum+2 ∧ b.sum ≤ a.sum+2 ∧ a.sum ≤ d.sum+2 ∧ d.sum ≤ a.sum+2 ∧
      b.sum ≤ d.sum+2 ∧ d.sum ≤ b.sum+2) :
    Tags 3 (a+b+d) := by
  let f : Fin 3 → Multiset ℕ := fun i => if i.val=0 then a else if i.val=1 then b else d
  have z : (∑ i, f i) = a+b+d := by simp [Fin.sum_univ_succ,f,add_assoc]
  rw [←z]
  apply tags_of_spread
  intro i j
  unfold f
  split_ifs <;> omega

lemma packed_of_rows (m c : ℕ) (f : Fin m → Multiset ℕ)
    (h : ∀ i, (f i).sum = c) : Packed (∑ i, f i) (many m c) := by
  induction m with
  | zero => exact ⟨0,by simp,by simp [many]⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ, many_inc]
    exact pack_cons (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

lemma band_slab (l q : ℕ) :
    slab (l+q) = slab l + ∑ i : Fin q, ({l+1+i.val} : Multiset ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ({l+1+j} : Multiset ℕ)) q]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Nat.add_assoc, slab_add, ih, sum_range_succ, ← add_assoc,
      show l+1+q = l+q+1 by omega,add_comm _ ({l+q+1} : Multiset ℕ),Multiset.singleton_add]

lemma refill {q l c : ℕ} (hq : 2 ≤ q) (a s : Multiset ℕ) {U : Multiset ℕ}
    (pa : Packed a U) (hs : Tags q s) (split : slab l = a+s)
    (mass : (slab (l+q+q)).sum = a.sum + q*c) :
    Packed (slab (l+q+q)) (U + many q c) := by
  obtain ⟨B,hB,gap⟩ := hs
  let L : Fin q → Multiset ℕ := fun i => {l+1+i.val}
  let R : Fin q → Multiset ℕ := fun i => {l+q+1+i.val}
  have eq : slab (l+q+q) = a + (∑ i : Fin q, (B i + L i + R i)) := by
    rw [band_slab (l+q),band_slab l, split, sum_add_distrib, sum_add_distrib,hB]
    unfold L R
    ac_rfl
  let f := fun i => (B i).sum + (l+1) + (l+q+1)
  have gf : ∀ i j t, f i < t → t ≤ f j → ∃ k, f k = t ∨ f k = t+1 := by
    intro i j t lt le
    unfold f at *
    obtain ⟨k,hk⟩ := gap i j (t-(l+1)-(l+q+1)) (by omega) (by omega)
    exact ⟨k,by omega⟩
  have sm : (∑ i, (f i + i.val + i.val)) = c*q := by
    rw [eq,Multiset.sum_add,weight_add] at mass
    calc
      _ = ∑ i : Fin q, (B i + L i + R i).sum := by
        apply sum_congr rfl
        intro i _
        simp only [f,L,R,Multiset.sum_add,Multiset.sum_singleton]
        omega
      _ = c*q := by rw [Nat.mul_comm c]; omega
  obtain ⟨p,r,pr⟩ := BlockChips.balancedTwo _ _ hq f gf sm
  let g := fun i => B i + L (p i) + R (r i)
  have cover : (∑ i, (B i + L i + R i)) = ∑ i, g i := by
    unfold g
    simp only [sum_add_distrib,Equiv.sum_comp]
  rw [eq,cover]
  refine packed_add pa (packed_of_rows _ _ _ ?_)
  intro i
  have h := pr i
  unfold f at h
  simp only [g,L,R,Multiset.sum_add,Multiset.sum_singleton]
  omega

lemma feed {q l c : ℕ} (hq : 2 ≤ q) (u v s : Multiset ℕ)
    (hs : Tags q s) (split : slab l = u+v+s)
    (mass : (slab (l+q+q)).sum = u.sum + v.sum + q*c) :
    Packed (slab (l+q+q)) (v.sum ::ₘ u.sum ::ₘ many q c) := by
  have p := pack_cons (s:=u) rfl (packed_one v)
  have out := refill (c:=c) hq _ _ p hs split (by rwa [Multiset.sum_add])
  rw [Multiset.cons_add,Multiset.cons_add,zero_add,Multiset.cons_swap] at out
  exact out

lemma mem_slab {x k : ℕ} : x ∈ slab k ↔ 0 < x ∧ x ≤ k := by
  rw [slab,Multiset.mem_map]
  simp only [Multiset.mem_range]
  constructor
  · rintro ⟨j,hj,e⟩
    omega
  · intro h
    exact ⟨x-1, by omega, by omega⟩

lemma dense_rest {s : ℕ} (a : Multiset ℕ) (ha : a.Nodup)
    (hb : ∀ i ∈ a, 0 < i ∧ i ≤ s) (hc : ∀ i ∈ a, i+1 ∉ a) :
    ∃ z, slab s = a + z ∧ Dense z ∧ 0 ∉ z := by
  have le : a ≤ slab s := by
    rw [Multiset.le_iff_subset ha]
    intro i hi
    exact mem_slab.mpr (hb _ hi)
  have he : slab s = a + (slab s - a) := by rw [add_comm,Multiset.sub_add_cancel le]
  refine ⟨slab s - a,he,?_,?_⟩
  · intro i hi pos
    have mem : i ∈ slab s := Multiset.subset_of_le (Multiset.sub_le_self _ _) hi
    have hb' := mem_slab.mp mem
    have m1 : i-1 ∈ slab s := mem_slab.mpr (by omega)
    have m2 : i-2 ∈ slab s := mem_slab.mpr (by omega)
    rw [he, Multiset.mem_add] at m1 m2
    by_cases h : i-2 ∈ a
    · have h' := hc _ h
      rw [show i-2+1 = i-1 by omega] at h'
      exact Or.inl (m1.resolve_left h')
    exact Or.inr (m2.resolve_left h)
  · intro h
    have : 0 ∈ slab s := Multiset.subset_of_le (Multiset.sub_le_self _ _) h
    exact (Nat.lt_irrefl 0) (mem_slab.mp this).1

def Carve (q l a b : ℕ) : Prop :=
  ∃ u v s : Multiset ℕ, u.sum = a ∧ v.sum = b ∧ slab l = u+v+s ∧ Tags q s

lemma carve_pick {q l a b : ℕ} (hq : 0 < q) (u v : Multiset ℕ)
    (hu : u.sum = a) (hv : v.sum = b)
    (hn : (u+v).Nodup) (hb : ∀ i ∈ u+v, 0 < i ∧ i ≤ l)
    (hc : ∀ i ∈ u+v, i+1 ∉ u+v) : Carve q l a b := by
  obtain ⟨s,h,hs,nz⟩ := dense_rest _ hn hb hc
  exact ⟨u,v,s,hu,hv,h,dense_deal hq _ hs nz⟩

lemma carve_flip {q l a b : ℕ} (h : Carve q l a b) : Carve q l b a := by
  obtain ⟨u,v,s,h1,h2,h3,h4⟩ := h
  exact ⟨v,u,s,h2,h1,by rw [add_comm v u]; exact h3,h4⟩

lemma carve_top {q l a b : ℕ} (h : Carve q l a b) : Carve q (l+1) (l+1+a) b := by
  obtain ⟨u,v,s,h1,h2,h3,h4⟩ := h
  refine ⟨(l+1) ::ₘ u,v,s,by rw [Multiset.sum_cons,h1],h2,?_,h4⟩
  rw [slab_add,h3,Multiset.cons_add,Multiset.cons_add]

lemma carve_trivial {q l x y : ℕ} (hq : 0 < q)
    (hx : x ≤ l) (hy : y ≤ l)
    (h : x=0 ∨ y=0 ∨ x+2 ≤ y ∨ y+2 ≤ x) : Carve q l x y := by
  by_cases zx : x = 0
  · subst x
    by_cases zy : y = 0
    · subst y
      apply carve_pick hq 0 0 <;> simp
    apply carve_pick hq 0 (y ::ₘ 0) <;> simp; omega
  by_cases zy : y = 0
  · subst y
    apply carve_pick hq (x ::ₘ 0) 0 <;> simp; omega
  apply carve_pick hq (x ::ₘ 0) (y ::ₘ 0) <;>
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Multiset.cons_add, zero_add,
      Multiset.nodup_cons, Multiset.nodup_zero, Multiset.mem_cons, Multiset.notMem_zero,
      or_false, not_false_eq_true, and_true] <;>
    omega

lemma carve_triple {q l x y : ℕ} (hq : 0 < q)
    (a b : ℕ) (ha : 0 < a) (_hb : 0 < b) (hy : 0 < y)
    (la : a ≤ l) (lb : b ≤ l) (ly : y ≤ l) (ax : a+b = x)
    (ab : a+2 ≤ b) (ay : a+2 ≤ y ∨ y+2 ≤ a) (by' : b+2 ≤ y ∨ y+2 ≤ b) :
    Carve q l x y := by
  apply carve_pick hq (a ::ₘ b ::ₘ 0) (y ::ₘ 0) <;>
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Multiset.cons_add, zero_add,
      Multiset.nodup_cons, Multiset.nodup_zero, Multiset.mem_cons, Multiset.notMem_zero,
      or_false, not_false_eq_true, and_true] <;>
    omega

lemma carve_four {q s x y : ℕ} (hq : 0 < q)
    (hy : 4 ≤ y) (hx : x ≤ y+1) (len : 2*y+3 ≤ s+x) :
    Carve q (s+1) (s+1+x) y := by
  let z := s+x-y
  have large : y+3 ≤ z := by omega
  apply carve_pick hq ((y+1) ::ₘ z ::ₘ 0) (1 ::ₘ (y-1) ::ₘ 0) <;>
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Multiset.cons_add, zero_add,
      Multiset.nodup_cons, Multiset.nodup_zero, Multiset.mem_cons, Multiset.notMem_zero,
      or_false, not_false_eq_true, and_true] <;>
    omega

set_option maxHeartbeats 1200000 in
lemma carve_certificate {s x y q w : ℕ} (qs : 2 ≤ q) (lw : 2*q ≤ w+1)
    (bound : 8 ≤ q*w) (mass : s*(s+1)/2=x+y+q*w)
    (x1 : 0 < x) (y1 : 0 < y) (xs : x < s) (ys : y < s)
    (adj : x ≤ y+1) (adj' : y ≤ x+1)
    (h1 : ¬ (4 ≤ x ∧ y=x+1)) (h2 : ¬ (4 ≤ y ∧ x=y+1))
    (h3 : ¬ (6 ≤ x ∧ y=x)) (h4 : ¬ (2*y+5 ≤ s+x))
    (h5 : ¬ (4 ≤ y ∧ 2*y+3 ≤ s+x)) : Carve q (s+1) (s+1+x) y := by
  have sm : s ≤ 8 := by omega
  have qm : q ≤ 4 := by
    have e : s*(s+1) ≤ 72 := by nlinarith
    have qwb : q*w ≤ 36 := by omega
    by_contra! h
    have hw : w ≥ 9 := by omega
    nlinarith
  have cases : (s=4 ∧ x=1 ∧ y=1 ∧ q=2) ∨
      (s=5 ∧ x=1 ∧ y=2 ∧ q=2) ∨
      (s=5 ∧ x=2 ∧ y=3 ∧ q=2) ∨
      (s=5 ∧ x=3 ∧ y=2 ∧ q=2) ∨
      (s=5 ∧ x=3 ∧ y=4 ∧ q=2) ∨
      (s=5 ∧ x=4 ∧ y=3 ∧ q=2) ∨
      (s=6 ∧ x=1 ∧ y=2 ∧ q=2) ∨
      (s=6 ∧ x=1 ∧ y=2 ∧ q=3) ∨
      (s=6 ∧ x=2 ∧ y=3 ∧ q=2) ∨
      (s=6 ∧ x=3 ∧ y=3 ∧ q=3) ∨
      (s=6 ∧ x=3 ∧ y=4 ∧ q=2) ∨
      (s=6 ∧ x=4 ∧ y=3 ∧ q=2) ∨
      (s=7 ∧ x=3 ∧ y=3 ∧ q=2) ∨
      (s=7 ∧ x=3 ∧ y=4 ∧ q=3) ∨
      (s=7 ∧ x=5 ∧ y=5 ∧ q=2) ∨
      (s=7 ∧ x=5 ∧ y=5 ∧ q=3) := by
    have ss : s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 := by
      by_contra h
      have : s ≤ 3 := by omega
      have : s*(s+1) ≤ 12 := by nlinarith
      omega
    have qq : q=2 ∨ q=3 ∨ q=4 := by omega
    rcases ss with rfl|rfl|rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl <;>
      norm_num at mass ⊢ <;> omega
  rcases cases with ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨{2,4},{1},{3}+{5},by decide,by decide,by decide +kernel,
      tags2 {3} {5} (by decide)⟩
  · exact ⟨{3,4},{2},{5}+{1,6},by decide,by decide,by decide +kernel,
      tags2 {5} {1,6} (by decide)⟩
  · exact ⟨{3,5},{1,2},{4}+{6},by decide,by decide,by decide +kernel,
      tags2 {4} {6} (by decide)⟩
  · exact ⟨{1,3,5},{2},{4}+{6},by decide,by decide,by decide +kernel,
      tags2 {4} {6} (by decide)⟩
  · exact ⟨{1,2,6},{4},{3}+{5},by decide,by decide,by decide +kernel,
      tags2 {3} {5} (by decide)⟩
  · exact ⟨{4,6},{1,2},{3}+{5},by decide,by decide,by decide +kernel,
      tags2 {3} {5} (by decide)⟩
  · exact ⟨{3,5},{2},{1,7}+{4,6},by decide,by decide,by decide +kernel,
      tags2 {1,7} {4,6} (by decide)⟩
  · exact ⟨{1,3,4},{2},{6}+{5}+{7},by decide,by decide,by decide +kernel,
      tags3 {6} {5} {7} (by decide)⟩
  · exact ⟨{4,5},{1,2},{7}+{3,6},by decide,by decide,by decide +kernel,
      tags2 {7} {3,6} (by decide)⟩
  · exact ⟨{3,7},{1,2},{5}+{4}+{6},by decide,by decide,by decide +kernel,
      tags3 {5} {4} {6} (by decide)⟩
  · exact ⟨{4,6},{1,3},{2,5}+{7},by decide,by decide,by decide +kernel,
      tags2 {2,5} {7} (by decide)⟩
  · exact ⟨{5,6},{1,2},{3,4}+{7},by decide,by decide,by decide +kernel,
      tags2 {3,4} {7} (by decide)⟩
  · exact ⟨{5,6},{1,2},{3,7}+{4,8},by decide,by decide,by decide +kernel,
      tags2 {3,7} {4,8} (by decide)⟩
  · exact ⟨{2,4,5},{1,3},{7}+{6}+{8},by decide,by decide,by decide +kernel,
      tags3 {7} {6} {8} (by decide)⟩
  · exact ⟨{1,5,7},{2,3},{8}+{4,6},by decide,by decide,by decide +kernel,
      tags2 {8} {4,6} (by decide)⟩
  · exact ⟨{1,4,8},{2,3},{6}+{5}+{7},by decide,by decide,by decide +kernel,
      tags3 {6} {5} {7} (by decide)⟩

lemma carve_last {s x y q w : ℕ} (qs : 2 ≤ q) (lw : 2*q ≤ w+1)
    (bound : 8 ≤ q*w) (mass : s*(s+1)/2=x+y+q*w)
    (xs : x < s) (ys : y < s) : Carve q (s+1) (s+1+x) y := by
  have pos : 0 < q := by omega
  by_cases easy : x=0 ∨ y=0 ∨ x+2 ≤ y ∨ y+2 ≤ x
  · exact carve_top (carve_trivial pos xs.le ys.le easy)
  by_cases h1 : 4 ≤ x ∧ y=x+1
  · apply carve_top
    apply carve_triple pos 1 (x-1) <;> omega
  by_cases h2 : 4 ≤ y ∧ x=y+1
  · apply carve_top
    apply carve_flip
    apply carve_triple pos 1 (y-1) <;> omega
  by_cases h3 : 6 ≤ x ∧ y=x
  · apply carve_top
    apply carve_triple pos 2 (x-2) <;> omega
  by_cases h4 : 2*y+5 ≤ s+x
  · apply carve_triple pos (y+2) (s+x-y-1) <;> omega
  by_cases h5 : 4 ≤ y ∧ 2*y+3 ≤ s+x
  · apply carve_four pos <;> omega
  exact carve_certificate qs lw bound mass (by omega) (by omega) xs ys
    (by omega) (by omega) h1 h2 h3 h4 h5

lemma carve_wide {q w : ℕ} (hq : 2 ≤ q) (lw : 2*q ≤ w+1) (l a b : ℕ)
    (bound : 8 ≤ q*w ∨ a=0 ∨ b=0) (mass : (slab l).sum = a+b+q*w)
    (large : l ≤ a ∨ l ≤ b ∨ a=0 ∨ b=0) : Carve q l a b := by
  induction l generalizing a b with
  | zero =>
    rw [slab_mass] at mass
    have : 0 < q*w := Nat.mul_pos (by omega) (by omega)
    omega
  | succ l ih =>
    rw [slab_add,Multiset.sum_cons] at mass
    have strip : ∀ x y, l+1 ≤ x → (8 ≤ q*w ∨ x=0 ∨ y=0) →
        l+1 + (slab l).sum = x+y+q*w → Carve q (l+1) x y := by
      intro x y le big' e
      let z := x-(l+1)
      have ex : x=l+1+z := by omega
      have m : (slab l).sum=z+y+q*w := by omega
      rw [ex]
      by_cases cont : l ≤ z ∨ l ≤ y ∨ z=0 ∨ y=0
      · exact carve_top (ih z y (by omega) m cont)
      rw [slab_mass] at m
      exact carve_last hq lw (by omega) m (by omega) (by omega)
    by_cases ha : l+1 ≤ a
    · exact strip a b ha bound mass
    by_cases hb : l+1 ≤ b
    · exact carve_flip (strip b a hb (by omega) (by omega))
    exact carve_trivial (by omega) (by omega) (by omega) (by omega)

lemma regular {k c q d r : ℕ} (hq : 2 ≤ q) (ck : 2*k ≤ c)
    (lim : d = 0 ∨ k ≤ d ∨ r = 0 ∨ k ≤ r)
    (mass : k*(k+1)/2 = d+q*c+r) (hk : 0 < k)
    (big : 8 ≤ q*(c - (2*k-2*q+1)) ∨ d=0 ∨ r=0) :
    Packed (slab k) (r ::ₘ d ::ₘ many q c) := by
  have eq : k*(k+1) = 2*(d+q*c+r) := by
    have z := slab_mass k
    have eq' : 2 * (slab k).sum = k*(k+1) := by
      suffices hh : ∀ t : ℕ, 2 * (slab t).sum = t*(t+1) from hh k
      intro t
      induction t with
      | zero => simp [slab]
      | succ t ih => rw [slab_add, Multiset.sum_cons]; nlinarith
    omega
  have lt : 2*q ≤ k := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left q ck, Nat.mul_le_mul_left k (show k+1 ≤ 2*q by omega)]
  let l := k-2*q
  let w := c-(2*k-2*q+1)
  have kl : k=l+q+q := by omega
  have lc : c = w + (2*l+2*q+1) := by omega
  have sm : (slab l).sum = d+r+q*w := by
    rw [slab_mass]
    have a : l*(l+1) = 2*(d+r+q*w) := by
      rw [kl,lc] at eq
      nlinarith
    omega
  obtain ⟨u,v,s,hu,hv,he,hs⟩ :=
    carve_wide hq (by omega) l d r big sm (by omega)
  have hmass : (slab (l+q+q)).sum = u.sum+v.sum+q*c := by
    rw [← kl,slab_mass]; omega
  rw [kl,←hu,←hv]
  exact feed hq u v s hs he hmass

private def subsum (s : Multiset ℕ) (u : ℕ) : Prop :=
  ∃ x y : Multiset ℕ, s = x + y ∧ x.sum = u

private lemma subsum_skip {s : Multiset ℕ} {u : ℕ} (a : ℕ)
    (h : subsum s u) : subsum (a ::ₘ s) u := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  exact ⟨x, a ::ₘ y, by rw [Multiset.add_cons], rfl⟩

private lemma subsum_take {s : Multiset ℕ} {u a : ℕ}
    (hu : a ≤ u) (h : subsum s (u-a)) : subsum (a ::ₘ s) u := by
  obtain ⟨x, y, rfl, he⟩ := h
  exact ⟨a ::ₘ x, y, by rw [Multiset.cons_add], by rw [Multiset.sum_cons]; omega⟩

private lemma full_slab_subsum (k u : ℕ) (hu : u ≤ (slab k).sum) :
    subsum (slab k) u := by
  induction k generalizing u with
  | zero =>
    simp [slab] at hu
    exact ⟨0, 0, by simp [slab], by simp [hu]⟩
  | succ k ih =>
    rw [slab_add, Multiset.sum_cons] at hu
    rw [slab_add]
    by_cases h : u ≤ (slab k).sum
    · exact subsum_skip _ (ih _ h)
    have hl : k ≤ (slab k).sum := by
      rw [slab_mass]
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      cases k <;> nlinarith
    exact subsum_take (by omega) (ih _ (by omega))

private def pick (d : ℕ) : ℕ → ℕ → Bool
  | 0, s => s == 0
  | k+1, s => pick d k s || ((k+1 != d) && decide (k+1 ≤ s) && pick d k (s-(k+1)))

private lemma pick_sound {d k u : ℕ} (hp : pick d k u = true) :
    subsum ((slab k).erase d) u := by
  induction k generalizing u with
  | zero =>
    simp [pick] at hp
    exact ⟨0, 0, by simp [slab], by simp [hp]⟩
  | succ k ih =>
    simp only [pick, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
    rw [slab_add]
    by_cases hd : k+1 = d
    · subst d
      rw [Multiset.erase_cons_head]
      have hnot : k+1 ∉ slab k := by
        intro h
        obtain ⟨j,hj,hje⟩ := Multiset.mem_map.mp h
        rw [Multiset.mem_range] at hj
        omega
      rw [← Multiset.erase_of_notMem hnot]
      exact ih (hp.resolve_right (by simp))
    rw [Multiset.erase_cons_tail _ hd]
    rcases hp with h|⟨⟨_,h⟩,hp⟩
    · exact subsum_skip _ (ih h)
    · exact subsum_take h (ih hp)

private lemma pick_small : ∀ (k d : Fin 7) (u : Fin 22),
    d.val ≤ k.val → 3 ≤ u.val → u.val + d.val + 3 ≤ k.val * (k.val+1) / 2 →
    pick d k u = true := by
  decide +kernel

private lemma erase_slab_subsum (k d u : ℕ) (hd : d ≤ k) (hu : 3 ≤ u)
    (hv : u + d + 3 ≤ (slab k).sum) :
    subsum ((slab k).erase d) u := by
  induction k generalizing d u with
  | zero => simp [slab] at hv
  | succ k ih =>
    by_cases hk : k < 6
    · rw [slab_mass] at hv
      have h : (k+1)*(k+1+1) ≤ 42 := by nlinarith
      exact pick_sound (pick_small ⟨k+1,by omega⟩ ⟨d,by omega⟩ ⟨u,by omega⟩ hd hu hv)
    rw [slab_add, Multiset.sum_cons] at hv
    rw [slab_add]
    by_cases he : k+1 = d
    · subst d
      rw [Multiset.erase_cons_head]
      exact full_slab_subsum _ _ (by omega)
    rw [Multiset.erase_cons_tail _ he]
    by_cases hl : u+d+3 ≤ (slab k).sum
    · exact subsum_skip _ (ih _ _ (by omega) hu hl)
    have h : 2*k+6 ≤ (slab k).sum := by
      rw [slab_mass, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      nlinarith
    exact subsum_take (by omega) (ih _ _ (by omega) (by omega) (by omega))

/-- Two targets of arbitrary sizes with the required total. -/
lemma layer_two_zero {k c d r : ℕ} (tot : k*(k+1)/2 = d + r) :
    Packed (slab k) (r ::ₘ d ::ₘ many 0 c) := by
  rw [← slab_mass] at tot
  obtain ⟨x, y, he, hs⟩ := full_slab_subsum k r (by omega)
  rw [he, Multiset.sum_add] at tot
  have hy : y.sum = d := by omega
  exact ⟨x ::ₘ y ::ₘ 0, by simp [he], by simp [many, hs, hy]⟩

/-- A singleton and two targets of size at least three. -/
lemma layer_three_zero {k c d t b : ℕ} (hd : 0 < d) (hk : d ≤ k)
    (ht : 3 ≤ t) (hb : 3 ≤ b) (tot : k*(k+1)/2 = d + t + b) :
    Packed (slab k) (b ::ₘ t ::ₘ d ::ₘ many 0 c) := by
  rw [← slab_mass] at tot
  have hm : d ∈ slab k :=
    Multiset.mem_map.mpr ⟨d-1, Multiset.mem_range.mpr (by omega), by omega⟩
  obtain ⟨x, y, he, hs⟩ := erase_slab_subsum k d b hk hb (by omega)
  have hz : slab k = d ::ₘ (x+y) := by
    rw [← he, Multiset.cons_erase hm]
  rw [hz, Multiset.sum_cons, Multiset.sum_add] at tot
  have hy : y.sum = t := by omega
  refine ⟨x ::ₘ y ::ₘ ({d} : Multiset ℕ) ::ₘ 0, ?_, by simp [many, hs, hy]⟩
  rw [hz]
  simp only [Multiset.join_cons, Multiset.join_zero, add_zero]
  rw [← add_assoc, add_comm, Multiset.singleton_add]

lemma layer_split_zero {k c d r t : ℕ} (hc : 2*k ≤ c)
    (hd : 0 < d) (hd' : d < k) (hr : 0 < r)
    (ht : t = c/2 ∨ t = c-c/2) (tot : k*(k+1)/2 = d + c + r) :
    Packed (slab k) ((c-t+r) ::ₘ t ::ₘ d ::ₘ many 0 c) := by
  have hk : 3 ≤ k := by
    by_contra hn
    have : k*(k+1) ≤ 6 := by nlinarith
    omega
  exact layer_three_zero hd hd'.le (by omega) (by omega) (by omega)



lemma pack_bump {k d r : ℕ} {U : Multiset ℕ}
    (h : Packed (slab k) (r ::ₘ d ::ₘ U)) :
    Packed (slab (k+1)) (r ::ₘ (k+1+d) ::ₘ U) := by
  rw [Multiset.cons_swap] at h
  have aux := merge_one (packed_one ({k+1} : Multiset ℕ)) h
  rw [Multiset.sum_singleton,zero_add,Multiset.singleton_add] at aux
  rw [slab_add, Multiset.cons_swap]
  exact aux

lemma one_layer {k c d r : ℕ} (pos : 0 < k) (ck : 2*k ≤ c)
    (lim : d = 0 ∨ k ≤ d ∨ r = 0 ∨ k ≤ r)
    (mass : k*(k+1)/2 = d+c+r) :
    Packed (slab k) (r ::ₘ d ::ₘ many 1 c) := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    have hk : 3 ≤ k+1 := by
      by_contra! h
      have : (k+1)*(k+1+1) ≤ 3*(k+1) := by nlinarith
      omega
    rw [many_inc 0]
    by_cases hd : d=0
    · rw [hd,Multiset.cons_swap]
      exact packed_zero (layer_two_zero (by omega))
    by_cases hr : r=0
    · rw [hr]
      exact packed_zero (layer_two_zero (by omega))
    by_cases dsmall : d ≤ k+1 ∧ k+1 ≤ r
    · rw [Multiset.cons_swap d c]
      exact layer_three_zero (by omega) dsmall.1 (by omega) (by omega) (by omega)
    by_cases rsmall : r ≤ k+1 ∧ k+1 ≤ d
    · rw [Multiset.cons_swap r d,Multiset.cons_swap r c]
      exact layer_three_zero (by omega) rsmall.1 (by omega) (by omega) (by omega)
    have ht : (k+1)*(k+1+1)/2 = (k+1)+k*(k+1)/2 := by
      rw [← slab_mass,slab_add,Multiset.sum_cons,slab_mass]
    have e : d=k+1+(d-(k+1)) := by omega
    rw [e, ← many_inc]
    exact pack_bump (ih (d:=d-(k+1)) (by omega) (by omega) (by omega) (by omega))

private lemma complete_push {s : Multiset ℕ} (a : ℕ) (h : a ≤ s.sum+1)
    (full : ∀ u ≤ s.sum, subsum s u) :
    ∀ u ≤ (a ::ₘ s).sum, subsum (a ::ₘ s) u := by
  intro u hu
  rw [Multiset.sum_cons] at hu
  by_cases sm : u ≤ s.sum
  · exact subsum_skip _ (full u sm)
  exact subsum_take (by omega) (full _ (by omega))

private lemma two_holes (j : ℕ) (hj : 5 ≤ j) :
    ∃ U : Multiset ℕ, slab j = 3 ::ₘ 5 ::ₘ U ∧ j+2 ≤ U.sum ∧
    ∀ u ≤ U.sum, subsum U u := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨4 ::ₘ 2 ::ₘ 1 ::ₘ 0, by decide +kernel, by decide +kernel, ?_⟩
    apply complete_push _ (by decide +kernel)
    apply complete_push _ (by decide +kernel)
    apply complete_push _ (by decide +kernel)
    intro u hu
    simp at hu
    exact ⟨0,0,by simp,by simp [hu]⟩
  | succ j _ ih =>
    obtain ⟨U,he,hu,full⟩ := ih
    refine ⟨(j+1) ::ₘ U, ?_, by rw [Multiset.sum_cons]; omega,
      complete_push _ (by omega) full⟩
    rw [slab_add,he,Multiset.cons_swap (j+1) 3,Multiset.cons_swap (j+1) 5]

/-- At the lower boundary with two full rows, take the two triples
{3,k-3,k} and {5,k-4,k-1}. Every intermediate sum can still be taken
from the remaining labels, which start with 1,2,4. -/
lemma two_full {j c d r : ℕ} (hj : 5 ≤ j) (hc : c = 2*(j+5))
    (hm : (j+5)*(j+5+1)/2 = d+2*c+r) :
    Packed (slab (j+5)) (r ::ₘ d ::ₘ many 2 c) := by
  obtain ⟨U,he,hu,full⟩ := two_holes j hj
  let V := (j+3) ::ₘ U
  let X : Multiset ℕ := 3 ::ₘ (j+2) ::ₘ (j+5) ::ₘ 0
  let Y : Multiset ℕ := 5 ::ₘ (j+1) ::ₘ (j+4) ::ₘ 0
  have hx : X.sum = c := by simp only [X,Multiset.sum_cons, Multiset.sum_zero]; omega
  have hy : Y.sum = c := by simp only [Y,Multiset.sum_cons, Multiset.sum_zero]; omega
  have e : slab (j+5) = V + (X + Y) := by
    rw [slab_add,slab_add,slab_add,slab_add,slab_add,he]
    simp only [X,Y,V,← Multiset.singleton_add,add_zero]
    ac_rfl
  have tot : V.sum = d+r := by
    rw [← slab_mass,e,Multiset.sum_add,Multiset.sum_add,hx,hy] at hm
    omega
  obtain ⟨x,y,hxy,hs⟩ := complete_push (j+3) (by omega) full r (by change r ≤ V.sum; omega)
  change V = x+y at hxy
  rw [hxy,Multiset.sum_add] at tot
  rw [e,hxy,add_assoc,many_inc 1,many_inc 0]
  have pay : Packed Y (c ::ₘ many 0 c) := by
    simpa only [hy,many,Multiset.replicate_zero] using packed_one Y
  exact pack_cons hs (pack_cons (by omega) (pack_cons hx pay))

lemma layer_regular : H1 := by
  intro k c q d r hk ck _ _ lim mass
  by_cases z : q=0
  · subst q
    exact layer_two_zero (by simpa using mass)
  by_cases o : q=1
  · subst q
    exact one_layer hk ck lim (by simpa using mass)
  have hq : 2 ≤ q := by omega
  by_cases big : 8 ≤ q*(c - (2*k-2*q+1)) ∨ d=0 ∨ r=0
  · exact regular hq ck lim mass hk big
  have sm : 2*(d+q*c+r) ≤ k*(k+1) := by omega
  have lt : 2*q ≤ k := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left q ck, Nat.mul_le_mul_left k (show k+1 ≤ 2*q by omega)]
  have two : q=2 := by
    by_contra hn
    have := Nat.mul_le_mul (show 3 ≤ q by omega) (show 5 ≤ c-(2*k-2*q+1) by omega)
    omega
  subst q
  have hck : c = 2*k := by omega
  have ten : 10 ≤ k := by
    by_contra! lo
    have : k*(k+1) ≤ k*10 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨j,rfl⟩ : ∃ j, k=j+5 := ⟨k-5,by omega⟩
  exact two_full (by omega) hck mass

def TripleSplit (s x y z : ℕ) : Prop :=
  ∃ A B C S : Multiset ℕ, A.sum=x ∧ B.sum=y ∧ C.sum=z ∧
    slab s=A+B+C+S ∧ Dense S ∧ 0∉S

private lemma triSwap {s x y z : ℕ} (h : TripleSplit s x y z) : TripleSplit s y x z := by
  obtain ⟨A,B,C,S,a,b,c,e,p⟩ := h
  exact ⟨B,A,C,S,b,a,c,by rw [add_comm B A]; exact e,p⟩

private lemma triSwapLast {s x y z : ℕ} (h : TripleSplit s x y z) : TripleSplit s x z y := by
  obtain ⟨A,B,C,S,a,b,c,e,p⟩ := h
  exact ⟨A,C,B,S,a,c,b,by rw [add_right_comm A C B]; exact e,p⟩

private lemma triTop {s x y z : ℕ} (h : TripleSplit s x y z) :
    TripleSplit (s+1) (s+1+x) y z := by
  obtain ⟨A,B,C,S,a,b,c,e,p⟩ := h
  exact ⟨(s+1) ::ₘ A,B,C,S,by rw [Multiset.sum_cons,a],b,c,by
    simp only [slab_add,e,Multiset.cons_add],p⟩

private lemma triPick {s x y z : ℕ} (A B C : Multiset ℕ)
    (a : A.sum=x) (b : B.sum=y) (c : C.sum=z)
    (hn : (A+B+C).Nodup) (hb : ∀ i ∈ A+B+C, 0 < i ∧ i ≤ s)
    (hc : ∀ i ∈ A+B+C, i+1 ∉ A+B+C) : TripleSplit s x y z := by
  obtain ⟨S,h,hs,nz⟩ := dense_rest _ hn hb hc
  exact ⟨A,B,C,S,a,b,c,h,hs,nz⟩

private def Apart (a b : ℕ) : Prop := a+2 ≤ b ∨ b+2 ≤ a

private lemma apart_choice {n l x : ℕ} (hn : 2*l+8 ≤ n) :
    ∃ i, l ≤ i ∧ i ≤ l+3 ∧ Apart x i ∧ Apart x (n-i) := by
  unfold Apart
  by_cases h : x ≤ l+1 ∨ n ≤ x+l+1
  · exact ⟨l+3,by omega⟩
  exact ⟨l,by omega⟩

private def Far (a b : ℕ) : Prop := 12 ≤ a ∨ 12 ≤ b ∨ Apart a b

private lemma small_order (s x y z : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h1 : Far x y) (h2 : Far y z) (hz : z ≤ s) : TripleSplit s x y z := by
  unfold Far Apart at h1 h2
  by_cases h : x+2 ≤ y
  · by_cases g : y+2 ≤ z
    · refine triPick {x} {y} {z} ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Multiset.singleton_add,Multiset.cons_add] <;> omega
    obtain ⟨i,hi,hy,hix,hiy⟩ := apart_choice (n:=y) (l:=if y = 11 then 1 else 2) (x:=x)
      (by split <;> omega)
    unfold Apart at hix hiy
    split_ifs at hi hy <;>
      refine triPick {x} (i ::ₘ {y-i}) {z} ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Multiset.singleton_add,Multiset.cons_add] <;> omega
  by_cases g : y+2 ≤ z
  · refine triPick {x} (3 ::ₘ {y-3}) {z} ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Multiset.singleton_add,Multiset.cons_add] <;> omega
  refine triPick (4 ::ₘ {x-4}) (2 ::ₘ {y-2}) {z} ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Multiset.singleton_add,Multiset.cons_add] <;> omega



private lemma split_start (x : ℕ) (hx : 4 ≤ x) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ 2*i+2 ≤ x ∧ (i=1 → x ≤ 5) ∧ (i=2 → x ≤ 7) := by
  by_cases h : x ≤ 5
  · exact ⟨1,by omega⟩
  by_cases h' : x ≤ 7
  · exact ⟨2,by omega⟩
  exact ⟨3,by omega⟩

private lemma oneHighCore (s x y z : ℕ) (hs : 17 ≤ s)
    (hx : 0 < x) (hy : 0 < y) (hy' : y ≤ s) (hz : s < z)
    (hz' : z+8 ≤ s+s) (hxy : Far x y) (h : ¬ Far (z-s) x) :
    TripleSplit s x y z := by
  unfold Far Apart at hxy h
  by_cases hm : x ≤ 3
  · obtain ⟨i,hi,hu,h1,h2⟩ := apart_choice (n:=z) (l:=x+2) (x:=y) (by omega)
    unfold Apart at h1 h2
    refine triPick {x} {y} (i ::ₘ {z-i}) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Multiset.singleton_add,Multiset.cons_add] <;> omega
  obtain ⟨i,hi,hi',hix,h1,h2⟩ := split_start x (by omega)
  let p := max (z-s) (x+2-i)
  have he : z-s ≤ p ∧ x+2 ≤ p+i ∧ 2*p+8 ≤ z := by
    unfold p
    omega
  by_cases hne : x+2 ≤ y ∨ y+2 ≤ x
  · by_cases inside : p+2 ≤ y ∧ y+2 ≤ z-p
    · refine triPick (i ::ₘ {x-i}) {y} (p ::ₘ {z-p}) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [Multiset.singleton_add,Multiset.cons_add] <;> omega
    refine triPick {x} {y} ((p+3) ::ₘ {z-p-3}) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Multiset.singleton_add,Multiset.cons_add] <;> omega
  refine triPick {x} (4 ::ₘ {y-4}) ((p+3) ::ₘ {z-p-3}) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Multiset.singleton_add,Multiset.cons_add] <;> omega

private lemma twoHigh (s x y z : ℕ) (hs : 17 ≤ s)
    (hx : 0 < x) (hy : s < y) (hz : y ≤ z)
    (hf : ¬ Far (y-s) x) (hg : ¬ Far (z-s) x) : TripleSplit s x y z := by
  unfold Far Apart at hf hg
  by_cases hm : x ≤ 3
  · refine triPick {x} ((y-s+3) ::ₘ {s-3}) ((z-s+5) ::ₘ {s-5}) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Multiset.singleton_add,Multiset.cons_add] <;> omega
  obtain ⟨i,hi,hi',hix,h1,h2⟩ := split_start x (by omega)
  let j := x+2-i-(y-s)
  have he : x+2 ≤ y-s+j+i ∧ z+2*j+6 ≤ s+s := by
    unfold j
    omega
  refine triPick (i ::ₘ {x-i}) ((y-s+j) ::ₘ {s-j}) ((z-s+j+2) ::ₘ {s-j-2})
    ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Multiset.singleton_add,Multiset.cons_add] <;> omega


private lemma oneHigh (s x y z : ℕ) (hs : 17 ≤ s)
    (hx : 0 < x) (hy : 0 < y) (hy' : y ≤ s) (hz : s < z)
    (hxy : Far x y) (h : ¬ Far (z-s) x) (hw : x+y+z+121 ≤ (slab s).sum) :
    TripleSplit s x y z := by
  by_cases h0 : z+8 ≤ s+s
  · exact oneHighCore s x y z hs hx hy hy' hz h0 hxy h
  unfold Far Apart at hxy h
  rw [slab_mass] at hw
  have he : s=18 := by
    have hh : s=17 ∨ s=18 := by omega
    rcases hh with h17|h18
    · subst s; omega
    exact h18
  subst s
  refine triPick {x} {y} (13 ::ₘ {16}) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Multiset.singleton_add,Multiset.cons_add] <;> omega

private lemma far_swap {a b : ℕ} (h : Far a b) : Far b a := by
  unfold Far Apart at *
  omega

private def TripGood (s x y z : ℕ) : Prop :=
  0 < x → 0 < y → 0 < z → Far x y → Far y z → Far x z →
    x+y+z+121 ≤ (slab s).sum → TripleSplit s x y z

private lemma good_swap {s x y z : ℕ} (h : TripGood s x y z) : TripGood s y x z := by
  intro hy hx hz hyx hxz hyz hw
  exact triSwap (h hx hy hz (far_swap hyx) hyz hxz (by omega))

private lemma good_last {s x y z : ℕ} (h : TripGood s x y z) : TripGood s x z y := by
  intro hx hz hy hxz hzy hxy hw
  exact triSwapLast (h hx hy hz hxy (far_swap hzy) hxz (by omega))

private lemma good_ordered (s : ℕ)
    (ih : ∀ a b c, TripGood s a b c) (x y z : ℕ) (xy : x ≤ y) (yz : y ≤ z) :
    TripGood (s+1) x y z := by
  intro hx hy hz hxy hyz hxz hw
  by_cases h0 : z ≤ s+1
  · exact small_order _ _ _ _ hx xy yz hxy hyz h0
  have hm : 17 ≤ s+1 := by
    by_contra hn
    rw [slab_mass] at hw
    have : (s+1)*(s+1+1) ≤ 2*(s+1)+240 := by nlinarith
    omega
  by_cases fz : Far (z-(s+1)) x ∧ Far (z-(s+1)) y
  · rw [slab_add, Multiset.sum_cons] at hw
    have hi := ih (z-(s+1)) x y (by omega) hx hy fz.1 hxy fz.2 (by omega)
    have ht := triTop hi
    rw [show s+1+(z-(s+1)) = z by omega] at ht
    exact triSwapLast (triSwap ht)
  by_cases h1 : y ≤ s+1
  · by_cases fx : Far (z-(s+1)) x
    · exact triSwap (oneHigh _ _ _ _ hm hy hx (by omega) (by omega)
        (far_swap hxy) (fun h => fz ⟨fx,h⟩) (by omega))
    exact oneHigh _ _ _ _ hm hx hy h1 (by omega) hxy fx hw
  have fzz : Far (y-(s+1)) z := Or.inr (Or.inl (by omega))
  by_cases fy : Far (y-(s+1)) x
  · rw [slab_add, Multiset.sum_cons] at hw
    have hi := ih (y-(s+1)) x z (by omega) hx hz fy hxz fzz (by omega)
    have ht := triTop hi
    rw [show s+1+(y-(s+1)) = y by omega] at ht
    exact triSwap ht
  exact twoHigh _ _ _ _ hm hx (by omega) yz fy
    (fun h => fz ⟨h,Or.inr (Or.inl (by omega))⟩)

private lemma good_all (s x y z : ℕ) : TripGood s x y z := by
  induction s generalizing x y z with
  | zero =>
    intro _ _ _ _ _ _ hw
    simp [slab] at hw
  | succ s ih =>
    have ord := good_ordered s ih
    rcases (show (x ≤ y ∧ y ≤ z) ∨ (x ≤ z ∧ z ≤ y) ∨ (y ≤ x ∧ x ≤ z) ∨
        (y ≤ z ∧ z ≤ x) ∨ (z ≤ x ∧ x ≤ y) ∨ (z ≤ y ∧ y ≤ x) by omega)
      with h|h|h|h|h|h
    · exact ord _ _ _ h.1 h.2
    · exact good_last (ord _ _ _ h.1 h.2)
    · exact good_swap (ord _ _ _ h.1 h.2)
    · exact good_swap (good_last (ord _ _ _ h.1 h.2))
    · exact good_last (good_swap (ord _ _ _ h.1 h.2))
    · exact good_swap (good_last (good_swap (ord _ _ _ h.1 h.2)))

lemma triple_split (s x y z : ℕ) (hx : 0 < x) (hy : 12 ≤ y) (hz : 12 ≤ z)
    (hw : x+y+z+121 ≤ (slab s).sum) : TripleSplit s x y z :=
  good_all s x y z hx (by omega) (by omega) (Or.inr (Or.inl hy))
    (Or.inl hy) (Or.inr (Or.inl hz)) hw

/- The following finite certificate covers the small-remainder case.
For a fixed height k and q regular packets, assignment digits in base q+3
select one packet per label. Each code in a line records consecutive
assignments. The sum in base 4096 checks all the target weights at once.
All valid inputs are covered by the bounds below, and the proof recovers
the multisets themselves from the digits. -/
private def balanceCode (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => balanceCode m n (w / m) + (n+1)*4096^(w%m)

private def codeDigits : List ℕ → ℕ
  | [] => 0
  | a::b => a + 4096*codeDigits b

private def desired (q c d t r : ℕ) :=
  codeDigits (d :: t :: (c-t+r) :: List.replicate q c)

private def T (k : ℕ) := k*(k+1)/2
private def cMin (k q : ℕ) := max (2*k) ((T k-2*(k-1)+q)/(q+1))
private def cMax (k q : ℕ) := min ((T k-2)/(q+1)) (if q=1 then 120 else 2*k+(120/q+1-2*q))
private def D (k q c : ℕ) := T k - (q+1)*c
private def dMin (k q c : ℕ) := max 1 (D k q c + 1 - k)
private def dSpan (k q c : ℕ) := min k (D k q c) - dMin k q c

private def lineCheck (k q c t : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, w =>
    let d := dMin k q c + n
    (balanceCode (q+3) k w == desired q c d t (D k q c - d))
      && lineCheck k q c t n (w / (q+3)^k)

private def blockCheck (k q : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _+1, [] => false
  | n+1, a::b =>
    let c := cMin k q + n
    let l := dSpan k q c
    lineCheck k q c (c/2) l a &&
      (c%2 == 0 || lineCheck k q c (c-c/2) l (a / (q+3)^(k*l))) &&
      blockCheck k q n b

private lemma codeDigits_injective (L R : List ℕ)
    (hl : (L : Multiset ℕ).sum < 4096) (hr : (R : Multiset ℕ).sum < 4096)
    (hs : L.length = R.length) (hc : codeDigits L = codeDigits R) : L = R := by
  induction L generalizing R with
  | nil => cases R <;> simp_all
  | cons a S ih =>
    cases R with
    | nil => simp at hs
    | cons b T =>
      change (a ::ₘ (S : Multiset ℕ)).sum < 4096 at hl
      change (b ::ₘ (T : Multiset ℕ)).sum < 4096 at hr
      rw [Multiset.sum_cons] at hl hr
      rw [codeDigits,codeDigits] at hc
      have hab : a=b := by omega
      subst b
      exact congrArg (List.cons a) (ih T (by omega) (by omega)
        (by simpa using hs) (by omega))

private abbrev flattenRows (L : List (Multiset ℕ)) :=
  (L : Multiset (Multiset ℕ)).join

private lemma flat_cons (a : Multiset ℕ) (L : List (Multiset ℕ)) :
    flattenRows (a::L) = a + flattenRows L :=
  Multiset.join_cons a (L : Multiset (Multiset ℕ))

private lemma digit_insert (L : List (Multiset ℕ)) (i x : ℕ) (hi : i < L.length) :
    ∃ R : List (Multiset ℕ), R.length = L.length ∧
      flattenRows R = x ::ₘ flattenRows L ∧
      codeDigits (R.map Multiset.sum) = codeDigits (L.map Multiset.sum) + x*4096^i := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero =>
      refine ⟨(x ::ₘ a)::L, rfl, ?_, ?_⟩
      · rw [flat_cons, flat_cons, Multiset.cons_add]
      · simp only [List.map_cons, codeDigits, Multiset.sum_cons, pow_zero, mul_one]
        omega
    | succ i =>
      obtain ⟨R,hr,he,hc⟩ := ih i (by simpa using hi)
      refine ⟨a::R, by simp only [List.length_cons,hr], ?_, ?_⟩
      · rw [flat_cons, flat_cons, he, Multiset.add_cons]
      · rw [List.map_cons,List.map_cons,codeDigits,codeDigits,hc,pow_succ]
        ring

private lemma code_rows (m k w : ℕ) (hm : 0 < m) :
    ∃ R : List (Multiset ℕ), R.length = m ∧ flattenRows R = slab k ∧
      codeDigits (R.map Multiset.sum) = balanceCode m k w := by
  induction k generalizing w with
  | zero =>
    refine ⟨List.replicate m 0, by simp, ?_, ?_⟩
    · induction m with
      | zero => simp [flattenRows, slab]
      | succ m ih =>
        rw [List.replicate_succ, flat_cons,zero_add]
        cases m with
        | zero => simp [flattenRows,slab]
        | succ m => exact ih (by omega)
    · rw [balanceCode,List.map_replicate,Multiset.sum_zero]
      clear hm
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ,codeDigits,ih]
  | succ k ih =>
    obtain ⟨L,hL,hf,hc⟩ := ih (w/m)
    obtain ⟨R,hR,he,hr⟩ := digit_insert L (w%m) (k+1) (by rw [hL]; exact Nat.mod_lt _ hm)
    exact ⟨R, hR.trans hL, by rw [he,hf,slab_add], by rw [hr,hc,balanceCode]⟩

private lemma from_code {k q c d t r w : ℕ} (ht : t ≤ c)
    (hs : T k = d + (q+1)*c + r) (hk : k < 48)
    (h : balanceCode (q+3) k w = desired q c d t r) :
    Packed (slab k) ((c-t+r) ::ₘ t ::ₘ d ::ₘ many q c) := by
  obtain ⟨L,hl,hf,hc⟩ := code_rows (q+3) k w (by omega)
  let Y := d :: t :: (c-t+r) :: List.replicate q c
  have hmass : (slab k).sum < 4096 := by
    rw [slab_mass]
    have : k*(k+1) ≤ 47*48 := by nlinarith
    omega
  have target : (Y : Multiset ℕ) = d ::ₘ t ::ₘ (c-t+r) ::ₘ many q c := by
    change d ::ₘ t ::ₘ (c-t+r) ::ₘ (↑(List.replicate q c) : Multiset ℕ) = _
    rw [Multiset.coe_replicate]
  have eq : L.map Multiset.sum = Y := by
    apply codeDigits_injective
    · rw [← Multiset.map_coe,← Multiset.sum_join]
      change (flattenRows L).sum < 4096
      rw [hf]
      exact hmass
    · rw [target,Multiset.sum_cons,Multiset.sum_cons,Multiset.sum_cons]
      rw [slab_mass] at hmass
      unfold T at hs
      rw [Nat.add_mul,one_mul] at hs
      simp only [many,Multiset.sum_replicate,smul_eq_mul]
      omega
    · simp [Y,hl]
    · exact hc.trans h
  refine ⟨↑L,hf,?_⟩
  rw [Multiset.map_coe,eq,target]
  rw [Multiset.cons_swap d t, Multiset.cons_swap d (c-t+r), Multiset.cons_swap t (c-t+r)]


private lemma line_sound (k q c t n w d : ℕ)
    (lo : dMin k q c ≤ d) (hi : d < dMin k q c+n)
    (h : lineCheck k q c t n w = true) :
    ∃ b, balanceCode (q+3) k b = desired q c d t (D k q c - d) := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    rw [lineCheck] at h
    obtain ⟨hb, h'⟩ := Bool.and_eq_true_iff.mp h
    by_cases hd : d = dMin k q c + n
    · subst d
      exact ⟨w,eq_of_beq hb⟩
    exact ih _ (by omega) h'

private lemma block_sound (k q n c t : ℕ) (L : List ℕ)
    (lo : cMin k q ≤ c) (hi : c < cMin k q+n)
    (ht : t=c/2 ∨ t=c-c/2) (h : blockCheck k q n L = true) :
    ∃ w, lineCheck k q c t (dSpan k q c) w = true := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    cases L with
    | nil => simp [blockCheck] at h
    | cons a L =>
      rw [blockCheck] at h
      obtain ⟨hh,h'⟩ := Bool.and_eq_true_iff.mp h
      by_cases hc : c = cMin k q + n
      · subst c
        obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hh
        by_cases he : t=(cMin k q+n)/2
        · subst t
          exact ⟨a,h0⟩
        rcases Bool.or_eq_true_iff.mp h1 with hm|hr
        · have : (cMin k q+n)%2 = 0 := eq_of_beq hm
          omega
        have : t = cMin k q+n-(cMin k q+n)/2 := by omega
        subst t
        exact ⟨_,hr⟩
      exact ih L (by omega) h'

private lemma low_bound {k q c d r : ℕ} (hk : 0 < k) (hc : 2*k ≤ c)
    (hd : d < k) (hr : r < k) (tot : T k = d+(q+1)*c+r) : cMin k q ≤ c := by
  unfold cMin
  refine max_le hc ?_
  rw [Nat.div_le_iff_le_mul (by omega : 0 < q+1), Nat.mul_comm c (q+1)]
  omega

private lemma high_bound {k q c d r : ℕ} (hc : 2*k ≤ c)
    (hd : 0 < d) (hr : 0 < r) (tot : T k = d+(q+1)*c+r) (hq : 0 < q)
    (hw : (if q=1 then c else q*(c-2*k+2*q-1)) ≤ 120) :
    c ≤ cMax k q := by
  unfold cMax
  refine le_min ?_ ?_
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < q+1), Nat.mul_comm c (q+1)]
    omega
  split_ifs at hw ⊢
  · exact hw
  have hh : c-2*k+2*q-1 ≤ 120/q := by
    rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm]
    exact hw
  omega

private lemma size_bound {k q c d r : ℕ} (hc : 2*k ≤ c)
    (hd : d < k) (hr : r < k) (tot : T k = d+(q+1)*c+r) (hq : 0 < q)
    (hw : (if q=1 then c else q*(c-2*k+2*q-1)) ≤ 120) :
    q ≤ 8 ∧ k < 48 := by
  have TK : k*(k+1) ≤ 2*(d+(q+1)*c+r)+1 := by unfold T at tot; omega
  split at hw
  · constructor
    · omega
    · by_contra hn
      nlinarith
  have h8 : q ≤ 8 := by
    by_contra hn
    have hu : 17 ≤ c-2*k+2*q-1 := by omega
    have h := Nat.mul_le_mul (show 9 ≤ q by omega) hu
    omega
  refine ⟨h8,?_⟩
  have h1 : q*(c-2*k) ≤ 120 :=
    (Nat.mul_le_mul_left q (show c-2*k ≤ c-2*k+2*q-1 by omega)).trans hw
  have h2 : c-2*k ≤ 60 := by
    have := Nat.mul_le_mul_right (c-2*k) (show 2 ≤ q by omega)
    omega
  have h3 : q*c ≤ 16*k+120 := by
    nlinarith [Nat.sub_add_cancel hc]
  by_contra hn
  have h4 : c ≤ 2*k+60 := by omega
  nlinarith


private lemma byWitness {k c q d r t : ℕ} (hk : 0 < k) (hc : 2*k ≤ c)
    (hd : 0 < d) (hd' : d < k) (hr : 0 < r) (hr' : r < k)
    (ht : t=c/2 ∨ t=c-c/2) (tot : k*(k+1)/2=d+(q+1)*c+r)
    (hq : 0 < q) (hw : (if q=1 then c else q*(c-2*k+2*q-1)) ≤ 120)
    (checked : ∀ (i : Fin 48), 0 < i.val → ∀ j : ℕ, 0 < j → j ≤ 8 →
      ∃ L, blockCheck i j (cMax i j+1-cMin i j) L = true) :
    Packed (slab k) ((c-t+r) ::ₘ t ::ₘ d ::ₘ many q c) := by
  obtain ⟨h8,h48⟩ := size_bound hc hd' hr' tot hq hw
  obtain ⟨L,hL⟩ := checked ⟨k,h48⟩ hk q hq h8
  have lo : cMin k q ≤ c := low_bound hk hc hd' hr' tot
  have hi : c ≤ cMax k q := high_bound hc hd hr tot hq hw
  obtain ⟨w,hw'⟩ := block_sound k q (cMax k q+1-cMin k q) c t L lo (by omega) ht hL
  have he : D k q c = d+r := by unfold D T; omega
  have d0 : dMin k q c ≤ d := by unfold dMin; omega
  have d1 : d < dMin k q c + dSpan k q c := by unfold dSpan; omega
  obtain ⟨b,hb⟩ := line_sound k q c t _ w d d0 d1 hw'
  rw [show D k q c - d = r by omega] at hb
  exact from_code (by omega) tot h48 hb

private def proofRows1 : ℕ → List ℕ
  | 8 => [0x1be71bdb,0x1edb4ee772b7]
  | 9 => [0x3e5ef369f3d9ee277b,0x176ef367b52f6e93db,0x27b6e1edb53b6f72e7a736c6ce72d6ee35bbf16efd27bf61efe53b,0x1be6e1f6b93e6e72db9e36c78db1bc6c9f4b]
  | 10 => [0x2f96f8f96f,0x2f97b8f97bb396fd4e9f2f67b8f67be277bd4e6f,0x3b67b49b7bb367bd4e7b6937bbe46f,0x3e67bcb67be367bbc67b7d27bbe47b3e47bcd89f3da7b89e7ba1e7b64e7bbd27bbd87b3d87b89c7b,0xcda7ba35bbec5bbed27bed87bcd27bcd87bce53b,0xa4f9ba72db272db278db878db538dba4f6bf627bf687b8d1bb2d93bf427b,0x1b39b1e8db1bb1b9c2db]
  | 11 => [0x6e76f,0x1e9dbd2ed6f937a7c6de6f4e9dbe4de6f,0x6de7b4e9ded8f66f789dbde876f,0x1e79ed2f67b63d9ede277bb539bf6936fca1e7c76e7b4e79ee8f67b6c79ece277b9dc9bf2876f,0xbb67b8ed9edc9e7b7879ecb367b9dc9ef2877b2f91be3e46f,0x8f99ef46e7bb8d9ef64e7b6f49ee3c67b2f91ee3e47bb391be3e5bbe279efa1e7bd639ef21e7b2f49ecbd87b8f61ef89c7b,0x353a7b6939ef5b27b3b49ed84e7b49b1eecd87b,0xbe49ecf927bcb49ef2d87be361eef91bb3d89ee2727ba1c9ee8787b,0x33627bcda1ef3993b,0x53a36e8d4eb]
  | 12 => [0x36e76f,0x167b6fc6e76fa17b9f379b6fc6db6fa17b6f,0x379e6fc79b6f52db6fa4db6fdb276f,0x379e7bc79b7b52de6fdca76fa71b6f1b276f274b9f376e7b867e7bd39b7b98de6fde1b6f1b1b6f274b6f,0x1ade7bc76e7bd39e7b98de7bde1b7b1b1e6f4e276f1e936f6c276f,0x1b9e7b876e7b939e7bdc9e7bde1e7b1b1e7b4e277b27726f72876f4bb46f93789f1b9dbb4b9e7b639e7bdc6e7b6b1e7bde4e7b1b4e7b1e637b6c1e6f4e9c6f93786f,0x937a7b6c9e7b6e1e7b4c9e7b1e4e7b1b727b6c1e7b4e9c7b63d86f,0x7a1e7bb58e7b358e7b721e7b4bd27b4bd87b63d87b7a1dbb7a4e7bb09e7bb21e7b4e727ba3d27ba3d87b,0xca1e7b2ed27b8ed27b72727b72787b,0x8f927bd1b27bb8d27b8f91bbe2727be8727b,0xd4e27b]
  | 13 => [0x2b76dbf36e76f,0x2e76dbe39db6ff1b9dbee17b9f2db6dbe36db6ff1b6dbee17b6f,0x2de6dbe379b6fb1b6dbdd2db6fb936dbcd8e76f,0x2de6dee379e6fb1e6dbdd39b6fe936dbee71b6f36c9dbce74b9f27e79ee376b7be19f9bed39b6fe636dbf12db6f36c6dbce74b6f,0x36b79ee376e7be19f9eed39b7be6379bede1b6f3786dbf1b1b6fa436dbf1b936f,0x36e79ef1ade7bb1db9eed39e7be6379eede1b7b37879bf1e1b6f52c6dbe874b6f52e4dbe93639f36e76ef25ee7bd2b79ef62de7b9f279ee7e1e7bd0e6dee48de6fc792dbd4b4b6f52d8dbe93636f,0xa17b9ef639e7b18b79ef6b1e7bd0e79ee48de7bc792ded4b4e6fde06dbf72936f,0xdb279ef6e1e7b1ac79ef4c9e7bc7939ed4b4e7bde06ded4b786fdb276ef9d2e7b60e79ec6b4e7bc7639ef4e4e7b98d39ef72637b,0x274b9ec6e4e7b87639ee4e4e7bdc939ee63727b,0x6c279edb21e7b939c9ef72727b6c276ee712e7b639c9ef71b27b,0x93789edb2727b]
  | 14 => [0x2f9e76f8f9db9f2f9db6f8f9db6f,0x3b9db6fcaddb6fb39db6fd4ee76f,0x19edb6fcb9db6f91edb6fbc9db6f7d2e76fbe4db9f3e6db6fcb6db6fe36db6fbc6db6f7d2db6fbe4db6f,0x3e79b6fce6db6fa36db6fec6db6f972db6f978db6f2b4db6fcd8e76f,0x3e79b7bce6de6fa379b6ff86db6f6d2db6f8c6db6f2e4db6f8e4db6ff18e76fce74b9f3dade7b89f9b7ba1f9e6fec76b6ff92db6f2d2db6f2d8db6f8d8db6ff18db6fce74b6f,0x3db9e7b89f9e7ba1f9e7bec76b7bf92de6f2d39b6f398db6fb12db6f8db1b6ff1b1b6fb90db6ff1b936f,0xcdb9e7bf1ade7bec76e7bf92de7b2d39b7b398de6f2de1b6f8de1b6fb1b1b6f74b1b6fb874b6f74b936fcdb9dbbf25ee7bf4ade7ba739e7bf68de7b27c9b7b27e1e6fb439b6fe48db6fb1b4b6f74b4b6f74b636f,0xb85ee7bf639e7ba7c9e7b27c9e7b27e1e7bb439b7be48de6fb1e4b6f74e4b6fe934b6f,0x3639e7bc62de7b36b1e7bb439e7be48de7bb1e4b7b74e4e6fc1e4b6f3639dbbc91ee7b1ee1e7bd28de7b8dd8e7be19ce7bb4e4b7be634e6f,0x39d2e7bd839e7bc6b4e7bb1d8e7bb4e4e7be634e7b,0xc6e4e7b52b4e7be4e4e7bb724e7bc6e4dbba178e7bd8e4e7b18b4e7b,0xa4d8e7bdb24e7b]
  | 15 => [0x1be5be7c7a7e5ef,0x6f97b6f87d9edbdcad9f6f,0x1bdb6dbd2f9db6f63e76dbde27e76f7a35ee7c7b67b6f4ee5edbdcad7b6f6ce5edbde8d7b6f,0xd6edb6f4edb6dbf49bdb6f6cdb6dbed4edb6fda4f6dbf287e76f,0x1f6b6dbd3e6db6f72db6dbde36db6f6f1b6dbe7d2db6f6f936dbcbe4e76f8f936e7cbe6db6f8f9b6dbf46edb6fb8db6dbf64edb6f6f4b6dbe3c6db6f2f936dbe3e4db6f,0xbe6de6f8f9e6dbece6db6fe8db6dbf0b6db6f7b4b6dbf836db6f3b936dbf2b4db6fb3936dbf538e76f,0x2f9b79ee3e79b7bb39b79bfa379b6fbe1b6dbdf92db6f19cb6dbf8c6db6fcb936dbe478db6fbc936dbdf48e76f693c6e7c7d9ee7bcad9f9ef89f9b7bd4eb79bda4f9b6fbe4b6dbcf92db6fcb4b6dbf2d8db6fe3636dbef18db6f7d236dbda4f1b6f,0x23e76e7be27e79ef53ade7b693e6deef92de6f3e4e6dbf392db6fa34b6dbe8d8db6fec636dbef1b1b6f7d2c6dbef874b6f,0xd4ee79eda4f9e7bbe4b79ecf939b7bce4b79be8d39b6ff2636dbe8db1b6fec6c6dbe5cb1b6f839d2dbf53b9dbb693db9efa739e7b3d8b79ee2739b7bcda379be87c9b6fa1f86dbd93e1b6fec6d2dbe5cb4b6f,0x2f936e7b3d8e79ee2739e7bcda379ee87c9b7ba1f879bfb4c9b6ff86d2dbdb4b4b6f,0xcd8e79ee27c9e7ba1f279ee87e1e7bed326defe1b4e6f6d392dbf3639dbb89f1b9ed4bc9e7b52f879ee87e4e7bec762defe4b4e6f,0x339d2e7bf60e79efc6b4e7bec7639efe4b4e7b,0xf1b939edd2b4e7bf93939efc6e4dbbb85e39efd8e4e7b,0x2e4d8e7b]
  | 16 => [0x3dad7a7f3dad79bf,0x3dad79ef89f69def53a7e5bf,0x3e5ed9efcda7d9ef53a7e5efa4f6b5eff627da7f3db679ef89f679ef52f979efa4f979efa7369def,0x176ed9efcd9ed9ef52f6d9efa4f6d9eff627d9eff94be5ef2d4eb5ef,0x27b67b6f87b67b6f53b67b6fdcb97b6fa7367b6f1b397b6f1e8d7b6f27d29f6f1be46f9f2d6ed9ef8d6ed9eff16ed9eff49ed9eff61ed9eff94ed9ef2d4ed9ef3693d9ef7287e5ef,0x1be67b6f87da7b6f93e67b6f9cb67b6f9e367b6f1e367b6f1bc67b6f27d27b6f1be47b6f87d87b6f72b49f6f,0x1e9f9b6f4be6db6f63e6db6fb46edb6f346edb6fb64edb6f364edb6f1bd2db6f63c6db6f4be4db6f63e4db6f789ce76f7a347b9f1be5be6f87d9eb6f72b67b6f6ce67b6f7a367b6f6ec67b6f70b67b6f1ed27b6f78367b6f4ee47b6f72b47b6f6ce47b6f7a347b6f,0x1be5be7b87d9eb7b72b67e6f789f9b6fb53adb6fda4edb6fc52edb6f35b2db6f4ed2db6fd84edb6fd26cdb6f6cd8db6fb538db6fda4cdb6fca1ce76f,0x72b67e7b789f9b7bb53ade6fda4f9b6f6f92db6f1f62db6f4f92db6f72d2db6f72d8db6f78d8db6f6f18db6f9f48db6f6f90db6f72b67dbb6ce5be7b7a35eb7b9f4a7e6fca1f9b6f2f92db6f8f92db6fd1b2db6fb8d2db6fb8d8db6fd938db6f6f48db6f8f18db6f,0x7a35ee7b9f4a7e7bca1f9b7b2f92de6f8f939b6fb392db6fe8d2db6fe8d8db6fc2d8db6f7b48db6f6f4b1b6f,0xca1f9e7b2f92de7b8f939b7bb392de6fe8d39b6fbe12db6fbe18db6fc2db1b6f7b4b1b6fca1f9dbb1f61ee7bcad27e7be2739b7bd4e2de6f69339b6f7d28db6f693b1b6fc2db4b6f,0x8f936e7be2739e7bd4e2de7b69339b7b7d28de6f693e1b6fbe1b4b6f,0xd4e39e7b69339e7b7d28de7b693e1b7bbe1b4e6fd4e39dbb69336e7be9c39e7bd4eb4e7b693e4b7b,0x693c6e7bd4ee4e7b693e4e7b,0x7d2e4e7b7d2e4dbb]
  | 17 => [0x1f67a76ff2b676e7f1f679b6ff2b676dbf,0x1f679b7bf2b6779bfe27e5b6ffa35e9dbf,0x1f679e7bf2b6779efe27e5b7bf53ad79bf693da76ffa7396e7f2f979e7be3e5e79efb396de7bfa35e6def7d29de6ffa7396dbf,0x3b979e7bf2b5e79efb3979e7bfa35e79ef7d29de7bfa7396def3d8b5e6fe27369dbf,0x3b6d9e7bd26f679efb36d9e7bf53b679ef693d9e7bfa73979ef3d8b5e7be27369defce52f96fd4e8d7a7f3e679e7bf2d9e79efe3679e7bef19e79ef7d279e7bef91e79ef3e479e7bf362779ef52ce5b7bd4e8d79bf,0x3dad9e7be27b679efa1ed9e7bd93b679efbd2d9e7bef63679ef3d8d9e7be273679ef52ce5e7bd4e8d79efa1f4a77bd4e9ce5bf,0x3e5eb67bf369ed9efa35bb67bfb16ed9efed27b67bfb61ed9efcd27b67bf361ed9efce53b67be8d4ed9eff1a4f67bd4e9ce5efa4f62d7bfd89cda7f3dad7a7be27da79ef52f99e7be93e679efa72d9e7bc9cb679ef278d9e7be1e3679ef538d9e7bd4bc679efa1f49e7bd4be479efa4f91e7be9cd89def,0x3e5eb5ebf369f69ef53a7e67be93dad9eff627b67bfda1ed9ef8d1bb67bcb64ed9eff427b67bfc64ed9ef52f4b67bd4bd8d9efa4f6367bfd89cd9eff94b397bcb538b5ef,0x52f96f9be93e5eb6fa7369edbc6ce67b6f1e8d9edbc6ec67b6f9c2d9edbe1ed27b6f53b49edbf78c67b6fdcb91edbe9cd87b6f1b391edbc7a347b6f53a7e5bee93dad7aff627da7bfe52f99ef2d4eb67bcda4ed9efb14bb67be35b2d9eff16cb67bfd272d9eff49e367bfd878d9eff94e367bcb538d9ef,0xf627da7ec6ce5be6f1e8d7adbc9f4a7b6f1be49edbe1f627b6f93e49edbe72d27b6f9e349edbe78d87b6f1e361edbc6f187b6f,0x1e8d7adec9f4a7e6f7287e6dbd2f92db6f63e4b6dbed1b2db6f346cb6dbcd1b8db6fb64e36dbcd938db6f2d4eb5eecda4f69fb1be46f9be1f61eb6f72b49edbdb3927b6f7a349edbdbb127b6f6ec61edbdc2d87b6f,0x1be46f9ee1f61eb7b72b49f9bde2739b6fb538b6dbf6932db6fda4e36dbf14b8db6f,0x72b49f9ede2739b7bb538b79bf69339b6f6f90b6dbdbe48db6f72b49f6edb391be7b7a347adee7d227e6fca1ce6dbe3c68db6f,0x7a347b9ee7d227e7bca1ce6dee3c68de6f,0xca1ce79ee3c68de7bca1ce76ed3c94ee7b]
  | 18 => [0x1e9e76dbf4bb5b9dbf,0x1be5b6dbf4be676dbf63e5b9dbf789e76e7f1e9de6dbf4be5b6dbf63e5b6dbf789e76dbf,0x1e9de6def4be5b79bf63e5e6dbf6ce5b6dbfb53a76dbfda4db9dbf,0x1e9de79ef4be5b79ef63e5e6def6ce5b79bf7a35e6dbf9f4a76dbf6f91b9dbf2f9276e7f1b79e79ef4e9de79ef63d9b79ef789de6defb539b79bfda4de6dbf6f91b6dbf2f9276dbf,0x1e79e79ef4bd9e79ef63d9e79ef789de79efb539b79efda4de6def6f91b79bf1f61e6dbfcad276dbfb391b9dbf,0x35b9e79ef4ed9e79efd26de79ef6cd9e79efb539e79efda4de79ef6f91b79ef1f61e6defcad2779bfe27396dbfe8d1e9dbf7d2276e7f2ed9e79ef8ed9e79ef7279e79ef7879e79ef2cd9e79ef9dc9e79efca1de79ef2f91b79ef8f91e6defb391b79bfe8d1e6dbf7d2276dbf,0x2f99e79ef8f99e79efd1b9e79efb8d9e79efd939e79ef6f49e79ef8f19e79ef2f91e79ef8f91e79efb391b79efe8d1e6def7d22779bfe9c396dbfe8d789dbf,0x1f67a79efcad9e79efb399e79efe8d9e79efc2d9e79ef7b49e79efe0d9e79ef3b91e79efcad1e79efb391e79efe8d1e79ef7d22779efe9c396defd4eb479bf693d89dbfe9ce46e7f1f67a76efcad9db9efb396e79efd4e9e79ef6939e79efd6c9e79ef3b49e79ef6139e79ef49b1e79efb361e79efd4e1e79ef6931e79efbe14b79efe8d786def7d29c79bfe9ce46dbf,0x8f9da76efe27e5b9efe8d7a79ef7d29e79efbe49e79ef3e49e79efcb49e79efcb61e79efe361e79efbc61e79ef7d21e79efbe14e79efe8d7879ef7d29c79efe9ce46def3d8b479bf,0xd4eb5e9ef693da79efe9ce679ef3d8b679ef89cb679efa1cb679efa1e3679ef64e3679efbd23679efd4ed279ef693d279ef693d879efe9ce479ef3d8b479efd4eb5e6ef693da76efe9ce5b9ef3e47a79efcd89e79efcda1e79efce64e79efed09e79efec64e79efbc67279ef7d27279ef7d27879efbe47879ef3e47879ef,0xbe46f96ef3d8b5e9ef89cda79ef52ce679ef53a3679efa70b679efa1ed279ef64ed279efbd2d279efbd8d279efbd8d879ef3d8d879ef,0xcd89f69efce52f99efa353ad9eff1a4ed9efa35b2d9efec5b2d9efed272d9efed872d9efed878d9efcd278d9ef89cda77afce52f96ef53a35e9efa1f4a79ef52f9279efa4f9279efa72d279ef272d279ef278d279ef278d879ef,0xa353ad7aff1a4f69ef53a7399efa4f62d9eff6272d9eff6872d9ef8d1b2d9ef8d1b8d9ef,0x52f91be6fa4f91eb6fa73627b6f1b3927b6f1e8d27b6f1bb127b6f53a7396fba4f62d7aff627369eff94b399ef2d4e2d9ef36932d9ef,0xf627369fb1b391be6f1e8d1eb6f27d227b6f,0x1e8d1eb7b27d227e6f2d4e2d7bb3693369fb]
  | 19 => [0xdb9db9dbf,0x167b9db6ff1b9db9dbfa17b9db9fc59edb6dbfc6e76db6fe85ee76dbf,0xf66db6dbf89db6db6fd4b9db6dbfa4db9db6ff6c9db9dbf,0x3d9b79b6fe2779b6dbf53a76db6fe63b5b6dbfa71b9db6fc6c9db9dbf274b9db9fcde79b79bfc79b79b6fd4b79b6dbfdca76db6fe9c6db6dbf1b276db6fc9d2e76dbf,0xde79b79efc79b79b7bd4b79b79bfdca779b6fe9c79b6dbff94b6db6fc7a1db6dbf1e939db6fdb09db9dbf,0x379e79e7bf1e6de79ef52de6de7bf729de6defa71e6de6ffe52de6dbf2d4e6db6fcda4db6dbf72879db6fd2ed1b9dbf93789db9fcddb9e79ef867e79e7bf4e6de79ef98de6de7bf786de6def1b1e6de6fd389de6dbf27726db6fdca1db6dbf4bb46db6fe4de276dbf,0x6b79e79efc76e79e7bf4e79e79ef98de79e7bf786de79ef1b1e6de7bd389de6def27726de6fdca1de6dbf4be46db6fd8f91b6dbf789c9db6fde871b9dbf,0x1b9e79e7be1db9e79ef939e79e7bf7279e79efde1e79e7bc6c79e79ef4e2779e7bc9dc9b79ef728779b7bd2f91b79bf63e479b6fdb391b6dbfb5389db6ff6931b9dbfca1c9db9fc6e76e79ef4b9e79e7bd8e79e79efdc6e79e7bdac79e79efde4e79e7bc6d39e79ef1e6379e7bdb079b79ef4e9c79b7bd8f61b79bf789c79b6fed4e1b6dbfda4c6db6ff287276dbf,0x7a79db9ef4bb5b9e7be4de9e79ef6c9e79e7bdb879e79ef4c9e79e7bc7939e79ef1b7279e7bdb079e79ef4e9c79e7bd8f61b79ef789c79b7bed4e1b79bfda4c79b6fdbe41b6dbf9f4a4db6fdbe4639dbf,0x4be676e7bd8f96e79ef789e79e7bde879e79efb58e79e7bcd639e79ef721e79e7bd2f49e79ef4bd879e7bd8f61e79ef789c79e7bed4e1b79efda4c79b7bdbe41b79bf4f2539b6fe7d29c6dbf6f91b276fd2f99db6ef63e5b9dbbde279db9ef7a1db9e7bde939e79efb09e79e7bec879e79ef4e7279e7be8f49e79efa3d879e7bdb1e1e79ef389c79e7be7721b79efda4d39b7bdbe44b79bfda4de1b6fdbe46c6dbf,0x1b396e76efb53a76e7bf6936e79efca1e79e7bcbb49e79ef8ed279e7bdc9c9e79ef727879e7bde1e1e79ef2cd879e7be7721e79efda4d39e7bdbe44b79efda4de1b7bdbe46c79bf,0x9f4a76e7bdbe46e79ef2f9279e7be3e49e79efd1b279e7bee349e79efb8d879e7bf64e1e79ef6f4879e7be7d24e79ef6f9139e7bf6937879ef6f91b1e7be7d29db6ef6f91b9dbbcbe49db9ef8f91b9e7bf89c9e79efe87279e7bfa1e1e79efd63879e7bf64e4e79ef6f4939e7be3c64e79efca1dc9e7bf2877879ef,0x7d87a76efcad276e7bece46e79efd4e279e7bda4c9e79ef693879e7bf0b64e79ef7b4939e7bdbd27279ef8f19c9e7be3c67879ef,0xe27396e7bfa347a79ef7d2279e7bdf4a1e79efbe1939e7bf0b67279ef7b49c9e7bf8367279ef3b91c9e7bf89ce5b6efe8d1e9dbbdf489db9efbe14b9e7bdf4a4e79ef6939c9e7bf5b27279ef3b49c9e7bd84e7279ef,0x1a4cda76efe9c396e7bfa35e279ef7d29c9e7bef927279ef3e49c9e7bf2d27279ef,0xd4eb47a7bda4f6279efe9ce49e7bcf62d279ef89cb49e7bf53ad1e6ef693d89dbbfa7391b9ef3e4789e7bf3627279ef,0x2f91b396ef3d8b47a7be2736279ef,0xcd89cda7be2736277af]
  | 20 => [0x3db9db9dbf,0x2b76e76dbfcdb9db9dbff25ee76e7f2b76db6dbfcdb9db6dbff25ee76dbf,0x2e76db6dbf8e76db6dbff1b9db6dbfb85ee76dbff639db9dbf,0x3a76db6dbf4de6db6dbfb276db6dbf74b9db6dbfb936e76dbf3639db9dbfc91ee76e7f2de6db6dbf8de6db6dbfb1b6db6dbf74b6db6dbfb936db6dbf3639db6dbfc91ee76dbf,0x2de6de6dbf8de79b6dbfb1e6db6dbf74e6db6dbfe936db6dbfb9c6db6dbf36c9db6dbf39d2e76dbfd839db9dbf,0x2de6de6def8de79b79bfb1e6de6dbf74e79b6dbfc1e6db6dbfe9c6db6dbf8936db6dbfc6c9db6dbfa436e76dbfc6e4db9dbfa178e76e7f27e79b79ef8ddade6defe19f9b79bfb4e6de6dbfe6379b6dbfb786db6dbf3786db6dbfc6c6db6dbfa436db6dbfc6e4db6dbfa178e76dbf,0x27e79e79ef8ddade79efe19f9b79efb4e6de6defe6379b79bfb786de6dbf37879b6dbfc786db6dbf52c6db6dbfa1d2db6dbf52e4db6dbfa4d8e76dbfdb24db9dbf,0x36b79e79ef8ddb9e79efe19f9e79efb4e6de79efe6379b79efb786de6def37879b79bfc786de6dbf52c79b6dbfcd98db6dbf53a4db6dbfde21db6dbfa4db276dbfdb271b9dbfe74b276e7f397b9e79efc69f9e79efb17b9e79ef9ce79e79ef9f26de79ef9f879b79efd0e6de6def92379b79bfc792de6dbf52d39b6dbfde06db6dbfdca4db6dbfa4db1b6dbfdb271b6dbfe74b276dbf,0x36e76e79efc97b9e79efd2b79e79efd8b79e79ef9f279e79ef9f879e79efd0e6de79ef92379b79efc792de6def52d39b79bfde06de6dbf52de1b6dbfdca71b6dbfa71b1b6dbf1b271b6dbf274b276dbf1b931b9dbf,0x167b9db9efc6e76e79efa17b9e79efd8e79e79ef18b79e79efdac79e79efd0e79e79ef92379e79efc792de79ef52d39b79efde06de6def52de1b79bfdca71e6dbfa71e1b6dbff94b1b6dbf1e871b6dbf1e93276dbf2d634b9dbf1e93936e7f167b9db6efc6e76e76efa17b9db9efd8e76e79ef247b9e79ef7b879e79ef4a379e79ef37639e79ef86739e79efd392de79ef98d39b79efdc98de6def98de1b79bfde1b1e6dbf1b1e1b6dbf4e271b6dbf1e931b6dbf2d634b6dbf1e93936dbf,0x52e76e76efa4db9db9efdb276e79efe74b9e79ef60e79e79ef1ad39e79efc7639e79efd3939e79ef98d39e79efdc98de79ef98de1b79efde1b1e6def1b1e1b79bf4e271e6dbf27721b6dbf36934b6dbf3693636dbf,0xa71b9db9ef1b276e79ef274b9e79ef1b939e79ef87639e79ef93939e79efdc939e79ef98dc9e79ef98de1e79efde1b1e79ef1b1e1b79ef4e271e6def27721b79bf36934e6dbf1be44b6dbfa71b9db6ef1b276e76ef274b9db9ef1b936e79ef4b939e79ef63939e79efdc639e79ef7c9c9e79ef7c9e1e79ef7e1e1e79efde4b1e79ef1b4e1b79ef4e274e6def27724b79bf72874e6dbf,0x1e876e76ef1e939db9ef6c276e79ef9c4b9e79ef639c9e79efdc6c9e79ef6b1c9e79ef6b1e1e79efde4e1e79ef1b4e1e79ef4e274e79ef27724b79ef72874e6def,0x72879db9ef4bb46e79ef93789e79ef6c9c9e79ef6e1c9e79ef6e1e1e79ef4c9e1e79ef1e4e1e79ef4b364e79ef27724e79ef72874e79ef72879db6ef4bb46e76ef93789db9ef6c9c6e79ef9d2c9e79ef6e4c9e79ef6e4e1e79ef4c9e4e79ef1e4e4e79ef1b724e79ef6c1e4e79ef,0x63e46e76ef789c9db9ef7a1c6e79ef7a4c9e79ef7a4e1e79efb58e4e79ef358e4e79ef721e4e79ef4bd24e79ef,0xb5389db9efda4c6e79efca1c9e79efda4e4e79efc52e4e79ef35b24e79ef721e7279efb5389db6efda4c6e76efca1c9db9efda4d8e79efca1e4e79ef2ed24e79efb21e7279ef,0x6f906e76ef9f4a4db9ef6f918e79efca1e7279ef2ed27279ef,0x9f4a71b9ef6f91b279ef2f927279ef9f4a71b6ef6f91b276ef2f9271b9ef,0x1f61e276ef]
  | 21 => [0x1f67b9db6ff2b67db9dbf,0x2f9e76db6fe3e76e76dbfe27e76e76ffa35ee76e7f2f9db6db6fe3e76db6dbfe27e76db6ffa35ee76dbf,0x3b9db6db6ff2b76db6dbfb39db6db6ff53b9db6dbf693db9db6ffa739db9dbf,0x19edb6db6ff2e76db6dbf91edb6db6fef276db6dbf7d2e76db6fef936e76dbf3d8e76e76fe2736e76e7f3e6db6db6ff2db6db6dbfe36db6db6fef1b6db6dbf7d2db6db6fef936db6dbf3d8e76db6fe2736e76dbf,0x3e79b6db6ff39b6db6dbfa36db6db6ffb1b6db6dbf972db6db6fe5e36db6dbf2b4db6db6ff3639db6dbf89f1b9db6fd4bc9db9dbf,0x3e79b79b6ff39b79b6dbfa379b6db6ffe1b6db6dbf6d2db6db6fe31b6db6dbf2e4db6db6fe3936db6dbff18e76db6ff39d2e76dbff60e76e76ffc978e76e7f3dade6de6fe27e6de6dbfa1f9e6db6ffb1dadb6dbff92db6db6fcb4b6db6dbf2d8db6db6fe3636db6dbff18db6db6ff39d2db6dbff60e76db6ffc978e76dbf,0x3dade6de7be27e6de6defa1f9e6de6ffb1dade6dbff92de6db6fcb4e6db6dbf398db6db6fec4b6db6dbf8db1b6db6ffc6c6db6dbfb90db6db6ffc6e4db6dbfb85e39db6ffd8e4db9dbf,0x3dade79e7be27e6de79efa1f9e6de7bfb1dade6deff92de6de6fcb4e6de6dbf398de6db6fcb786db6dbf8de1b6db6fec6c6db6dbf74b1b6db6fee1d2db6dbf74b936db6fee4d8e76dbf363936e76ff2478e76e7f3e5ee79e7bf369f9e79ef52f9b79e7be93e79b79efa739b79b7bfda379b79bf27c9b79b6fc9f879b6dbfb439b6db6ff9236db6dbfb1b4b6db6fdd2d2db6dbf74b636db6fee4d8db6dbf363936db6ff2478e76dbf,0x3db9db9e7be27db9e79ef52f9e79e7be93e79e79efa739b79e7bfda379b79ef27c9b79b7bc9f879b79bfb439b79b6ff92379b6dbfb1e4b6db6fdd392db6dbfe934b6db6ffa4d8db6dbfb9c636db6fcdb24db6dbfc91ec9db6fc7b871b9dbf,0x2b76e76e7bf36e76e79eff25ee79e7bfd2b79e79efa739e79e7bfda379e79ef27c9b79e7bc9f879b79efb439b79b7bf92379b79bfb1e4b79b6fdd3939b6dbfc1e4b6db6ff0798db6dbfe9c636db6fee71b1b6dbf36c9c6db6fce74b276dbfd839c6e76ff25e3276e7f2b76e76dbbf36e76e76eff25ee76e7bfd2b76e79efa736e79e7bc6ce79e79ef1e8de79e7bc6f86de79ef93c9e6de7be3762de6defe19ce6de6fed392de6dbfe634e6db6fede12db6dbfb78636db6ff12db1b6dbf36c6c6db6fce74b1b6dbfd839c6db6ff25e3276dbf,0xf1b9db9dbbee17b9db9eff639db9e7be9f1b9e79ef1bc9e79e7bc6f879e79ef93c9e79e7be3762de79efe19ce6de7bed392de6defe634e6de6fede12de6dbfe63786db6fede1b1b6dbf3786c6db6ff1b1b1b6dbfa436c6db6ff1b931b6dbf,0xb936e76e7bcd8e76e79efc91ee79e7bc7b879e79efd28de79e7be37639e79efe19ce79e7bed392de79efe634e6de7bede12de6defe63786de6fede1b1e6dbf378786db6ff1e1b1b6dbf52c6c6db6fe874b1b6dbfb936e76dbbcd8e76e76efc91ee76e7bc7b876e79efe14ee79e7bf1a739e79efb178e79e7be73939e79ef9f24b79e7be7e139b79efdac6379b7be7e1e1b79bfd0e6c79b6fe48de1b6dbfc792c6db6fd4b1b4b6dbf,0x36c9db9dbbce74b9db9efd839db9e7bf25e39e79efd2b4e79e7bf62d39e79ef9f24e79e7be7e139e79efdac6379e7be7e1e1b79efd0e6c79b7be48de1b79bfc792c79b6fd4b1e4b6dbf,0xa436e76e7bf1b936e79efa178e79e7bf63939e79ef18b4e79e7bf6b139e79ef9f87279e7be7e1e1e79efd0e6c79e7be48de1b79efc792c79b7bd4b1e4b79bfa436e76dbbf1b936e76efa178e76e7bf63936e79ef2478e79e7bdee139e79ef6f87279e7bdbe1e1e79ef4f27879e7bcdd8b1e79ef923792de7bf1e4b4e6def,0x52e4db9dbbe93639db9efdb24db9e7bc91ec9e79ef7b87279e7bd28dc9e79ef4a37879e7bcdd8e1e79ef9237939e7bf1e4b4e79ef,0xa4db276e7bf6c9c6e79efe74b279e7bd839c9e79ef60e7879e7bc6b4e1e79efd327939e7bf1e4e4e79efa4db276dbbf6c9c6e76efe74b276e7bd839c6e79ef25e3279e7bd839e4e79ef1ad3939e7bf1d8e4e79ef,0x1b271b9dbbc9d2c9db9ef1b931b9e7bc9d2e4e79ef1b93939e7be1d8e4e79ef,0x1e93276e7bcb58d2e79ef1e93939e7bdb09e4e79ef1e93276dbbcb58d2e76ef1e93936e7bdb09d8e79ef,0x3693639dbbdca1e4db9ef]
  | 22 => [0x2f9b6db6dbf8f9b6db6dbfd1bb6db6dbfb8db6db6dbfd93b6db6dbf6f4b6db6dbf8f1b6db6dbf2f936db6dbf8f936db6dbfe2739db6dbfe8d1ee76dbf7d227db9dbf,0x2f9b79b6dbf8f9e6db6dbfb39b6db6dbfe8db6db6dbfc2db6db6dbf7b4b6db6dbfe0db6db6dbf3b936db6dbfcad36db6dbfb3936db6dbfd4e39db6dbf69336e76dbfe9c39db9dbfe8d78e76e7f1f67ade6dbfcad9f9b6dbfe27e6db6dbfd4eb6db6dbf693b6db6dbfd6cb6db6dbf3b4b6db6dbf613b6db6dbf49b36db6dbfb3636db6dbfd4e36db6dbf69336db6dbfe9c39db6dbfe8d78e76dbf,0x1f67ade6defcad9f9b79bfe27e6de6dbfd4eb79b6dbf693e6db6dbfbe4b6db6dbf3e4b6db6dbfcb4b6db6dbfcb636db6dbfe3636db6dbfbc636db6dbf7d236db6dbf693c6db6dbfd4ee4db6dbf693d8e76dbfe9ce4db9dbf,0x1f67ade79efcad9f9b79efe27e6de6defd4eb79b79bf693e6de6dbfbe4b79b6dbf3e4e6db6dbfce4b6db6dbfa34b6db6dbfa3636db6dbfec636db6dbfbc6c6db6dbf7d2c6db6dbfbe1d2db6dbf7d2e4db6dbfbe4d8e76dbf3d8e4db9dbf89cd8e76e7f2f9b5ee79ef8f9da7e79efb396f9b79efe8d7ade6def7d29f9b79bfe9ce6de6dbf3d8b79b6dbf89ce6db6dbfcda36db6dbf89ec6db6dbfed0b6db6dbf64ec6db6dbfbc6d2db6dbf7d2d2db6dbf7d2d8db6dbfbe4d8db6dbf3d8e4db6dbf89cd8e76dbf,0x1f67b9db9efcad9f6e79efb396f9e79efe8d7ade79ef7d29f9b79efe9ce6de6def3d8b79b79bf89ce6de6dbfcda379b6dbfa1f26db6dbfa1f86db6dbf64f86db6dbfec6d2db6dbf972d2db6dbf978d2db6dbf978d8db6dbf2b4d8db6dbfcd8e4db6dbf89f18e76dbf52f24db9dbf,0x8f9db9db9efe27e76e79efe8d7b9e79ef7d29f9e79efe9ce6de79ef3d8b79b79ef89ce6de6defcda379b79bfa1f26de6dbfa1f879b6dbfed326db6dbff86d2db6dbf6d2d2db6dbf8c6d2db6dbf8c6d8db6dbf2e4d8db6dbf8e4d8db6dbff18e4db6dbfce748e76dbf52f271b9dbf8f9db9db6efe27e76e76efe8d7b9db9ef7d29f6e79efbe46f9e79ef3e47ade79efcd89f9b79ef52ce6de6def53a379b79bf52f86de6dbfa1f939b6dbfec762db6dbff92d2db6dbf2d2d2db6dbf2d8d2db6dbf2d8d8db6dbf8d8d8db6dbff18d8db6dbfce748db6dbf52f271b6dbf,0xd4ee76e76ef693db9db9efe9ce76e79ef3e47b9e79efcd89f9e79ef52ce6de79ef53a379b79ef52f86de6defa1f939b79bfec762de6dbff92d39b6dbf2d392db6dbf398d2db6dbf398d8db6dbfb12d8db6dbf8db18db6dbff18db1b6dbfce74b1b6dbf,0xbe4db9db9ef3d8e76e79ef89cdb9e79ef52ce79e79ef53a379e79ef52f86de79efa1f939b79efec762de6deff92d39b79bf2d392de6dbf398d39b6dbf2de12db6dbf2de18db6dbfb12db1b6dbf8db1b1b6dbff1b1b1b6dbfbe4db9db6ef3d8e76e76ef89cdb9db9ef52ce76e79efa353b9e79eff1a4f9e79ef52f92de79efa4f939b79efa7392de6deff68d39b79bf27c92de6dbf27e139b6dbf36b18db6dbf27e1b1b6dbf87e1b1b6dbf53e1b1b6dbf,0xcd8e76e76ef89f1b9db9ef52f276e79efa1f4b9e79ef52f939e79efa4f939e79efa7392de79eff68d39b79ef27c92de6def27e139b79bf36b18de6dbf27e1e1b6dbfb439b1b6dbfe48db1b6dbf,0xce74b9db9eff60e76e79eff25e39e79eff4ad39e79efa73939e79eff68d39e79ef27c92de79ef27e139b79ef36b18de6def27e1e1b79bfb439b1e6dbfe48de1b6dbfce74b9db6eff60e76e76eff25e39db9eff4ad36e79efa73639e79ef1b3939e79ef1e8d39e79ef1be12de79ef93c939b79ef1be1b1e6def93c9e1b79bf8dd8b1e6dbf,0xf1b936e76efb85e39db9eff63936e79efa7c639e79ef1bc939e79ef1be139e79ef93c939e79ef1be1b1e79ef93c9e1b79ef8dd8b1e6def,0xb93639db9ef363936e79efc91e39e79ef1ee139e79ef1be1c9e79ef1be1e1e79ef93c9e1e79ef8dd8b1e79efb93639db6ef363936e76efc91e39db9ef1ee136e79ef27d2c9e79ef1be4c9e79ef1be4e1e79ef93c9e4e79ef,0x36c936e76efc91ec9db9ef1ee1c6e79efe14ec9e79efe14ee1e79efd28de4e79ef,0x39d2c9db9efd839c6e79efc978c9e79efd839e4e79ef39d2c9db6efd839c6e76efc978c9db9efd839d8e79ef,0xc6e4c6e76efa436e4db9ef]
  | 23 => [0x353b936e76ef693d8e76e7bfa73936e79ef3e478e79e7bf362739e79ef52ce4b79e7bd4e8d39b79ef52f84b79b7bd4e8de1b79bf,0xbe4d8e76e7bcf63936e79ef89cd8e79e7bd4b3939e79ef53a34e79e7bd4be12de79ef53a3786de7bef93639db6ef3d8e4db9dbbe273639db9ef52ce4db9e7be8d4e39e79eff1a4ce79e7be87d28de79ef,0x3363936e76ef89f18e76e7bd4bc936e79efa1f48e79e7bfc693c9e79ef,0xce748e76e7bd4bc9c6e79efa1f4b279e7bf39d239db6ef52f271b9dbbe87d2c9db9ef,0x3d839c6e76ef]
  | _ => []

private lemma check1 : ∀ k : Fin 48, 0 < k.val → blockCheck k 1 (cMax k 1+1-cMin k 1) (proofRows1 k) = true := by decide +kernel

private def proofRows2 : ℕ → List ℕ
  | 12 => [0x2249f8c1df8449c3540fcffef822,0x156587c7d0075de0fefb7462f8aab78fdbd]
  | 13 => [0x582935a0584c6b651222b15d9d39556718af64b04579a,0x3c7900e2825e98362de9df2b5a47e0c8b953e8a90820d,0x1f85512cbb0550f18284c204cf2d3d753a5b50d4b0e7493beb4210f28cd5af14c2d4c967dfbf51b9fa3795b66ffc0e2c11b9c08d066d0d71268a761a900eb0d8e1bcff8a,0xe999fd825f5e54ac40a35cee583c5095f5e1994095ff7666de0331eb608b37f68a8a49faf3b36dece787a61c26]
  | 14 => [0x39d9f7f226acde08,0x3c2395be67ce52ae71aacfe644d4e148a8a364a349b9ec635dddcae90711c5e7408144b0f023b858a,0x29b2eeb1789fe94df8c2140601a3f4a6f5c4a9970e8a216f67df9ad5265ca69b7,0x16b6eb3e3e9a33c0f86e16f56365d37c1ce229d1bb2194d258392c12077ff3786dfc4f643c802cdaf3e0d1cc3df46e237f42560297d6dc426d6fce59e909c0958b2109c25ae186fb0ae6b785e5e13e37aa113f70f180eac3a55,0x38511ca1b04aa19077f3ab1bb040c0278da70508f6de7a39fbceed893a7bf6acc24435432fca51e5c9f218f8d27f0066c1,0xdbfe9f770c0b96dfcfe2b3652480aca308fe3136f463fb125d903a5d95b654442170e2791342e765cce8d9f826b93882f49d3884fa36c9c13af1eb54c1ff64f84a90c543923411bf3a,0x19caa490367fa5bd2df41b6b2af1baa08166eb88f2073fa16]
  | 15 => [0xaf04fed3afbceaac6a8d1b8129cb426664,0x50965c5d08fb225b3fe08eb07bd6bdbfbc600031879,0x2a3c768dc03e0f2502b94b187d7b575fa326a03608329e57fd4f50ef362798e9ec90c689d564c4e6f87054fe5dac427e6e21913218106dc98259edd94f34f20e792837be6f4,0x12c188271dda77a56e1d9cedab2b5bfc1e479af619431d37fa998c38517a1705f5782cd6ca05a7cef39a518a253cda9c,0x1090bcc24c8f1afb7db8030d1f1a1342d480fb11cf296b86730be121d795f3831264882cb132e5381f6d196f0345cb59684ee0780cde290bf3ad21eb6417628b3478d6c70b0d41094c8416855f415137087e12e66cf19f53e177a6744d8a5cb863585e1aa9b431e5961fcecae3025a2ae69f800017b3aa62cdb4,0x4ce4c917f4bfca7e8cb600fdec9fe36569de9b542aede7aa7a4b35325f45fd718de8220ac264da0ca6dbe75b43b4facb,0xdcca1349d9ed289517a581b5c2c80e42b6dcf1939a8532da097402008754372d720576fd4f014935c1865ab7f27aa3a830ba09b82b4aebc93979e556ecb1242c7d4a9bc70ee,0x3abc713292635d78fffcf6ce620ab2ed8a1b0b870c9c,0x3ebb1b9fa5440064d5f3f127f8367ef2da6]
  | 16 => [0x19aa04b85c877228777147bb31cd,0x838a78fde4d8dae21b09aa61b3be8d93122954441c1c86c76945020f3e8dcaa5ffcafb0f03d38c0ba1a3cac6ac719332042a7f12435c841,0xe649ab08e93699d985fe26ee339cf77274d71ba0c56512ed80ed254007b2e9317b6fb45f7ef2e452b01,0x128adf8fe0c3576b9a7696d5f4edbd659173c20459bd4bcd079feddf747bbaf9b03ffe4bf41eeb396de7c45d746b0b43dfb581f3617109647da9aa52e84e2831d50732aba72dd91cb79410302d15988fb4d93fdf042d086c64dc578e844c0f7df0d992f698c2f4dc43f135003831ae9,0x2a2da51212fb8c85305b77cadc3a1f2d496af33d3b647519cae80246c3f0605264f2d3f8719a7db1d7766692e8d174c0948693bacd81c0286b0f042f8c4cfb996b512a38eaa,0x426c8224b989ce371141c347bc27d3d03e42569e2821446c120905f69f85d68f0a08283a3b92f86bad2f76e7e9fd46bdd81f19c3b880ca884f55d04fb33e83f4a455cb59b42f257765eaa2ad46776eed623c07ce087dc1f42ad05c4c33cbb8d97df66b30193d47a088ae503fcc44e2b,0x3f4d1c7ee0f7ddafb0b4e490fd1589ea0d8399b11a8846c946349e669d292426e1478a923f59c02a0caf,0x6475d4a66dc9785d3919babfd3c67ac1799a535605a8383d4afa83aee123cfe46b94381282537aef9f1bb60e76f22077488fa2e701111ec,0x60f3d00e9b5a70eadd1e76c7c4a7]
  | 17 => [0x92f5f75cf3bfaa98296,0x141332a8e9cc8a014d2b704d5035bd088dc017ae09f5218452272a5349809c02b88f63f75505066b91457e4895887ba36d4,0x195382d78556a6ce4464973dc2b2ee947bec4b1712e0b13fea243ceab2928edea0c7fdd6f1a698f,0x26e4bcf7478137e22121d4e935692fd2f5b85e3936860181082d001776db4f9e802cb4df38eaca161c782c3c7fa6df9195f307afa9ee258b3a0d67120078caf649ffe4663d5807697ab6b0e89f94990bf4d70e7bf3054dba80470d37e557c240c9e83a8c3a693948b12d947d0,0x43e54b9ddf3130ed555e4bc388f9a7d0996b2d3551acaa227159acf473f3bc754adecd0a1b8e940fbbae12a4df97b35d993645627681231643e907efa03707af82b946cdbe,0x79c03139e211ee01a4ed5acf5d46a77329089326d096f0c810d657d956692c3a7a6c46355d667af641cd8b1ad1d0109b9251be24421539af98a0a3c9e08f160b9b800458078052d9feb92203f7e11b21d539aaa15ea54a824ded9f8a2eeb7aed7d9572bda09a3baba4ab61aa0d2d59e7f1b9de7d338b2dd88df2583a6ade1d30539bb81dbeeea9f7c26e67c9bd4fed6244747235,0x2210425a86accaf51cabfef847f2e4048503bf69c049f778c23652c2fffa99867712954ce8e688bd9dcc1b67cedf448b851da525dd96d4993fc455d,0x67c94145a8996bee5f749590ad43eea774375aa6d835acc958b470f2677dedfe54486b0f12cc530cbc748113f17d547fe9b60e9b82f15861afe2d14fb527d11c3a11d04b9c86893f0d56c6120d15eb4aac97f3c138ff008b5,0x9c8f71a95973b632858c42aab349fa4cfe7e1d19e4eedcea640984a25f7,0x9a5556cdc00cc368568640697c3d47599931d7d4a9c86c71b768fa901aa]
  | 18 => [0x14ea934fe65cb7e415086,0x8d513ce562623e53f006735105c8ffad78f4809555b541ac7cf837d6ef67899f4c16445dc63cca6fe5159f2c28ef4e06dc435edd,0x99f8bef3d990e04a23748d09125ea219269d6b8bea78a6226db07080400519dca8a1c20849ce533944d,0x15004fb413bdcefd43bb0b014c281b9b3503ca3d44840504bbe3be2f94c22bf513573d0328a939366d167f5f3271d346f36574007b3337d6fd4bc3a87fdf2a62bff13c2d98254780caa05de4a7d632c11fac24fd7be01a26f735120f1009705d6e0f552965a2709041c8587f5f574f80301fab,0x682d305c411328743dbb78305f8e4052f69d8cbb01bca1cb82560eb328164d5538b6191419bcef7838e4ab7bde35ce178175a837a02fa42b671dd9f1e02f4cbb69bf7e74659f96b038,0x26af86a2908c5e3a4e98ddbf23ba9e583fdeee0c550db6d41cf88f6925d9984e0c6835481f694afd258eff43f7233bef45991df988c8f8ef9889a7dd6fccd8d8087a40cce7b5ce949aa38206c11dbf888d16f58d9dcd8fc9d09c4f5e327162e21a2f5cce9d8f26c6bde7633c469d2d91f3ce0b4d0ade9d89df78ba1c1d051cfd8045dae18c49d6528847defb376f556e18a2a6d7a1a1150e014e9224dad0bb0bb4a250adf6b92cc1cedc4723bd67dbc073c,0xce1eb2158dcd45cd146ad53bad41e543e6ac5c5beef4269fe6533e4aff744739a527966b73c02a26d562d89c494c455fb15b3ae4bb3c01114cec7439d818626371559e3558540709fc,0x67a23e92904774fdd0d1fad3b0d01e66b0b0264c033d23d3c1df72ab9ecd9b35a697cf2c1d4fe6d97ff0c5f4077d7b7cf0fbb69c4b0220bf3fef15a416e26efa879094ba68ceaa058e70af864afc83c0561b35d22e22caa780609b11e17e5a490e823fcb4c30bba78ed3a288fae95d9b300520,0x140b3df58e9521d3f08df64c6cdea3dd80732a80b7802cfd7520e193e547dbccb5fe715a9560bd090035,0x1e7b64258377fbcd0f39c76d6818144c2626329d31773d13da76c28175ca45617e82f2e6d9f1f2ef7107171901c8e05ed18c1271e,0x808dede4f205ba3b0d58b]
  | 19 => [0x3bca255b5de4db9241621657baafa870f,0x8496c2ad3e3197ed1f30b9f4bd9974ca66cee4c74c216e947652d4ed34b4b42c0f545ff6d4ba4d2b2bae51a63db1dbb3af8fdbf5665ecd0a1b4137fd0dcec230ad28,0x6803c4d435c29185c282ebbd6bacb0feb0f687b90d3ef08ea6556830883822b3ebdfccc910ef9eda741e0476c84692af3cb,0x15dbe2ee7bdd2b22c129b27ab42036937a9c2e826d600b63d2e68e16f45fec6979d680d06e53ea42e44e703984b144e0c7ff8ec8cd1cfa466734627c04bdad087a91262deae53f37d205c3886a9780560b83683c4b2505f905371391aee73446fe4af40a090ad0f3dfc87a192bb5260dbf76dbe72c1a4a5bd99db912294ce504ed8f2e7e7,0x5750864e7fb7e81ff31c1522a07b0a2cc2ae2baaf8a14568482cf7ecede7fda0e217f023e3a68abf830289f162c20422148956b7dcb5323c5303c8fa44a3353c4acb3651c256ef9adde30c9f1f8e10615e25a,0x1fe91a625287d2e575d728d97b85c4d9c94cbae4734fa3a5a4b01695d832c2ba0d922675c725facb1d3585fb6c89b29e8c38b9aa974700f5eba67db3f78a75bef0fa567867e43eb4b78c917d8e77a441b00b760c3484943c78bc398734f1ebc215c2d8af1fc23b1d60a96d906e71d2a18a7bab61caa3109baafba066b7b465265d97c342b6b66f7c689b1ed7cb910fd8bda741a68b8e3c4f3b5cdbdc07469893015a25db59b5f3d39879e88ec53484d0a901e9bce808fc16f9d951e1085a5cce3f071c5fb9bb2,0x34f70949a94b19d6b79ec184b0295395980a1315558598c927f9a659a0de3c082f1d0eb0417c1579288d05363b779aec655527a3234d2dcc6207fb021dbce12d88a7f43f83b381fbfe25c7e6e37386d45b514f,0x417457b0f734b8e0d4bfd5f4fb40c0ab7151d4b492a1085d79fbc38df1b6314d632e8186fe262e35d47722aa0b8fd9e5955f7f641cf3d6da0fafa77f2778dc5c93256098ec879730a374d76e6e18180372f4dd0cdc5e6a971d72ab19f54f2b5dc8c3a2224a13a14343f46ca055d36fda76048a56c11ce5a89bafff28def719af1aba14bc3,0x150452e559a95cb82f3751ba40fe3e1376837c94b024f1ceb1cb07cdb675522f152a069cba681bdfa41b47f943153e6888e5,0x1857302a756d52a79c7a83f251f2e2566f017f6061f26a7dd549094106b3e924dd3c337d05d8b71f9470f316946af13e883e6425ce01bf900af9501aa6206676bc5a5,0xe3ef355b719bdaff4d4bc964e810c81d7]
  | 20 => [0x60a3fd7ea7686bcedb99e120ab709b9cdbc8699751af5c,0x2dda0f221a5079bcc56e66ef7f6214d4b31b1f5e76eb5e49cbb7878bc8,0xa404b9b734c9803c4e6da0b96726011d055c62cb09ac39414dc9316d3707dcb0dda2d56d2d7a30d86a437460df2b88790ba189e3bf6b262573ed4a45675f394f948df9e5225e915c4f7af4dec1675502ccc1ae5d615b5a2e5ab13a8c6,0x1213251aa0fa1b2ae5f2c5a6c487fb1be0f0f3c49278bfea8ae0613453bd3e4e3e2e6cca4c13578c45e6a13a747dd9ac44a293c0297ca5d126752dc698fbccda,0x31927a788cfcff718939e24cbf07644f3a461cac1162917ad09743c4e71d3d9084dc123b214f14864c83effae4401abcaad272fedac22b4bf863d24993019fe7c78e7cebfa217dc990710c563104334ae1ceb16abf2fe0e089c1216bfdbd5256da58a685169fc8e60c8b166864885dbfb20c13e5945986a855f684ae1f7a3776b23f5b7aadfcc88d20b694e00d981fd629ed6689d7b5ab6800dce2298aa4942da012e,0x6ff544e56dbe3a5b76a8a90de5c372b6eee6386eea8ef784f52b828a196cc0aa7fa3a3ae96dcd09bf92af380f9aa36101e5783376d983c4bd660d8b440cb004d736f87b213cd056949169183f14137e8693625a2678f6a3747e89aea3f263e197c1a8,0xb56a1bb4adfeaf04147beb3060aa04b034cef6c12419b11c12b7dcbace13a543b470a353afc0b4ce9874a73e848982d2f2991fde33c53a0888630e8615fc659ad50295d7c682b0e76ab6e57bf8bc35bf803c5c26d53e5a2808ed38228c4352a10bb126b5d2c0455b4944ad339833c723ab6f12740b7cece804b921cce4c8b853720bedf4639225fba5cfd32a95a821ed7d148a04b388f127eccd1b74c059f18181ee4b1e97cc7fc6d9359f4fc690e9f5f3465e8d910e3604cf1c38659dca9343738cdf6a47a905e2a6ee28e5412f123fd4,0x130a06b5cff8fa13a872c55ed153b19a15ac413eb73c85e71a21b3234b972f5ac5aae9dc2d677047a84169c036fad4814c414869893a46ecedfaf59bec6cc8f18e048550282a71e524f98ee8939a6c961e1e8805089e856,0x32c5e0755d10b24b73ecb2a7f1d8d7d1b2f84747da5e72bf5184144607432e62e770d56ec86a2564a8dd2085579804f3a9442508962589abc10725f619ec56278eb66a886ae8cac45036e5c9b97473269ec88f0bfe59664b5b82641626520272cac594fc7f79bd7267e002590b2dee8e9c260fb112e27c8d744cf0d4c349dcaa880750aabd32fc86c4bbc28,0x3b8d6ebbf5f60e302928e9f147cb67764d677ea657ac2fae4fe1f2c3c636a3e6f2dca0f2ccbff47a949ed032c572e29fc1fc20f7b,0x168ec9d265247e9c8e0514ae25913c5e21fea2b252a22b9b5b34fb98f69abf80edf43073c4d98361552cdddc413418cc13e04b79ded96f65a00139683037d2930050c45bdf8d,0x71ff9c0f64f25d51a00cee5eb8780bea262]
  | 21 => [0x4eb9c43794f257a8465877fc,0xc24aff64c0cc2213c448b82520e0f0ae4c2078c4bd192edac4a55242ec61c330695cfad685e6ceac5a7fd25c11a2355596b1a2f90c0d7d61c256e5fa8,0xa742324874e85778d00d7ccfcc8fa374f2404fb5ce8f24b4aa0ec85e651f48f21e4c89f324a21e02053c18fc8e0317d70,0x1e8adae03fe2b89fe3b6b3a6fcc735cf65a761263ed3ebdc51d249608b2c925f6eed02286f6d36d5fd3449be58447c6ca4344f8f0fb3557a36b6b6a3ec700bcccaf5d85407bb6f9320ef5892adbe50d96ab3fffdb9549352cce065963d35ecb85b488f3c7b445dbc0561c4163616b213dcedc30a7b8e359260668d95ffee1bb196655c48e462,0xb36a6a6f256a1e13f70d0595023cdbb48f328374e2814100dfdcfca5470d07be2d29d6e2393bf44dd65542bca00e1fc60735f81e62af0a3fdea677e6a9dbb7666c9ba510be780450d0e56c0f292959b92ed112ae0e,0x67bfe64f0d5b9bfdd1d34408dcc51410b633531c2742aacdff83ebbcef376a1792445afe015b543f9d0b46f9c0323a899efbde9fb1f410d9706900e347b2614083103928d41236e7314a83c8e0daaa591474110ab79622d86c76e3851d527d691d7cc384718b3d9caeb428bdd7dcdba67122f7f21d65bc3c5387094a9cc4ebf3c2edf07a2d1d41f20186cf251fd9206ae6354fabcc7241e0761f1ecf844cce9bb1d2db5e12a37d851fa44487fda9ad83f3348745877013eaff80cb6df34a94fb832fac7fd31496eb6cc9eeec4450c2,0x1090c46702a8e73ec05d7d2603e4aaa4122b6a9f5d2b6bfea543fc3dbf3beb9b248d69316d6d56cfcf7aabd782dc6267fb20d486f391401fdccf099782d23931c0e6eabf0ad7ca881831b93a9367c4ae89c596919b8d555b789343849ca85c67db851b54adb0b6972187b83f68fa46433dc4fe0f4b5228e75d20,0x2012e06b456b421b95389e5602286c0157c9f75b47ee242d280fd296412fe6d73e99a3c70c98c1ac3d0c69c5e25d7b72dc38c36243f1363d333b2cac312aef705932722fb8cca938dfe81005c92031145e558f5bac7d3ba1a67e698404214e274dbf9075d6cf512ccb1217c52c64aa56b08971805258d15901556184c6db099027e6ff9dc0ef2112dcf20ecab8a4ce75067c544cdee02e562edc23401e9a2a5f51a564563f5364816aaa627756db3c461bbd231a05076ff208e141c87b696538362a3d49d281bdd2348288954c60a94,0x24049d2dd51cd9d93138f1fec76288d759c0a9e6986824ca625cd3f0094f7bb44ee0af709d67eed17341747593574f1d239dbc0f2e16e5948bb3653510dec12bbbf3b91f3ccfe151c9a689e47aca7c1d7d657163d6a,0x15ca95b2dbe93bc2770330ec3a4feb613ab66618de52272ba9b15938a6dc264b6fcda60946f2710242e7db5d3e8cf38909c0ea5b5ad0a1bda7de6c0c86418cf1854e377e814d5c510ffe819bcc8d7e03c43433f66ee0c28c7648dee846a1ae6376778108b14faa2e86d172e9fbe5ac57803a82a769cbebdfa8e72e647cd7ee96c3cee873c1dcd,0x360e43872c785399d62bf47a19b8d58d5290723e99222a4ff0360d2ea6a783d610eb75670a212ec568c7b31d756156ebbc,0x6b4935b5ccb949112596416ad258b69f5bbb12cf15b7aac6747670987f5f9a94242e6b7f29e58f79fe0131ceae74b22c3797090f213e398b349a2c9a81,0x2a215321bf9292a2c28caf20b]
  | 22 => [0xd36d321140dac06e75b41b547f0d3f5434475162a1a4cd382901d1133e98b7ef5d0145fbb9d6,0xd36dcd18519e1db4bfb6e5f46395c5303bf341d009561c9cd6ac171a723758954b6e64764460,0x1f6f5ea5bc9129b809ec4989f0ee8026efc4ec2f0f928b1cbface0a2295c75f6d591a4ce977411835e7745c108f6dd569a095c6a65a1e8692ff9caec4181bbfc081de4cfe914db185ed861d37024a1fb03fa81ecf1d4bb1dd5b0c3387f7c83463f2eb67cf287433cb3024ae708f90526fe0e14,0x36729961b9a19a0cf57eae140f9b088522158e5a2c70ff714551988d1a981992746f79af044f7b891bce714267fccc8f2a1e4cea8c7fe0bc609f0a41b51bc67176dd91e3ab7afdfbc6a7a2216,0x186d37e115877726a7d880b2e72d4a2ea3796975cbb79a827b3c43096262f709957caf9d1cc9a6532b1e65fac0c1ef93a303b93180c583a107e9dbb61e854e33e2b6449524451a5ff4f756356c17187089bb7287058ade4807dd466fb9c94020e13f01d06569b41533c0a267b50aeeea30434a68dcddc65aead5069b51237c61cbffa63523eee43620a59448b17f733c80f2a9c377d89e9b2d298889b8aa6094b0cc8f1502702d94cdcd8b889f0c5e59aba354fbe433d3b0388be58ed1fdcea,0x132d51e22d17f110e63093dcd04949f465feb2ca02107de2efe1921a80dae90cc28f4b60678db3eebea481a7c42e66a812ffbf0e5902b0b0be4d56bec3a8b52f895cda02c64511a9ee072bc13978056abd4a44a0384125c33dc18229dd95ee90ed9c0079d9e00b25a72708d8c5437c70d4a94c,0x4b8c8e030068ad8dd787436f4d59d0cdae5e1682ac4b6929224805bc91234eb1e2755c59686fab59ebd07681d58a3fdb926b8c6e156a3d05c2f1e35b87d6a26015a1f7b79298c8354e2e6d16917d13c71c846b3fd8bb4c0236f3ff13cc6f4dffc19b710c2970c9801083bc56c8040481dfdac79876f6625366dbfe883e069ecd848fefa4f7c12e567f8372b1e05a9b8558fc06a96dcfa02d24ef701f4bd7fa49298eacb5a9c603245fc0b5d259d7e62f3c443a5dbc46edf3f588a0cc17b535055c8b6fad798fbaf100df87be5f1683165a608159121184401f65304514f1f0701a8857c39be8e897ea54668913c3d8c622509feeb76157853ecda17864b81da43550c5f0ac313e79eca2a6a4,0x3c69847a403c327425fe9fd4a5b098c8566c252b37ff8d6273f67b92359cefdf044e577a8e67afac13b886685c81df4478bb00dbb9643935e1783911f697b7c16075d90d935001d3195e74e5b3a2b877bbdb0f0e2bdf054c6dd73a36b4429d015853d27128ea01ba7ebf2ee41b17e0a577ccdd,0x11231eec22bd41a6773cb286aead57f688aade80299506b56d3cb51c6ab4741d0aa5c8c09f45a9f1874ee87a77a2d1ed99933d800452b925df3fa9884dc3472e21e28bf201f934e06dd4870a52032c0367583739f96ad866b10d80e43ccb12e084f0052f0ae78663a126e0582a72a64ea180f12e9b35e284e1daec6bb777fe9dc7053507ce4a1813cf721e835d9be16a7e23fa6c861fbb3764304b3c9f1ee38dcbf52d94ef8f282b835ca6b7ae382e5cfaafa0ca14dcaaea9209ac5cc480ebd4,0x38dbcbfc12e7dba3ae1e503cdbcd83c4ecb1eb21e8363e155fbbcdd0ac64ba1c47ffd0ace669f3a60a7e91c52077b22f2783580951654f506b281fe4b06b6a2a5c99e6548d65af9fa0c639499,0x630e820d74c37901f4f185c59b215f6db92097c5c78fd1f10ce0855b7cb64c32835e07c5cb047072d654497d56f1f4507bf91b23397589815a4253ff2aadc8c580b87c3805b468be8cdbc847ffd2f3e0fe5c0950609a08747712211cab6b9625ca3221f13fddf3c49039c223cbcc3ea4b3eec3,0x2068833d731f0b174db8eb9960720904280d6e724f06b6bb26346ab7aa7cd2fb527d258a551f0,0x327274d55feecfe5dc5acb074ae030f6f936d5537aab68f379ee73ac4e3f1e27486f0292cf394]
  | 23 => [0x5daa244eea54372923c95a913a059c5f6be7c5894794ce46a8f7a,0x148df10bbd2af5005b6218841d64aacda89b641f00b4d0858b7537b8635ce5184b6,0xa91588a8416721b9ebc4c0dd66060231c03c5883646d1b44b4c87713dfd8ce122e9c9d7e2ca07e8bb5ffc8a523d8cfc8b19b9a732f3f9f40f024bb4ade4d501f1c29dbd36297a2d3a31da8ae9d27e2abdd28317cf6a32aaf6296afe0f94c2235e351ed15ddda339ecc1ea,0x2007669bc8ad71b262784ee6c18dd5ab76b55b4ad27e1f3ffa65c97492cdd4231a596436ca5d35d79e1ad255cb50b16bfb2306b77e5ebffc7a19d7cf4b20a36370a32437404b3525069,0x17710924dbb67d6ba3f61dda4aabb9aab33106b9fd7be53239d7ccf4268d4eb9da3aa45dbc45b787958f54313689d8d7c679363eb3a38d60a6b6cb8216cea7c8199fee5212ea2e1a5aa488cec73f8c7515a24be5d6c5e808f0fce06979baebe668ca679b8f8c66711acd5c6c2673d00180ac3e41df417f6a1945317394b0763a9a3f48b39f0a046b39e2212dc1555fbef03cb2b662b738bf971a3103656b2a6d4bcfba2a85d6a4a36e391331683942c2fe72ed9e3e7e53404410ac,0x22609e77bb6fc8be157f066e4fa0f1b6f89ad03251e7cf186b9432a2d1afebcbd5594eed1899031e0d76dae02d4a6ff096fbb35510f3fff57c0a186eb6e0a0f8508a3a905e4ca70e0b461462a2639e4ad5e9fed3ccdb7202d79eafeb8c9b5975ba0d34c2574f50290684b72e6f68a73b610,0x2a528c8cd1e241b3d1006ea8b4d3ba425ad5e2c94f475422a4c68eb4920970a7ef8c0b4faf0181bb20b09e61793f62c060051bfdfb4f2e8e54edc350f5f05a1162f5c5f42886bb1b8ced0f669f763ded7ae077bb5138094ad5537061df28a0f7f8fd3be740789a14b0602b17ae9f84fd52651a94bbca834f10c288632feb73cb8e59416e2184d686e2250c02987d61cc59af1d95937f95a62a1828ec4804fec560adbd932fd589501e38501df20c685c4ee3e7f4698c46814c80194623db420f7c83aab86596350f8045114da737e84f02f715357569308a8505eecd18d4e2c4fe6b4c484d5c5f088f63998329ab995e5dc1a039b755c7cbaa0964ef1a3718bba4b66419f931acb24a7334,0x12d77f382adca3f2eea209f4fd6f385628fc13c388c2ffd31dd4cc40567f85fd9592452186d5b528fb1b543910cfe18ec19c34a306e3c66542b1e73f2c0eccf51e273c5c3aafcb6689e6212f607b037294938fd84e20333fa51a668873a9626bcf066ea664cd0d21d03aac27e8e241d4bc9c2f04e66c32b67760110f4f54094aceafd738fe13299280d3a2ba0,0x2e8e879287feebbb5f6b46d11f59a0e043e24457fba5be15cda07f8b44c26e5222dba049e7329d36ec6fc6d63c4c436fd19597b7467bf90a9552682bf304989036b0d5a46d57d8a159d882c4335edee3d795d97d857d408d10d176ca6803a0197762ae2b3343e9a8b4ab49ec609aca9f97f95a0e5a20f3a6b498e056cb2c7276ca7854440988a8b85aebcc386d02b59a1b882dd1fd92390f63d78bb7b5115ffcfa355f58fced2d8257cf24025fa5a91a42e52dd675eb01bd31f4ba9983518c3e2450641ec64af1817a6aebf7f0017de9a97a143aa69084a772bbae43f0ebd02fe33ca4c371b4725bc541965851f41988e,0x18bf03b5ee28fe9f64f79fdd24dfdda793543360dd93c62c45fa214f53b7114beede3b56d09c0be2acb96703592414fb4b82764eefdf8b5735310eccb18452dfd247ddae486b4bf9700d18b01d206838deda2fb615c25db3e39fcd132bcc819f367dbc85d,0x1b46e014e1edf1ad45a48279fa89b65e1b1a0dd47f521ddb191be3ea84f69ebbb8c7f6aef7414d39c768fb4831ec0672cdb5951a6afbf3d398bae7d34367ba239f73b6fd317d47c5535ef954c8c28887e516eee9b56f29a58d7a3f233a12e1588d64f32f71369e742291de7096caec281eb8809a895b1ff9d499730f68319efe098e4a2cd9c0bfd5b6b965f4c6a96ef94ca8d71982c386abb9be8b064b5443985,0x869556cef01718a6eb732681685055dcd04477482a945787e961bc349bc5fd1ce121aeea0e00c71ded4708e237d0e305a660a16dac955b57838e65f2,0x164b9ac8ae266645aca228d5e00ba49d12a8fe5e2225867b4d964cd9acd4a955d0d2c2c097d8e57f64f0203ad368fd3a6eefc62044bac30b38c7e33376b229be2e75351a28abee1638b2072f90fa99f0b,0xb91b9ff7ce33197544e306f604d605c02fa1db57]
  | 24 => [0xe22be22fd0b97dd542acc95b068f7394c523b2bdcf90b255d62ffa4,0xf796c813fa413de70a6b8d6f9eeb8cf670f3ac277c7f587c77a85c1ce1a4bf864760f,0x17354e177e77f654ef3fdb20d47f3aec13f2e1741386102cf1d0ac853204b2d48b882e509865be57468d8a7657146642db1c517f87bf3f5ac677fc40858df2fd1d47de1eb57f720670f72af7e9de51c78b557b6875fe13e307e297a5540deca63c25ac169368b6cbbd5774b6b05a403,0x491d37d1773c8e91d13b6eae6a448ac8eabe3c8a0a651d9af991d264ab601b2142298da462cc494ce70fab052234bd8f474bf460b399953d396292abe9b8a00b4124d7734144d184f0d210639,0x3d4a65492c884261ccaf552373709086f8f42db8fca493dc65ee8412c56363496e008c1ecaf396ee0a834ec71c6c245a8c0fc6abbd01eec168795ebfe346a6cbd775f61dd7daaaf773c17d7e3978b54e04a677fe61197481b5ed0dbad1a7d4f1455808031910da9ce3a9abc553980e97c36f99f2cf062dfe3abe62e3be7454f39821192bc6b46ec530f060cec54f526c68989f594a8d11f52967558045bb50657a9bba84ebb036a4a62fdf65881648f82820b00aa5d1d76a62f9b28cd7d99178c8c765,0x19bf22a9cd69f74dcd057c947400582178ad1945ace4d6250578a91cf9e74c902e0c69e9988d00821b23a4afd8d2832546f88fbed013c4c2efb40fb026b3b7b2e66522129f0f976865abf956e4924189f0213c64dfa05bf8e5529860bc4a2411ab5247bca5c72cdf03c9962e626eb4cb2e1f2eec62187,0x3f4047ea56f1a4d4124d3fbda46b4b404a2473896691aa04dbab2a30f531ada0ab186630289dd4cc086aee8fd6326304d292b4823894b0b64966fcaf1e4cba3e5af411d868153bf4052937bf470ea865479f5e1cffc0838f7bde4e9866c9c23840f2b943fcff61e57de0545b0c805aa24a13968bf8cbdcd654667a533676a237f68549352cc3f2595feb84902d565960d7819567ffd9148a49e24113353747b8cb5cfa766631af76dea8a37072da70043800010cb75fbbbc1d050535897791609641a412ceabdd1683598b477cfa581164ced20efd982ad1754deab772a5781f103ff332431fad625440782018d698d8695461f667cc92b55375495636b0713a167f4e1869addc2d2300e77d2465a25b6a02cafd09eb8,0x637b417ab415b47d6928959df138f65b02717aeeb50e334966edc3dca5f9f30a94e650443a20e1c29d97598da51da7d8a963cdca8f369a5d8f26f7be94463b6ccc55869f837464fa09c7d3bba21421b2882b5a9fc20c7ea71b2530b6b9fa58575b1d39f81d8c1839a1cf5eae00860bcfdd6ce6758a789071c8879a3cbeb9889d6ea10d1ca56b4f168f45e92a14430c9c57c2255d14869aad480affc4caa66118,0x1f5706ba5cec30c5e821fc6e5fcb8b76f04b64729f341f05be832e05422134f0bcd37c8e83b9757b34d7e464685073f3b6b18d36e81f940abda02433caf25e066cd005f607b212bebf813b21c532e5b081aa82a012c7422ad41894a095bf8ce1b7b0aac9e664c051071a3be1ca7c617823f108e0ca88e4df7aee784221f9607d37fd79b8ddc083b17dd76f57ef00c4b55f793f034a6721e9251912be1b950837d6b684157de26897c6bbe7621768285ca843371ad6d6cd76a775b0c26213583c767189fc7959212360d2f48b3c77112ddbd2b710d2a6d4fe050afd002f093690a08b9a5dec36501cec10e15436d2430fde88629f27f115b214c117330b1b31fdd7fe1176b7057c8d5ab2ee98e41ac9e89474e997ed7337,0x9a646cecca34e8fce7171cfc2b1388fdbd3429330b0c46f94458cda4e5d175ce7643479664bb13cad2ecd30f9a8e43594d69a63c36c2b1d04d385cfce844166d43ded971f9e71aa9042fed04ebc68f00fe0d54186e990b8200ec6a25a4852f7e5769e17cde21ba1e3d868e59fb3db00174112b1351de4,0x4ef751656ebd93e568760d1d73d47b9445ffdebacf416ecfc7358e4bbe957c51ffff38bb6cead43ba45d70f3548be5530ef4be3705bafd154646e69be3a94a754931e678b86939db7712f3b9c8fc034cf7d154182e94584932d42827162c91e8b78e96eb15a0c09f93a39ab81520cd8815d99efd49d99729cfb3b1b6eec8498cf02ee6ba2ff58a5a996b571f2cdc96aea463bd190f1c2c1aaf7c09205df219ffb058e41de43b8559279691527a46c24424d0cb3cbd8ce555bba88352e1bb411f914426,0xf55b74465c5ca0d0880116c691cb03cc694f20a3b90dba8d1ba18ff5ac247ec909e36c8679ac65f143307a57d0393c22da2c619d9e72c236ca10476d5a8ef82d256288d74a934059057e0aea7,0x6155075ea18fa8edcada0099308af533d9794422dde7045e46ee604112854847bc0a95870a5f0d1b47cb5682257222a9c2bda4de0e950336be8535f09d22e334f44fa3c0e9aacb4cdfdb9078ecadbb186bc5989532b34a07519a043e0f0c3df48b855241bed999ec8e4925f2e94585e,0x494733667305ec658bcde142a35addf8c9cc51ec84118ed7c4f0c9a4f18114fe3945b7,0x3eb334bbcae757e67793a875779a080f394979eebb474ed79cb16a48]
  | 25 => [0x2b88370bc7fdbb4a2220e8500c3543e11f8d268368901f345e076f601b3c716f10fb257fc502cb8f6143a7c,0x23e75629b668e193d8b039feaf86ce1314ee5bd3a7dc5aa63f9a7f933f4ec4d856e768676031e5959d7a250,0x359cb43cc4c01408921b39d11045e4029ec110cd95aaffae25640c8fb832b1d4ef8a2246941cc10f9a01305b19fa46321b5748d54aa66d2ec2c4ed94daa6bb8231a5e744590648872aa7ef795ace5b0f3f3e87812a95a661ecd886323ba14eb773a4188c78d9922875159da3066ea780a2e85b7b70a2cbf98609de581b204ce0cd382,0x1a4a9e375d45ec66a0341da81bed5bd4cd61f95097d88cacf94acbded6a9b8a8bf9e3687ebeddb5bd8a2056c75bc84e56b06433c5b9cf47b34e423e0c0acf943a607563cac8909893209a11d6111227178a5661f48d97d,0x365db5785ffcd704dd473bc541e30e7c57de9c312b815119534e1222a295e422d4e867a66249d1bac7a5c56f4c2ab755af375b5b009f99400381ee320280125711576a548dfaee02f3ecd18a07752fc2a3ccf3fffe3c6e2223cd846d8d36b5cef8358f98af5ef2d23a8eb8598cb2791bfff60098dc54e01a05db61d4c22c8d4713d8d9844fc8ff4d2893cef25f9291a0b9e0b289961cf7cf4e4acb65628068afa29e08376754f8cc13b231d260d508c25005cb8ee61f0234101bf6127729e9202562dda260d9232ad2ed484bd9dda56b8b1f5dea794b0d9b733,0x1dd0e4dac0a9f547b477fd505b297d6ec78898652b90794296b6d41a35d6967678bef878fcd70385b82d3adde8f0e8fa19103d9ed25e843c775877bd439016dff8076af71e6680979855eee3b46d300bee10338bc4e3a96e572df383ef8b92c1da1ef7cf1d3bbb025bdf91945b1f5a69ffb402bc2de80f808a7f1298bfbe2a4cc9f01,0x7ad7e26cce0f558b5feb0930b805dc1f1327dbaded07178f3919ff579287695a5dfa7a6e93d5ca02dc4f8ad394a4cf08ac85e145b8b33ba8781a5800e17539b90ae0c109a38cd0e39b616fed35059aa8dee3ee1f0688c919ef1d80d8487171623cf25254be1f69f386773ee61e29f9d2c3a8e66bcb2a59b7f58b2df7edb3f5aeab85753b50ef86ab3cfe64a81b7dda012a47f4ba9fda52a513b344f95cd7a7cb003a80e225dbf571197f35b6f7709f15487cda6e1c9794447f3bd32e32786deef812a15f07cd1865e7040354e19c477ab5c42909f693a3104a445ccf3530d8c462672b0335f20ecfbfa20ce4db3a8bfb3774d66de13bfb00c185b3e24f883788019e05f23d4a908057441397f9ca1f084f2289b1531342801a43ab15942c913206f10bb9fa8a1aedc904364704602ce07,0x4352bfb01734d86c17dc1647e412c6f89315a24f5676a101964ddc4466e9b7a92d0b99d168939d30b022d5a14c7ed94a2aa63802c806d5b405f07a0da33924941927d7fe3aaed150423fb449562f9829022b058f3d25c2ea47f217d7fbb7261d1f7c79fefb359afd28d36422c38d2f46f8393d9dca37c7da7852e1b5aaf7c0a041ed8c43d2d61bc31a4c70f8074ba0d7249e48499a53a1e45d39c6e7a3e1701549c7c9cb1228e64ee401a643002c,0x384feb3b1cedff37490a7bbcee52e73c7899d30e050a4e882bbcce4f697a066240c8b73524e0a84e07b29c967fb25981757c50f9cc49e8be876a4bd66e041c7136aad4b209929ed2c3cb57463b5fd0c48ed9fc91c5d42ebb548a08999bb56b1d9965cd158e13ffdc506dd6c13a4113f1761151a5885627fb2424a86d7fc8c34a66b46c7613e843a159b1b01076440afbaf8230d2892a0b6561472e3f835d1d24e2176147f992fa7351172f7dea4eff4226c9a49269f258fb8d2e64bdb8bdad1d7d43e5f7b682dc087e5cd0b568760c1496ff020b68408dfa9df2c3c325d0a2b50112629aaf3f99a4e5b5615479a3dd8e0031cda8e93f33df2e6774d9591e025e1dad873e3d5f60cd264b1f6dc2ecbf36858b6f1b1b5e95a683880724d0f998a28809fedc160b1f929a95d80b557feb3d93,0x9094a580a5af6ce70484e6045734a168ec707d44d043e565755a766bd14acdf25359a8a745f9af9c59b63506e5d3dacab1dd41e5c9e79a4016a603c92cbc21d4ae2332b08d02f38c4b9925f1353d0694758ec8f91892c1adb74a1f21ed44c3f959c328abf6cfba7cb50be27a058792156687b663c399296296f08255688021a0b966e,0x1be0f28dfb56ead33c811972e898174d4f86b4b2b6162504299045887cd607a12983c4501db464c89efe37f67f5cfd74d592416d5bd62692751baa59ad18541495e1799b55e8bda1d998acbf407cccbde8dea5220fac69eab23e6ad43178c0c0be6351110969e114d9b0b77bc6677977f786eeb805b3cbfe364c06d5b748c69ee014c78a7375b9ec611f99084df9036cf7b633f3076d2c5e104d874e1ecbe96e649dd3fae1dcb22f958396f88abdc73c2a4f00a8f1252746a7fcbfd7388fa2617e78dd08cffbd273cdaaaef82aa917bd1d8de93eca218d11b1dd,0x16966f461d748e5f9cfc2c9e6e0e4a1da523d3e7da5c45c3561cd9aa2cb82fdc33a6c46502ecd64d6dd45e2978b887c2f5f6ede3e57614302069b2b7d1edd1e7259926385c8628c1c3dfd7a548ae594d065185d95468a5a,0x1b99a12a4e669db64ca02dd39cd2e53bfc1c37ed03d249fc5c116fa42347353467a7a3d1c866515afe19c13bf36dae7d5421a9fe2e9db4b5ece8d2ce6078d7591867231729734f70ecbde95ab7798864200cf9dc5f08f6646b92507f4f7b5e334bb7d1cf6c488720ace0c54f68bbe93b7585fadba16dc30e683f282ad89f66c0726bd0,0x128baf4110b081d3c5a97e4eebeadb1a204d35f01379f0a94a3ecba042af8d53942044848c2e04be26ac8f61,0x4c769b5c40581cbb8c4901f44dd5d2c9f784787307102237d4a9ee08c33c54a7e520fd5769752a54990905b]
  | 26 => [0x488b655468767b4cedc84369a46f40084080481e7b656a1e3eef6cb7d9e7cd37847d5451c3593180bedeffa2aca9194743992c0fc8edf96fb48a9f7d1369a5cfe221295540855c032635ac976641dbd9bc2363cfbcc2a5dc41d812e7a3ad21537b885ae51d587e42531424be5c368c2109c8e3493e1b92267c1ac2bfa4b6270475fba7504d342814fa6b02453129da42b5fd455a58568b08c23f2711250710dd35b87e9851392ec85b51a6f200bc29f136e6710e213400dd0625e2821f6c91746de5282b9a58bdf58dc4eba19138f3db36d943a096a6f1ace218cb4c7261f20281118cdda43d374c47bda55174c08f426fa31dd32df8b17cbff22d76f2d1b1863f23412df773a80966a1150a73d81ea20b59296025aa52c8d9520293f1c9b394db5811a465032d4890249ad4bc907fc1faf40ea00ce8d7ef25bf5b7a0a37259dd0541f0ad990bf9f9462709a2f6db3f702196d570bc46a05657a71,0x6d2bf0f507e1de35988c98bade2d022c8bf618453d892b452097ebc7fdc50e74e5b17f4fd57d35459e53a114392057b69f7fb636ddbf8f01b11795ddc5f6af092fb8eecee405975bd8bcc9ab242607f33ffc42ebf69b91c38dae87e31b83b24cc639877aa5623c1fe2fb32f9eb3c8dda4fcdd6ac3ea81768b22e3582d84203c8d2015ea03beb6a7803093923ae3b1846f5e1155288d50f5576cb7f3b131a519b22b0d468ced5f5145fd944409a4a78411a5f0c81e4,0x472e701d146c6cfc4fe0cdd38f3d808b115dd8b184934efdc062dd53148836476d0fcc323146201b7e186b26e6c371b6f1ac776de2a95ed2cf51bd923e7f63644cf55eaa06a55444f52b5daf829c3ffd16e049f5d285d075c86628aad0bfdbd7086945cefb5da8c9d98abeae149ac28cf3559429ff110e043be0ff8f83fd343d7f4c9c1c939ba20492df8dbffd58bfdb50ba6013db4f3c4ce6924d1f3e53e7a4ae32a9e531e524af43cd15647317ee4adcc21f76bf0eac3fe324998c234d087a5217160226a3f2bfbf7fefe51768d61b963ba432a4a94cd284135385861f37e334858c8f5325aa71a646901f27cc30047cdc8c373e2dd5144e119761318eb3cfc8e2bea6c34d8c9e5a4523d3bbe7acbe1a2db942ff068cd3bbcd943de9d0c78540c483f9f06683366f8f07318d779e04c67eda96fe6f52c7a4f46ad462,0x306774fcefc41988571e243594d0aa043f48e23c50434bce939f387bb5ab5185c8ecfeb7069214b11e01826288ce011022496779ae9eee0556a1affc25077db18b715413c7cdb099efb57aa7bc571cc17c38a8891581582ac9d1b66b2a1e6bd05dfb1de53df81eefcafd298a4fc0c74fbb75ca18c351ba69823713b0d58a21a4a79ce5defac97750,0x55d10700823f59a68336985fc22d3c7f952ccc1882be014d918c4aa9be9a25f8574d7177e67f5ab1b303c95bb49c445d5d98500f944713be8515f6205b30562a5eed4663810d04a6a234ad1716a68cbef7679f1d23438e9f31ed0e2ea899f15fcdd81044c3d5f53ace2e51af1f431e65768b342138d72cbc7a0fccabda2ac8e5d53ce1e76569946c2e83b7a1be827b397b0eebea9e83ac1922474a9023bfffbd26d432462af57039aa9c52dd61f92036bb06295ace20cd8c44be164eaed517ebd3b5402942c0057f681aea34d91c76f3218e7f1e9fd372c3587513a4a4496f67bf1bd,0x1469ac1a224e444d2ef2202bbaa6a2aa70dd60c396bd9e7d194e27f3159bc375506747b7b8fc7df62306d2d5afb9f934eeae665f5341c1a198e76aa18ec1cb522bcc2bb34a48fa6f17d0371a25f5419b77635c7964dbc91d18191c,0x580d27de0bf2e42d5b077e970164d5fe34c0cf4074550f9b26145a8631424bb94f0af1dd2557e6817df315c34a8c43db3d3579ad6bbef858f70b28ece0847a97028bc36bd8060903f4452ddc9a960671343ea4531a1be961ab1e8c01b7dd17c72518bff7bc1eadc11e45c8fd6b6836fdc355b9b70ae03f8b12334b1edba2cc0a9d97f8a4df99d269,0x1715b4dd67cca1fc837eae4faf1884e097c8121b115d4ce5e2c3d73884ffd39b94bfbcc272824d397a96b6ae2d5,0x2fb23b90b576e46efd388fbc82d25f59b7563985325519cdbc3966c9f870aad512aa870a3572b1dee3dd7785172]
  | 27 => [0x6ea8599e59286f2b5675e1e1c27d6a73ed5aee1cb5882259fc3625cc3eed6d7fd062c31612298e801d7bb40e8093a72d3071ca99389a458bdb56d2a111b913d710d2280bb2768d1bdc225cf0df13947619ba39500db8d696c569e75b3db3815821a58a50db0b69e0390267ae2cbb9402ae2a67b74d73479dc396a9fd4ec,0x150a03ea287a0d0582cf51824df29da80441d4c5367162e84610e7927aaf82015c889769733976d,0x44007df1162b70aeb25ab659b9954b015cec216ebee1f1182ff264e23ebc8b4]
  | _ => []

private lemma check2 : ∀ k : Fin 48, 0 < k.val → blockCheck k 2 (cMax k 2+1-cMin k 2) (proofRows2 k) = true := by decide +kernel

private def proofRows3 : ℕ → List ℕ
  | 16 => [0x279136140b8694a0f51a4e8f0dfd2eaae291a692781bf36cb8d73edee8ee67,0x7303bc5341ca05ac09747afdf847a7c7d762d7fa9d95baba0dcd465ef69005804a2cee47]
  | 17 => [0x14045cb9d73279afd10b6ab22bc1eba5cfdc77a653b89c140d98f2c64d35e1c394aa1a64e4097a3eb0f69f47,0x1c6312cfaeb2b0d6d0cf1136c7b7c9b7536e34e2f57b33174a3098f6a2481ea6686fcc1a7b3772b9a72e73c7,0xe11e0cef4f401ab2f289077b9429a6aae25103168d5585f883eb40e52deac667e08ebbe0242a0b93f97b0998c11b830b8d4f8408b4605fbe33f8fae1c2e33613b5913afda052c626c3605236311275bfb27cf0e5105ebc275b55a4c0f0b5216621f3102cbb81f8fb596b2cf246a289e81bac8aa4fe5f602bf30cd43515732dce8027e67,0x1327a138a0930180f19d8a1f91636e86cec64e36efbef4c54980d28ca97030e72a489b43eb98092f992bd8e93d7f3d94e274a19b4a1ae6749386f535f1283bd1108dd5a292c9366c4732a586db3d53a964f3faeedb6c8727]
  | 18 => [0x2715d6b3be9f3c58b634f67,0x5fca43d540bc58b5f25f8d7444d113dd31909eaba02208baf3959692e561b472cd78a9439cbbbdf3832b0ad6fa1e28b23b0ac1da007c18fdf3fb92156c9a589476a2c86a267,0x428fc127abf19121c2089da4660db6bea3e4f5d98cb9fd866c7957a2ad7ace0a2fb92d2369523727dda71841a11b6731b0a1bc9dc395610d1c67,0xc095f3b614c2d9508bf46106ef7136e44d25b8bfa1247a787dc576d7c2ea062aea34240474aa5fd04287fec1667bf94d45a52a9e287172b17b4340e88aa3f9d226d8c5e5527b0c235ff3a97be2df63d801dd1a3a474e81207efdcefc59535aa6d5505bd169bec22bbc21b31853eaae7396ddb4c0e6af85e1ec1f8ffae2bc0d955f03b0a1dee541d06fbef29bdd11e02783ed8fb60132df55f590f3626ece2f9a60447,0x12d8dd5be72fe52d4c4f7c29cd276561583696aef6b9c0308288b0b86a6c8fabb8ab366541ff2cf9d21bc40b22b786e85880cf704d7ee49684d84e6cb5220d56972bbbcb18bfe6281ddf7a9f594e1660e97a875759490c1f3544512de67,0x13884fc7fdcea40e8fd24f0edf4bb89f4499bca2b6513b85b4bb741e8d28c01e62f60344ab86efd8903fcd54512ae2788ae2cafc23447ae20998c563ab8b6274ad823eaa4d991a294c3fdc546da780547000179f037e316e693bca00340a4d7f9ea43a443ddf00a00683c1bbf75e5c3b3c23ba73544330887a32169127d2d4f92a63b4956e1929784e15878f,0x29c5635a5b45a0837de4b23d5043a2438bf28237a7cace8e4befc906500db3b65edc2f10efa5a1b71f5558f04b60f]
  | 19 => [0x3624e76e463758275d197d67,0x22576d773ae8b721fd3ab322ab2a6faf612a9e5a070460811d0c0c3ac3f67,0xbae0e3c666dfba120d0e284d436411b8683b5a1f818afba2f14cec0a5cac34155d542a839431e87540c42a4c36a05a923851706fb202526157ae118aae2edf9bdcf4983ede992ec884706ccb669bb6d838eb540b1699915ded5834d64d128913c222e1a5b70ff9a558a28f022967,0x9422269b9640efe199a3eadc32b9b780e6888f166af9b82b203e03d73968000e2f9ff2acc2a759ab7c6da21945b448738b93b41c1e4d445f91588a8d371dc2f3caa1b4582a532a087d3d39c3c351c67,0x4557d3ee9164c0860c7ff4bcf75c09cf1470e91589b2e4078537eca8845c4dde13a8761eaafc21ae51575308103a38506cade33fdff8a495cd545f5ee70f085d11ace4fa7a86c27a023169f2ea7ae22d92d293b6836ae5585ed1de62464d37b01746a22c6e4307443c9159d069d13e445e5bf97b85d6f92959c093d43fd9f04fff45503a9f11376e99a9bae40f4bf79409562da1e311a1305690939e41ebb0a3a46b8317a0fc16828fb8fa254f4759b2dabf0bde658bd05c4313b6f9fbbe32f41a86ac20fd6cce8d5a83c49b043090e67,0xc4987e97541498b05ea2d2be20fa5023f36068a392011b6fbebcd54282ac2e32ff434a128092271d310b2c4aef8361ca67b0c16fd9384e5f254d8ec03314c30b22d2b7b38bd711e4243e2c43ab445ec4d4e9d2f60608eca90f16f78f,0xd39745aff45febccf76185c87df65e2f30a4fe8fd9d1c33ae19541174e2f4011b44a57982bfc5576d7c0779e512d51f6c413058fa5a56493371577f21d038280548e1bfedce28b355247202fcf0e44d4da4689d1d4eaac546d5e6f23a795889eacd5e894a281c29decdb24abb0bad4f2aad3ef8f9bba4c043cb53ce59c299fdb138558c6a6f58f,0xbda2aef2966d5fe2b97f07a12d27a5138ef2ecf4f5fd3dc86d8bfb97f92dc05e1fb6e62222b8d38011910f,0x4d2837974a7fe3d410abec906844d9b78f7c61cf1dc0e48d951bff9bf15782ac57cee9044f]
  | 20 => [0x1470f19642d67,0x326cb080553b7de1823badf6abd9e35e91d42faeca4f05be998225e77fe533c6a9c34c1cdc2b64a7807ae11eeb712b5c931b5a9e1bce24a40191c34a4d3bf4d67,0x3db572ccf6c7696db629850d9a02845ca8006e73545c026dcb1e25cc51d7fc740b3517cd14c47f2984d937e1a9c98cf60275b1642562be54fd67,0x26597a55b84d43a6ae9d5e70adafeb8d91a6acf925e1a2a7e072fb5e72082fde02f1aed6680cef719467b3901ac92ff8807f35610eee4685aadf7767ac08834479cb9a66d22abcce00c6fe40f71232f71da13a2116b4504e76ee3cdc10579dc0e33f6470c5543e6ff4d688d3cc47dcd3933cba869afc646b1a156d7f901c79c42cf336174c4f71d7d7947ed664600a68cd1b6ff3c30feecdc2655a61b148c429844e5afd644b9d67,0x5579457f9e3f9ad08c33dfae1474b090297874bf3cf946bc474858d70340e47842a02c042ff9e6f33ee79debc287366efb4b56de1716db2a3f96d3f52a992512968ddb6733a67dbd775ab8c152ed9a699322770a2f30cd941d2379af1e4f637dd3ec3cba4be1a385cb9e5eabc67,0xc537c0ec4666535f0b7e8964244bdd044ddffd11214eaac85da7004229e444f44f8d3c800300cf5306b0084d326ca955c38006775272aeb650d5b0030012201cc950f85d1a7e19aa1e259cce7d002d0df40a17fcaa61754578ed7feca70c162185d1dfe358685110d6fe2149b166e714731d60c1337e2b0c6fde69f910507e5fc587e24496ea88f27d7e2904e304229bc4ba826515f0fc8bb3fee3ee17e868c6965be4cdcbc9e621ed6673bb2a6a2c9f960c81fae3f072e2a87983ec2226392b78aa2ba4116f1516fdcdc75e4a681dbf29ffdcb626342a7ab060447,0x77b1492e2f386614c946b730e3a11967bb3ecc5bb1dda6e7e3d1ac26cfb301822fd3bcad72df1e9fb78783b183ba26502398161054b5896403218df824f6855c00971840f8d88c1157e54e720d9569fe18ee558f,0x170fa4f72a64a371e94f3d8b703e1ba37bf741841ce50f1346ebb54cd0ba55f82a50d38bf1599ac5c3d39cd9581c58a23b4921abb5d4e6d237afbc3431a6181430264d8ec6d0a3cafb5a75ec2f49c5967abcaafda9915738d2170c3f478017d0262de485f7c46bf79ddab976cd3148152941e258f,0x2a4117ba5d47a08743500edc34d1307c1643645e9b256e2d2ab040b99b3566b8f,0x61a23fa79b2047671b5f804f0f]
  | 21 => [0x576aa947c9f4679041b34162756e2749ecb8edf05816a3610ed567,0x81a164ff43826909aed9d24a83b9cf56fbdaceaf900cd464277be184a58a80957d50ee3e082cb2d67,0x7fc14818c64ed8e7e15207317e739a81aa667990b86f198a44c12a4464223776afd6c54299a203d7fb255b24c61bf2037d5ece3efedf412701bc8ade80c1bdbfab8fecc5c34e5fb230488847b8e2729d25c4d3f84f1860034846b88a1f12d96472e5b63f9141b70e43e05c4a7f7f08b92c0a1fa11a7547951a81decf44a839c19a348600f3c5567,0x143bd5c826970030c65502048ae6ed96ddd060c824358c496ba5b276cca232882529ec930af95206b646b756b0351d27c3c40b4873d46bcc24437bfc1ded46dc1fe30bcd3131acafbbb2c1468e6380c1a3edc971e963c7dcb6f8ab3dbea967,0x7642553e12fe042600d58744b85cc22de8e9986df5a3c4cd579fba9b5afa53c1b276d4fc6805ddf7c082da19995c1ee6741b410bfc4ad5b888986ddd232fb5f45db73775f82b2bf3c6bb120755c6a5fe1e2d33fbbdd275eec480e683d1f7f3b64c5cdea964488482b4217b7ed284b96c767b66779c8a4682c9642f615c8c00245a914f06dbec5ee1b3d02e7caf79519f264f8e087018d2fd51e793592adbf5ed0c413db1fe66eed76316a84512ebbefb2ca06b958a9677bc14294828c12fddc31d650404a3e907538e9bdbd363eb8312b3b6d884bc5a4d12cc49d7595751233d41f406936b4234ade0b20dec893d7aa2165d1067,0x6d7b6f82a6bd7e458af3627764a39407f8adea8faaa3a1a2f54b0ac2c8442338e7f227fd5445b760a027b541dbd5add5c3c2e32da909031d9a43dbe5688bcab07a7310f80c0010d76f2c0bd31810b5f688d9e8468ba44a6aa48040a6c3a92ad78d4726b8478387686b3865a8215d7faa50bd8a94091cb5551067,0x930d9e16d5b5a304edc5491efa1f653a14fab927fbf37d91bd4a5064b005e9a79b4b8bee399315d757a50eeb7628c93c8ce4401e9873cb331641fc997925457c161e3d516783a3631fb544fe491a47d58b8af1ff6de306d52ad2a09f96b17cbef7b0a321e4eaf7f7145c791909343a12a292349c7e6c81c5ae9a02963188b17e483c7f3e97ee9123524ab0e6f75047d8f4d5019b68a0090009a754be455fec821c7f76ed9222189c894b94fe1677192f98c53b67cf5e0342e6dee7f5058f,0xbda955aab77235aabe6a77cf2c17ca5e4b1476d6acf165d45c79729e3ba97b29c606cebf07deeaf8df36cc696b55d5f96a525dc4f2756f2907d40ac5c100de3b703858f,0x264facf850e4c1c9dd9227cf62fc7f7bf83e1e64971c2780fb2479b480055f782410f74fb824de2ea1337422926788113fb3707206f6589ad3c5aa79e137fa01217dabeed7bc18fdbed25d32b8d4b015b8f,0xa6bab5082f115af8b9c6564c00f]
  | 22 => [0x1c86663cfbc3671774e30accc9dd0f167b6b5f279352327219d49ed67,0x99bae2a646446d893bb72f4b913192c49acb60367245e9860da08249d1dec8a4aae97a483629fc5f7bdb4b444b0d4a25a80ac2d29ca91f73fc7dc2a2bb683fac9c031864721b1d34959da1a60da095f29067097de552f897c56dd85281258c5af198bf3c79f20d4567ad20ed4ca1b2c1567,0x977b50a430164cf51fb791cee024048217fbad7bce59858d5fa2dd70f06dfed7c7e63cc2ccd27b65e62bb3e47d6386a12ca6bf8923641ab171a43f26913f6d515e007088f23f7d57936b20d3e7a2b0bbe2e4e90d67,0x1c012d567ab52ae5b9dd56ac94cfe7542b98e4c5d2efecb34be6d5ee4680360022d9aad7f73ae642b79ddd822a2abc8cebd128498845292c3158342069097805dd458753e0f06a77ef0280127e60bedd0b8242080d3915d628fe97f41db5f964df7c0f3a77242a3586aeed90adf30b534e1feb0c2e6ebe0829dee467f2ecd9ac4fb42ebfd57c7a615f78f8627c96d6191db17b070cfc4cf18eff1dbbe6214d7e0ff021754cac0a2d0e76294858e80896f9278f3196b19144bc7a3c7c657862557fbee764a1b554879b06036cfb26f5c691b7c5cc88965c8b012adc1cea66fdad6bc1567,0x67b724b4fd10dfac8a94462b277eabfeb75b87f4dade78b92e8eade589c71a532e302e6ec593398a3d1283bc111f3c223d6ead7c9614ef497b7254609aee013b66ccff939883e80c2a981868643cbb018f67c1bc7bb45904e3a05799737dce94b2e33328aec8c43c2e3ced801bd3ce2b2935b4211e471d18f07544f184df04bbeab3b903ea71f73ea0a7d0a45067,0x53686a2f522884a3131e7a22c47d2059c4d4b358370087b732fc71af708e1e0a1ffc08fdabf941e5f1ee1e6c99320e7b4b703aa400761c26410297ae7ce86f91800d263e3dc914c0f86d07c86db331cbc371acac65215f2ada0f1e7f26c770364be499e71bea1d416b79de01d3fb442d1ea17e327b9bc6ccdbf7204f788de0d6047e9445ded63a7d00023628966765304cf1733509ab0b85bfc33c1b6390e3be4fd031aec4a416ca78e51f0cca52d719353cbd00d9c716388b5ed5eca77536ced67ebf658dc2b0011a15d8b3c58eb20ccca92d97ae7eb6b30a4d0b0a8df064f1d9ffed8c4fcecae7864064f302a1665a6550b4f279a7d284f42e219c32ec9067,0x7c625746245b5cb54b7cbb66d76f3c3132b4cb64a089f177d3438d7dbf01d46355d438b80aaf1db5b2c97bd2c7e6665e2a7e5e5ff23581bb79e82139fb89aa38347dda4afc8c582bca0f14caf53d53a69dd8483dab57318d132ce42761a4a8ceced678f,0x83cd350e8406df47ff1cb538db8c9a722d476454a353087db3c6fa1a5b49b8f542228c05071a07ed637f5065946a24fa26c2dde075acc5d21839591731900ab05a0ad6489aa7bb0356df33d66e331fbf6bd65f5d77c3373558661128e00fd43633635b83862aa76a15187785b037a118fb2ce6fdba208e3218a784a1d497d5211739b43b4833e145e04d4f9b058f,0x7546ecf7e5c5ae993302ce17bd8fb77709c0a8ad642ae252e9d34ca55e54c6f57f704a6dcff9cf2fcbb8f,0x6957aecd7e01b87d99f020639ff82cc70c63225cbdb70a1890eace00f]
  | 23 => [0x613d45fac0fbda710b4805e38aa0b3ee362098e1ed67,0x1afbdba8d94df32be850a825a9e3f378a1f998e694d3cdf28fe6a43d3a4ffa11a36dfee4188e141672ca7b1987105da993ddf942d309ff9a4de035d11370be04768c0d2fdd3795fc896c1f547b9702b09c7e5bd33a13b207835a777bff91b33879cff096ec30b567,0x6ed6421a7db5ea3dacb0842309b768b52a2810777e57f3933b31d01d6f3d473c31af7ccf53b62a67a60f3b9b7442e4f5eff5967220530c40b43cc8a4cfd8e316832d5c611a9ea0c20465e012d65ac8fed67,0x156b99d8105ce838a0340eabb18248575fd08abf6d50b0e21db9745a16c979654e10d6baa4ca3a119ed578b40736899ead5946fccdadee11c28121e4255ad4a4f8774bafc873b13e017f0a8da471c41a2374ab455cd281580c331b9f9256b2d5d1a69d298721c278a6a27a453015703b77790cdcc2d8103a5c35592569f920aad9ad278af30ee29b742e538e79945ce7aed82f504e41b500b43d3c4e374aeac7d58647f598f4c3faef953af366ce7ac5519961d0e2cb711df7dabee335c736255286581d47ea36bab6d889606140798e800f6dc76268ac241a1b4c75f8b567,0x56e1c62d94d8fb5261a591963e095be4807e08c1f21141915e89f9fd45792e12f6019a7577f7653038e1b9ebc20d2aa4a5ac8c3643bb4ee522f0e0b01a6ccdf740f1cf601801b567b435d3196c3f97e112f1333fe86d07907d9b4172cbca685d6ec9613e2ddec8b4a139eef47ef426d3849b81bd1015521784b693722c672fefd29fda7460860f3ea419dee567,0x175303d3a64778d9988cda84c1c5e5190efbc6e9a9c3fd301faaa93c2f00754e01bb5f40b97f7d764dca36f27ad91bc584090d413ec504cc3426dd646cf26ecf89d70d16200c10355fd03c36ef3eabcd264403cc1b318d884e9cda024a0b745e655e8338448983fcc88e116f0b2bb2b4d04923e01f5abb4dd842477af33f84fe159cdd3ccf1eced662c13546e84a17df2a2cc01e0c53b90ee33a7a9573d99e2664fa29ba7de78555ee06f518c493fdb83cadbdcab2b363de8f13ede42b7f22555ff5bd8c1adff27882bc1dbefb3ca08de92da7a451b41f4bd0584b84156fc93ae5b6d89a7ee22739754c38122b9ad3cfe05ea9013334b75d7273b76370297d74f5dc2a4bd1dc5b1bb92c178c3a6f990b1b1b08c5e9954991920d091164c8931756a71bb0abc02934f164cb0c0fa40389575f4b921f8c18067,0x1a0d22f641d1b5f569338543256adac22ce50ea5fd9d6a6251b057cc5f4bb8c78bf86d965a30d9270026024518be0356931fb4a1c5e1c1aacfdf04e32297765a67d09edcff443853a7bfd5433ae23dff69e33eef69429b95201e0eee6248ddb1c61be1685ce0228cc4bc2f9b92578d5fb0a78f959efdf0e623fdc7051c067,0x8b27f2172f13666e8a6879b8609e2bf6739dd30135d8d03c05350286c7bd16f5e08312c8314aee39d8d2fd9eb55973dcfef4c423b5c4106583348e3c8396e5a440e8abe32b1c7573edb071e9a8c747b290a21939a4a1012bbee3075d38c99d22e6e042f61a4c149f08a496ad19ef7fa0d932de4c7284276c625cd2e308fc2cb30e93c8b38a4d93913498ac285e9de0d7411a50202056b78eb96c3078d471a0624d81b3f202db319f4c5344fb5b154f4420f43947f1bc34085b6a18682715af458f,0x1f97b39cb9724ff62562d7abe4647e2deb74eb4e550202566667a28a908c0d310804633e9cc526092ed9c1f115e524d94f7a124349a23bf164c6953b9966b17fb23b8f,0x4746beae203e348628dd1a69313fb62da7cb68ea3ea8c980ad883c233c650f7350059fb20fddf9945d847a2c36a92a157cfaea3d15c565440a6cf5ea36daaffca91024a71c968bfe2bb8f,0x4bcfc2d5e03800f]
  | 24 => [0xa3f2dc810a2468866daf0f3d4be292d43f56e0a7bead67,0x3d9eda310c0478bda9de9cfe079767441a040c85be53d3fbb23ef9c8a281f19df7c947cdee1e4a8723c4697400063508a48b330bd5755f955426ca43b49a259342f112fa5c0c35784ba3748d5b960643b235d072a4ccb26dedf4b521d3a0022d4309cd930cb45980f5a2f3567,0xe27de7121d3a6e6036b3aa58c19a9299071e5665d9ae5d63c030fd3c3bd734d4445907c33924ef2c51ba6d248891332ab339cdac938397f0b89e6e9fef63d6f0a370d8f3d6e574f7c1076483b5ca5a874bf2d52d67,0x5ec2b67cd7227c55b407c547866b64fa55a43403a090e506b5b310867a2220f69218f2f292df77a5dbb61665eae9ab27701106fa1afc1487361d8c8cff586e4b8ff60875f3cc22d3580ae2b6b96cb5eb9ac4eaa6c06ca4772752b3ac5849ac6cfaea8aea19ef59993f54481622f42ae7e07f972f85f2ecf9f39c4d30ecfbdbae5e95042e834bd688be036a8987d858fd04b459a9911eeaf88d287ced4fdfc048873097d7bd6f5ac19b3ac314b5937175d5cfb04f901ad239346bd9b1f7a8a97992df7a2d549452deab677defba58cf96f21386baad6a96a2d1305fd4a48dcad722cbda6ba9346b567,0x7a9b3e3770fbfd528b9d915c6e2157d3ec156b003741e6aa9fa5ebeacc5000390736dec24b59d1c0e319335dc75a399ab795862b36ebaefbf8a4ad7e0d10c34548dfcc9f559fe9049ab92e802d6022912799dc6cf0315011fe4614454188dd0cc2aa16a0445db4fecd1685d5b7b1b5e486b53485e8a5e1d3b3634389c62a6bde22651fa2cf478714d0f538d1fdf0bdb7b2e567,0x41c89bb2d5f543ba3ab0983bb7fc8c36c16431e2bdced805ad2d1141d696337b6a82594c2c7facf6c1f899ddec582b0726b162b1e30145f084d22d89ea79a10250d56a63653aedd1f082036b288cf5d4728bd2cdc411acd9071c9e49434a88fa5d89a78860b206723a396a6b91b874dc9427bf2d91f430395d78104962da9dd4d275527158229e05aaa5003ca47930114557ddfa049017fdac67dd0729f292a3af54de08bfa0f83062e46503b1ab280bcc6ef52993edde78b64187d5501637d5b4e58c95e5fbe4c273dac00f5666ff66b4eb9094bd9a38ce6f4db081d01b1d023967df166c6e52b6494aa11feb09530574f6e057dca74785873a9cb8d40910cae51de914d84e5d98fedd60f8350261d776014dcc84f71ea0d042627071d1d826365f97a0915d688afb24ac3b1d5e5244de36da8a8b4f3053854856ac9f168b88dbf5518ff27f30d12bed2c501aaf67a1dcecc9755af3938caafa3b4cca4eebdec30525567,0x2f715bec7ddcfdae7a82f51320541fce273ad8133253c07a141dcbd0d1d635ae3364f69d3ba7ac8eb4447814b9902510da5988ed35e936d92b67c91c1a3eae3e8811998a6dddde5613d980834c7315a90e956e5cde9e51c7fc4a5a378d4a0f37eb58590f767a26d4695ec17a33056af4f48565498dfd633d5584ed1694cfd50608bebce9a22494de1d6b8b6e5925ad8666e1567,0x17b7e2bf3ca899e7706c7228ea116a0f7ee86b64dafdbc78cf35897d5a9c097fe96b6c09447345c81fe7d02a5288b071969aae4928422c753688c7cf539be87764415c64d7a706207b3b8dcc0647d0cdb990d3f188ec6ae9f32aff79a82a6f715046baeb6306e3a3ca7a2fbc6c2fbbc827296f3b12366df38ef9161a39c79d3694ff2099fe8829976f5a305f90f7bdb072a8f17928d08c7bc9c0fe397298c80acdab1fffa396a8ec3949803b5ccd0838a218d6cc727285008513071ae2648301b835bf09e1f036e255f0dda0f1ae9936343f458d647ddb5bcbe5defe57160d16fd33e3740331155547,0x26aeb49b048c781d3576742421ec9aa7c36d5cd186c946eceba3c14694f5e088f427739f6ff360f74d28ab4ad9b1ede5c0bd887dfc691090547e847eacc62cde69491e1677aabe42f20131a98161b4cd6a3d995b98f,0x16566df9d3db2a733b9ce25727124cf00e3d2da0d805acdff7e8be1103cd523e7a922f2d2438e3b74c2626cdb5434a6d94bc6da0c9cc2be5c6d63f3f0f76067359c0f5c346f65adb559ccaaafe80eccc0b3190761f7a71003d2b9775257b78bf7c50b40eab6ee425b2ab5fbb8f,0x3f236e60e37bf7294f51e9ef0900fbe7baa4ca9798fdb8f]
  | 25 => [0xc537db3c37152ece4473ffb773c6d5c986497abf563ef943bfb6ffe0edbead67,0x8c8bd5134471ca96eab510d7f4867bc7909d020710724ea3550eada91c53bb19655bcd5c47151c03c6f067f300579f8e56715fcbe1e563a543534b7c69b5369dcb1c16e2f720e387484848b3aad8ff669759a01c20cabefdc2f23ac8637fbf28895ac927e431ef27363879acbe793cbc4b801965434efea7624f03c939d55ed567,0x18e8eea4f6fa2ec1c97af4ce571fc53d1011b5b93693b1fb4676de702e5e949101a851ae882da9ae70a1cba43ee2773716f2bf209c015f325e298fbfa5527488cbd6e79eac169367b7879fa52c3aa29959840c8c0ef7e904e8c3ed4a9affb2ad67,0x22c5e5c89b92bc970874bb46106b41c2968172f0807d959b4d62158acfda53f29f9aa95642f5b2af629be47700e17f1c6a565e9a0e42fca7f2d17bd424a90afa4047ad356c16b26ed99248c0b49a5758c8fc90ef7b45f5659c5efc658dee53fee4b2a9097ce7f018e7c4c7213be09a2cc308d3eda1c1e298c8c1662d343b8a5a608118a7132ccb603d696f513b77c0833df1be5452525507ec1d633255ed6cda3e087f22c64f7e5d19c07438304b7398bacc0ffa4060b5f7b4fbf0aacfe05deb758470093aac3ba8292ebbe2ee099e36038f1382ef3c5d7671fd681abb6e4a1f4026b985ac392303b52663443bfbe83b8b75f02976f0d1e8a3d2b2698a075dfbe9567,0x1d9f2c7b4441393598697bc9cef9f5361360912357d26eb0404bb963a0188f057998d70212afd4f39c5aad108e971384c7ba8cb04ba1509beb8244e1ab6d330c55f15969bef74fca1f1c87104e228ad332bb8abc921e90404fa719dc668b0119f14871929637b7537f9a82cdec9b036f871dfd27e7432a35a403f1e762b20ec0658bd03b65a604bccd55e0f812c49e0ef23d9d8ba379f90466635d4538cba036567,0x928127929ebe2f6d357797fe400df6c8b6caa1ff670b732a59d14cb56eea3b68fcf6f6843474443c48a2d77874762ef324fa1d170d115f0c793436cbf06ebe9b8270863c0c6f1d7c369bdd128bf88cf9ce72718a2f526e4a5026a6fcccbfcaa4f82d65bd8f3c2ec4dc0ef4002ca28535d16cbd7e8e948e91d122922386d5d717a4a161856fc3994474a8597eae597524a29e14a4c1ba14e4058d57fdef0d3a7c44690f87844e050d67b5f1ba42a03fffad9fac74073d4025a98b5bfd8a00a8cd19fc9a9bc7e250cd78093d5869268d41c99856ee4e55979cd4ea597e931718977ec75b0f1f007b301769da3f18fd4ed3f9680a596787442ed8aa60bd18a23144943a41ebde16c8644c3d7667f4a70bd9f303cce10d59d6e5930f6168574ef782dbacdacd67e1cee3b2a6fff3b9e2cd9fb8ca2618423548ede014033a9c3fc723c021789b1bb718d2be9cf7df91f34a217e5d5167afb419893058522c1d90aef1e820ae503756bbf04c68ca1539f5f85771f24851ce41584a716780bc7bee7a83b679567,0xb1e368f8cf46eb60d25a1bd560fdff8107bb2c8b2a99cf93fa703b7666ecbb866c8283842491206f1d456f81eeb88930125f25a10e029fe5ed40c1bd534482d2348173485ac3c8668c30f8ea74b93d315dc93fb36090058c2397f487212a9987e0dc8d81b18977e073f5f58177ac1c408bf83b873da8c01161055d0d5d1109fb7eec2409751a58abc16c217aff2fa8abf0e8f2b66c7773f6fdcda8a7c20c45b9567,0xe58f2e63f314f6887586c6dde7efeaae505d95fbcee0195aa9186a97aee929714807b23ca85892bb09d3c2b72ae10691215c603a8222f164dd8a15b39d97a7cb15014b7de696e23e2e63fcda2a07f4f759b9be3ec5b8dba7e11ba1c7454a427de0ee8951ca7c5e39d79baddd7f79ca26808455fc4e6ed40fab8bd82adb83f5905041576029645ebafddd68d655a9ead1a5d322f2155d3f49c0de91e1117ad218b18da53315133616bb5282e790c20f503e1565d469a47bd33f82d4aab4e5375bb917f84967b8619dcc58ad96d60ebfa6ee9c44c9998f780d5be7fade323b9dc7a2df09b658c21acead990646b282f46631757c1a531a3a216216255e558d1ee54e567,0x4f1906854511aa9af4a7792bf384548ce504e1dcb0a148ba76b80bc6670fba173770b3f0f9181dd047b06ab9635e5ade783506ab6681571810e796c9413e936ffd6b3fa66954a122d7fc3cbeb7936ff4ee56c5cc24643e248672bbe3eede55bc8f,0x118142fff5466cca2748e2d69c436288bd8f89adb57071b341d23bd3ae679fcc56c1ecfd8f6a884729e9b1bb7899b9adcee3253785fbe6532d40a2c9ae196227044a5b11b5e15c05a6c866724fb0752672fce8249fbf66be22c22a222cbd762d664c0d93bd6ca00fb24c531d2159cd0263884ffe705c3b2e253120832cdd61f398f,0x3ab48a6d6c50ec802f6a516dce050057f33d5deabe0da10e427c709b4c5e6b98f]
  | 26 => [0x217f7f5c367a46ca3ea3de18a4de6383ed386e296a926ab134e1fcdc8b7f5047567,0x10320a17aa1e8ad0bf63446a186a2c6e15f281aaf86dd3d7955c27d42988ba4b5a10086a56350a6f069061cacd7373356ad67,0xec3b4ffd618b7c28e86d66afd8da8053fa8d0075e5df664abdb19a51d97250e47845240f3efd0f9ef4866a89c0e13db809b9f9df3f5013feb3bbecdb3fcd254790c554a0c8bda1b324478afe4474ddeea659942c1deb374d941534ff34a47751a3e663c9ae2321f81e63e979bb712c13dff0f891513b9819704237b80b5ccfa0a4944ef80e99e553f15edf9f5f9688097ba6f8ca4c7a9211188ec09d7d5bf588a4709c943f17567,0x33ca4af1191ca945482250cc24589155627645bcd2857717539a7a95664886af0f492bcfd5b8d1ffc3c8093aaf4ccb899f7cd04abd4a5d0978e3b294c4f9678a16267017782aece90dfa1bb6f98ce420c2402365138cdd2e13eca24f93bc84f5030982ade610ac81e8ed6b5393eee46f31ca3b2ad67,0x139ae87720e1f5c226407930d3c0a47d73b28125c811910bf7c1e6a3d5efe16fb6d3b2de05a90509367b771c6f1d83ae80f4bc2cd2705403485de0810df5b41f1d82a909b4f7d8dfd1ff7180d7e6e3cadd32047162f0cdacbd91522575781405cfc49aa80c0c91fc249e183b4d11dd780700cf232b08d2122879a49960c5ec6b1fea5bcfbbfbfa74782cdbfef03ba3b5db6b528c435e05474c285916d39009db6768832580e97a42e0b65435f05ee721773c0cb7afb9323a354c465150b04d0015bdf429cf4a03c5244175ed952ee45eea0cd6962ebfaeb6385989c475c5c7ab406823e10c318f5bd9c164418d11f3510e9d3e74254c0bcd8f6555933da3ff47c2961555d2a566224b14ede6fa01e168cfdfbefd03c61929039e77b788705fecbcd76d6961dec6f001eb778927567,0xa50e03e10917fa68435b324457a506ef53614d7293575c0a513947b8c10103f494d4e6684edabb8dac12570788a40bf8cbea8893dc3f38aacdb8d695975241f6a673c66708833590af2cf9011b129f03323cba6ff00d6c3edb928a3737a164d65f44746dc1c35076e0a62d774793f4bb2c329a9fe68c879d1fefd54436df838b8f44f776674ee6a25dcfb9027f54d00ee123f58e4e5e7c7e981c1be4157fcd11559dda69591dee40e628f026156593d835d734a8e5e036567,0x2d52ad8e6f3f7a5c6f2441a1a81a42bd0270898e75303f619b16a2f455ee92f9b1c801e4af55c9cd0c9c4dc2802b858677d7c53befe48a34262d5700ddd374b24ccb2fccb3fd7aa3ae996ccdc1e540aaf31ac0c274ff60df16ab6f49dd95c7148ef0331567d9e8714cd49d754aa2eee442d7b9cdf71492a3e22c8142643cd995de541759cf3fddd1c242a4d64f07979944d786f65351d76198810b580742c3a402f1791025cf9e88f0e3807813e5bf2c5f6ad39d75c1378ad0617e5514412567103a2469f4f9e3c5f49853c813dc2b377c982c1e5ea149638542f621ce0898ccd61b3db40609d648c0e5492ab04fc0d84bf821c22a2115b87fe9b84b87846184c0694f68d0dd6e3d069e53c6aeff8017f3a1471764dadf2ccdbf7955b25dd7d870e9aae6c6333124cd96f588065d1236669e76b754fc98d92f133353274727e2c9abd030e728fb56b8668bc410f0bd1280e83cffdf2031d668c37841d501f30fc37f3dd3e2037b198415c5eb9c151806a18f77bb2921ae45a0f48c1dbb57ae5f211bf7b195506577acbdb9261c9bc5540c81567,0x88edf1696b12826ef009914bc0e7f4ceea168372c1aaf4d052180613a1b7c647af6945f84e0b401744bfb4e6930678f014471ea30eedbae414f154c6480a59fa608b45cf8b1bef1aa36df4920bc697c64328b6514b7d1e8585f8f0427e0bc72c1b3a3eb3431266da0e57a29a8e356c38b08d1003f372fc647a8f5198e0d6e304723ade53176d65e38de0c30d2f1b0571d602edf9489f7aa31e1ec96dbd8ffe931fbd90e7bcbca567,0x538ffa1a12faf61b946a45f85e95fd3bbac42b66e1ea50b6b8b1541c0c65dc456dd10f45ae94227061d5510da65ef4d1d97e489ed79435235294856ccfff8c4b79a167df0f1be6e54dd56a8941432e6583a5b8520458396d3cfc8c00d2b19c7ff36c3a0804f1ea208d3ff4760c53013280929c1a1f39d8e6cf3b8450a2ee3948ecdb94d59461bd2e955e2ddd016dc3e795b13077512e222625a6c4ff060e2c7eca1d2528b7dc1565432e8f7a49a341b198903ef3a9ca959f60922195a465278f53ac5ac74c9e565dd768b286b0094fb611cfd8b0b2715ad12386a8e4b89983da8f128fb9a35bcb545cadfe7381e941660c12c0f3b82bc60ef860a693c1b01a8cdcba49544bbce66bb5e933a567,0x2d25ddeb1c9d8b509f48e40ca332b491fb8c9d7a845918a60719825efbafc7fd8042d7cb24beeeadc625608b8ccaa72ee6ee7be0ee9615a595bdecbc0c2855040f1f10702e47ac189eff94e9e835315be9a61717ccd67e22f6853fc63017adae63bf440be7,0x873d3cc93eb243ea88603a9080374e8e6d4def471a63a82d96fe19223b71b5caf671cdee12e19ee0d7dbbd65574c62b78eea2a29d8b8f0d9774b9f2a52e1a9e3b8c6783f66efab07e7623610e7fe450c3a57e9dd040e3aa96b5e1fd98dcf231d57b65c169a2b3083f960b9973203488fb1479639575c6a54a556258d684094e1c886bcc76b98f,0x6ded1b61db7fdae3dd8407d3c5332798d0a5531f4659331206e4a2b11ad57a3b98f]
  | 27 => [0xbefe5b40f4eaa03f3f61aea78d9c9972f330a729c002d60ca807811a12f8410ad28d857b0c73d9b3220bfa489f15a94e18995a45e5f6e38a682ed97dfd5b8ad5a5d29bb799bc935e754da4dee1b4d09455f97ca50fd917d0c37d1a6caada9108c149f6286d33932566e71535b8cdbd2cb89ceb04a2f666d188e0f3a7aa65aa5746c46534734a93665f538b1570f6fea05534bd581130adfe7801b7d9cb4f8b77e9b5675411c7afb288496a5101cabebcb48f184a88934ab0ca853164e8ccabc9c245969d1a32423eca93eb4517138dd5951e567ed8efd6777c89c1debfa3a545e3dd373dada7e6c8d0c3839a12563654d0476a644bba4e043c03352d3dfc183679903405c1fd8396592625d1f336f8fd50113451d4b7a5e88ea22f254b27e97d2acf7148aa6aa12dae410a2df5946579098ec99cf07fe901c453c207bbf2b991b631358b4f28769a219062f31d7a743aa75a94174f27b2b4f8d460fef017a94ae9e19c7c874ea3573cff7b27f567,0x21d0a58ecfcaa9f53e04f38e06fb58fdbf4d3ffc9556fd20ee71eeb3ba0829e63d69cf9335ddcf859f6f948162a94543b79f1dcbf67b1c2009a77ba8c8ae8982c9efd2e1b846f0046997aaa5ee839b210c9d99cf41b29b50a0e6bee0569f7a50fdd0dc36145e249d61ce77df38d830cf5e68c2661e236d155fd1652e42c0c8727c2c981ca36b5e8079a2575a1d892e1da24b7f047206349aab79a88c9656146f5d76ca7dc8bdf216cac70f7a19c2754623c183e5f4ffa4be2ebdf74f3ec537e91fe69cc980bb963ba7f69b03ee71193c63c5beb4717047b76567,0x3a60375b8fb5670f3008de61815ef2838ad4debd69ceb11053569c65d2d4e6bc92fccd3c0e3c279a269cffdfb9b95ba0d049b2085119b0a63a27f3a406b8ea07d880abd9c121d7c734020acbe5389451cba04ff58e76d3e840a0269416d11a57bd53e57bb2bcfd26feb52f2da8a0e8eb31d6790f475c9c37ca34ed5cec0a9aa2d617b488b1e361573883b9b0ef350753018195e01e6a75c92fe2280d2a939f0619c457575f3ae3e3439adc22aa42614b00b96633db4b10193a9d9f99ddfd0cf7caa770537ddc223cf36088d8ed6a198282b8d963ce93cb738ae9b4b7198ac2d32f320e8a60232a38eb4ab6aada9a6cc433556e234dfd53941d570bd963cb74497ae7673f9962ffcb3ebda6e572e6c4bd4b3f94acf309e947af61480376d352096b2b708b7651197a9e12182cbfd6ded1f30f17b708b3ac6fc59a5184c955ca469db25592105f65abc61783c0b67ab5da3a5d1c73932af58285a50f5a7fc168952ced79aadf029812c96716dd282a4fa8806085be2d2f0b52945742853a0452919a0ddad8ab523653b060b22e6dcabf5a567,0x1ddeb991422b3b146f087c9708bfdd82eb6257fa29129ff9cff8e75c34db6ec9777ba3460e8df0468d49455a251be1c8939538fa47c7a213b928e0ec62105c793cade42c1f681f752a7b965614c6f0cd04a5feff2e9d70baf112be9f733443cd619e7266300c7810a244590a0de93f9e7bacf6cc27f4e220ec5996ab5ee2646012a3ee0a1123c92ca3d3ff8a99ede0ba4c7a12221d7a44dacf1321be58e6d5b188ff1089a567,0x27161e4226b18c47d5c0261f3f91057debeb6ba9700a5bba7129e0ca8baea06b78710cf917e3eeda27e52127daff2aada2f4ee47066171d044b73f95323e2b63df542983d2a66a72b64810de05f689d4bd1b4b6edc60d3581e86703b61e63568a4ecb7b2af5dbeaa4e677281647ee764b47e5cd81d8cb0a806da45e98cbf042407448b0ff10677b9b8144e1d1448ca79a08f3c9465952d4353ab0336e3e831fefd8ad9373c025b1312ed09a053d52e7c90c333c118e5543ace1ecca01454bdd81965b6cbd7c83aa02855027028ce44b12bce7a8720c81ee478d85e46e6a3290e36547a810da5bc88ce7c561348cfd05e7db9674d17bd7a62ff0d91d34704c8cb20fdc2d9a567,0x6478dc4d418a5049ed1a080c47d8b2141852186e575ef6cbd45d3f75981c87aadb2663a7908a98e5e0aca54f819d546c6c78e6ec3eb89d2b607e751031e825f1cea36e0871d9f381497dcbe92886f8b733239b0f8afa22ff0476b10fb8ea0be7,0x162596d857f0a094278e9528f6fe7dd8e8f7f57be2bcf5d1337ac2bce975a7463ebc065802785b7bda145be17b8476203bc4faeaaf0278e25fce5b8ba6983374343e95f52e5decfbea4221667c1281608126a32d45394722f43ebc381f7ef627ad3c0b9fdebde8fa47d902392796c50cc18b3e4ca5bb2cb1bb98f,0xa3039f1860da12148abbc8d0432e5c016be445c8d9cb0e67d98f]
  | 28 => [0x24abd1852b8968e85bc4bc6df5962048b72ec2e398abf53e3b539d7c666564e9eac1623c51fe06be13f9065d6c08a1d7dd149b833a7b593dfa198d4dd5c767d5a11192476fd95bff9c073e2ab061af4d170377620fb25e1240554906d5a7c41b91c92d4f485ea3131ddf3a3ffe2200109bc0b0ce861c0dd67683ebbb89068ba217b00cabdfd4beec0ce966826805f4e2f1195e0f59f520e9f7a9f4a8010cdc3277c7d6e7743d9e5c03d90e732a2d41409f38634ac2edb9a922d9d5b8a141a7699548086f76d9ae9356896f885413798ce03a20804fce24478bba275181f895fbf3a7ccbf8687a2e676f6567,0x4ad2bc7627d00aa4c27471cfb4a47923ea900a046a9c45326976a8dda9724fbf300cb871b0764613e9e9dcecae99e5456cad02e839b15bf9fd466dcce202b0ea32d6f9843fac50c7f864a6dda98e7703c8f,0x3c6cf7bcbde972b50ca0741b1b2176e94464658cce0f035ea159d899cf1613cd9fb1d6ccf5d9980b80e22e9a480dbf0243a17d854b2b14ac7b0a39eb48ead0cef2e3cd6add91fc4746101dc966b3be76fb1fd352e858d09c9b98f,0xe663377bcfbfc47e0f]
  | _ => []

private lemma check3 : ∀ k : Fin 48, 0 < k.val → blockCheck k 3 (cMax k 3+1-cMin k 3) (proofRows3 k) = true := by decide +kernel

private def proofRows4 : ℕ → List ℕ
  | 20 => [0x395c94ab61403d396957f1228d87feea43f62dc569f1ebfce667b949459e51918e24e9b6617f54f4b49c1155ea7b28ecf6c2ef81f7f5f2be,0x53770296a16f65420c91e2a09808e8f6081916a1c4cedf0d449cd853f8c308cbdea0cf59e9e81e15982d36484a38f6e335b4f2a0b905e521538bf06b98b798]
  | 21 => [0x384b7407ebf8eaf0d7ed6a0fc0aaf65a36a3a82f2c9ee0cf3c0ccc9c8706cb573d1a5375573dc8ed597ae5ab73f81be1e03cbd2aa30c9ba5e28a399922415c9832334934eb39a793fc2,0x5a0b9f4aa687c02af23d607bdfd9b4eb281c7987e428c6385ac6869851809d8d1adf4c32ce0e1de6e3f1e218238e0b08e90e71e0ca4b2eaeca82d7670e9ec6507c1c42b7663522a656f,0x275d580a7b2371377b419666c26283b4493eb9057c32905ad33b66c3900c0cb9b95ce438c08c2aae885c288278e43097c35e2dbe203e2bbfa6a22956d6de9a02fe85350ccdc1701a4533b5d1847f396b2332df55d23a815ac3554a0e059ec228846f3a16e6f22fe376cdd3f9532d38cb39224bea19ba1d8b0d83dc9d41e5c9f8a994c238018c887bd3f005d08b7fd777ff68d6211d721bbf713249d622e1ec1da45f32759480c02917ee6cb7199c0ba5f2ee9532938ba362f568bb4a81f065f87bde8642f86caf9b6b91e3decc6fb34555aea04fd83ead36a75cfeab38,0xd7e943998ee95b5d36c33e0c9981a3b92458b34adb033434a2e5ca7992880bdf0e65bf9264ac88016882d79900add4194b8e9fccc5178dab2c00ebd221848d81d9804b57873dcd957322783aa82c523f328efe79d064f1213be1c619523cb6ee93546617eb86da1359ea084396f8c1398e97259ccfb33c4e11edb63063e318abfb5b22b880f46819c04f1a3bb2fa61980aa2be]
  | 22 => [0x97df8a514455bdf4950fbfeac2fdc0,0x14f181e6152515dff268eade552f66730a6646e20072fc92685bcaf97b14ce7a2315ccb03680663d32007d37101c91c097b4ec1a0638bb829de73a6eaab9bc4660e2a7b2bdc9b3a7068a7824dec5f1757e1aac9db93768e86cbd3639257d512c3ae9770880441c53efabdd70,0x2a8fb14a6699f214f80b6e6aa58208d346fa625e5a6c2f32fd41c0b74d66fef7000abb477bd180f560719d212098c85db7a51873520b2d688ceedce9dabcef7bddffb6207558f5df09306aa34e20ca92c479f33c84cde25dd9d7c4437,0x12063c92d67cedbae55bf9d7fe9dfdc4df5c61ca7f4c4d9201c889829675760d6801c2d0592644fab5bd53e6ccc57e4a921fdcb77dedd3d8d3010bb1a58c3341c682ded9f864d30fe6749691f0eac5f71e7213417f28b30a5a4bbcbc3795860fddc33a1eefa67bdb308be9e43141f6be5427bf069d2c6cc545f8bf9258bb8d5d88f2a6cb0b20d8191c72b2c31f946129eb859d563151ca9752693a62ba4139b73d80bf481516488d6cdc2cb85fa87a1adb550956f3ed35482ed147145a9acb2eb972582331cc0522d7b77af8a436ace81b15fd33ce482ccd457234d392795e7b2e0fde1050b20389db48b2346de47d9d54abdea0acac4ae8afa4c6757a35dcb043947c8d5651d,0x82d98ac7402e65688719015764e0322af8f552afc6b7dcb0a7b7c65615e8d35c117dcc17eecfff4a949de6426beb0a7329707118d710bce786ae99e409c2281af674702327a67d60119c6bd7d6e0b2d27d335ab60f2673176076a78335466e25741528a9ce15b593f2d29f4c9c1cc27c04b36740930806330de84ed8ce90b7c9717fc03eb93e4073d2e21bafd93e8c5993d8b0f3d67c5e06b75e4,0x13bb603b19f832b0af4da74b01ab3554816a68167e20ba511d3de9b4a7824a3d8a8fd7bde29fc366d58c71c8e705d8e840ec61208aa01e87685fe69d4508041a36c99e7a26e5b2db75b5a86ef0976a080638c527e3de1fe22a417c82072432e30b85eff0fd1bc9b644ab66b94c96525420386b50cac3107daf8cc352b095317dc1b490196f21146f8175e60d01c77fdbaafd40f175bd6261382f3c2ca9f42c34f0bcb8780a68a178fafcf29cb93e3d065e11a3adff0ecb72b11b9078e535e1c4b496110863f88e1d459a732125b1dbca6eb63e698d9f1c5ae7461b3eda27aa4dc5a59bfc65c82846,0x4de30f4b4c815d0c638c52a03312173b16127847f9f4dbf849bef08b8e71f088eea37a44bcb9ca197d375456e4b4f2b5f5aca6ee02e10e803dc23360776237d412a29e7300422fd6c8ac74fe30]
  | 23 => [0x390909fa637aef9aec0b0a769a05223a1252a3e7f0b52b5fb8aac6b0c459da9c928171cda8ceaf01,0x50dfc109a9d7ad5c119cb01385f41cf45a5d88b30d058dc09cd732eec8a29d7d1fda43c5888ac6d0bd8d347233d452ff87089019c26e71a65f3e5a3fe12cd028497478e58d9693a0dbe2f3317e84f29004082078fbd4a675d386ea1668cdc75fe8828cee5bbf8a6a1f86eaa207787ca05b320811575e6c847a42ca972365bac9ebeccf4825eafe5a00f947c138785bac77b82d578180e688415734dd4ce49937fe,0x1be5b237a49b8a52caa1f8dc764d5fedca7d998f28407b325d21677fc0ffe3e13ff990654db3fb4c2d1d744b9525e9bffa43d30a43e19cae95fdefa201b0d30fc2ba1361e3c3576b0c8a3f75a6f3c3253ac5b695505b3dcff227c087447a18c015784e3f94c9a38ecfc1c09c9209ecc6ca702abd726bc3a680,0x59dc9bb1320057012ff940f9ba177c8130b360009e14f7ed3940a2b56ba1da68de001bd2a471e67462f8082409bd3b9347b541bc8f9854348c62fed9fcff51197dccd4801cdbeb3dfaeabb3bc4285118f78e838db0f3118d87614143398204b3a3b4807e08bb3b79ae8625b71290f5d0e127f2733ea47a76d638615767580a42097e7e714875e8da071ece3b268ebe0392dfa6bd9b98ece4cdcdef2d70976002be97424b692164373b9c1183e3f1ec626633176874b996ce23a8b6b6ae3905275435351ff454632605610f61f9962f8053c9fc18210253b702d9e1c4b6f878440d4afa95da548c75acb6b857cd07cc8690608718e4770a14d5f1c2407fcdff8158b2d8960d6ff254bc589fac13dfa8862e39fa2acd1a257df73f516de5b18f0a8e58a7c4f8933e69001fdbdb00fe91ef8541cab49d58f5efa05c79899967a8859a374,0x2da00147b498511cfc5df530719c879e4d016a48c5a610bc2c1a3cf227a7bea80a4d65ac176de22f5d48508bea2445c9664387d855a9c8b319aa55897cdac7f406a25246d459403d9712dfa6f4acb1bd1eea8072bb1df0339a6cb0f7d93c0c78030306b3ad091786e3cf22d96e7f356e92b167fbc331cb2b70ed205981d3a4fe008e830717befd331b9ec2ddbc82c3b8945db474718b44add7f,0x7f08c894d4743a64d62e2e1ef43a97d4cfc0a6f8b723683633b80faddb3481dda9eb38ce77bb4378a60582d7ab1fd3cc70745596d3d659db160f9dfd478056545ad05faf0796baea7fd73e731016dbd594fb1dc979a782fe37781641f5c95a32f37475e3563044809510f6991abee58652d404f90e9760f82f2cc3a5a58ce3935f8e405b1de3ada99acfca2c303186da0c6450e67a3da91ec7ab8c3c7e5c6909868506683fab412c87a4e2945cb4372b811117c836b420d24e7e5a8599696c3edc58c808677a1a9939354728c11450ed0019224467cb961f9c342da4ad218fd41f8e,0x1e3bbf5a8d814b7c052543b928f736cda8d628d656ec759edad7f244806ccba8a74c5723244d716170b003c3070153178867553faa1972e343dbdaaa23d6b5072ca7ac51c3ce78a9d4,0x10044fbc961f3521d06dc91696816437bb30c0e02ae554ba85d49015ca663c4a1ee98f97c47c5ef6d14fd1e75e7e85f1448664beac9e7aaebc8726c71002aa2400]
  | 24 => [0xc37d49ecef7e8b8e857aa831b3527ea9d201b3ff684c67f24123ea9aa499aec9bd801383ed3c588c3f1dd380adbcce44af6a48195f72dbd306050fe8ccce69444ba5ad,0x5f0df7e1117f5669d77ca16883b311730f666fe09eab6b498188a370002bbda1bf89da987db006a8132050f71f2b5765e02c4bdeb843dff4db5d6afe4726c8607ea11c32308d999248fdb23,0x8d2c01728682a950581907e5c668b5b4c68d053df8b95cc765b1b8e72d673748c9b9977f831007c06b9b1238a807f529585905542c6863c87ffd197947cc8279b8e2699febfc5fc8e75ad117dc7507ebe847e1f6141e7285373972801898a2cbbb6c74e8f16cc8ef56096b91bb908d097bbaa64060ab98e07214c20c82ef934d9fd421df7b1ff7aae49768c12ba2cd2af4c8bfa81dbc92e6ff3783b77a2016deb1a85b299af2ea12adfdf6bfb3ad720820768dc237f7272de015d6c42362e6bc2ea4997c95c9c106a18f64a56530b036545b975f85cbb6c18600468c23085fea46afd666f4b3234bc036099,0x8d37d542877fb3cafff97e9615957800db391342b846066589b458dc800869c10652bccb9050db9cdd7a57c35bcb4575383283fbcb866ed464e634818a98e7685e6f97575451435a91fe20193a834ac93cb17d86246a6c777d773d68b5985b29f6c75aac73466b92cdd2b9eae00cc38cf3e7124bac89961ec16c05a7c9b5933c2a54a375494c5a063379c5b8d305dd7c4d8a63242f39bb98da36989982c018b,0x38f716fe73569f288c4e99a948ea47c46a19e88aed52b58f750e51420085eed0a329abcf213dd34fca38a615ff417a744cbd7bf3733e4242eb18581f16df4fbd40d6d5c969dc7cac6390450bda9f228499eb0b13e458545128868abbe30c26a1642198d64500c8e7a7f23e3fd823cb668c959fd52d91cdac1210755231ae237829896913ff13906c94af31df404d1c11bedc230d34c27b5c25ea943b7f37ca6bbde21521d700a73b8d1f77f1c5e128694ce61e1bc24f75e6c9cebbb9bc891677a16a27fa8b6ce58428b019de19adb5edf75e334cce6c7c83caf1e871b79343d55cd4977f6fa271a281a7f9e0dc81c114e4b305c469da41a0b0d03ade5a5a39bea003adab0f6fc7287fc37d64054fa7fb0986becead606523ccae00067654ed56ea0c33ac72a5cbce541dd595df9a63b7860649b9412a97d0a1fd2e82238b8e8b90ef1c09f87296c96ca19e6e8ec17ca3393ae6fc1e8876bb4f33744360e593763460e3501748d7d406c78b854c7c7ed50ecd1,0x8f41a1fd31c1b22e2ade8b56854f8d1cf33dac1b8d1700829fe4121f0ab7ff203dd41f4ac52e2bd22c3de286945da738034920806f8364d4d5d07c7c055b5b4a6f8218ab9a0bc4ee938a4bec8b8ebc0132f6691ef8cf1ec345f06b3e3528d373ac981a664fbae714cbac888c5d2eac014f1e9c2a62288172fef3de924277aaa22cf57944bde00dd3c599b98fc176e9,0xefe183c2885f69bcad09abaf57d8e243328ffa14fceef81230da4b2cc9af296d0bd502635624633eec87b47447fdf1ab53df15ce80ffaa6d98fa62658308b675df88e667931f15a48f9885c2965a9f88e7694f7a1aa7fffb2b074abe1421ea98fd56c71c6d5641a17c4ae93c067762c5567b68a3c9495ca7b459622106520e5aa76fc87a2239936b3781b155b9f3e11ce0b83103dedff2d8bdd9e0df33fc2ecc6ac4fc1a3aa8840f1961eb585327594d1b9fe86b865b48178d7b024b5e53e7c3668feebd566211b24dcf,0x50a1c5c148f982f570d5bf8d5e385ec23175e5c5c5f19539bdea22d2a77e12c8aef4d5dc2dc4c2a337dcb741a48d59fc09113599392497b10c1013,0x1790a76837efd9b3d92a6e8c9356f818e5b89523ac5657ec9b33e9b9da6118601000]
  | 25 => [0x20f96e73f198ba4a7b51f58b4bd9bf1b00d9e11d35b301a0eaa51941b119f6d2a5294a,0xc460f2f7fddfcaec2d7ec5bd29ea6365ebc1b39b4e48aa21431da49aa99cb173331bb56de26dac1f2511562fa23bd3ef8493e1f75b7f8f4814f976786c2265f6a1016867b7ef5ba0f36f0a0c04bfc394433e95c82ce81668f527834a336bc32b7c79eea81ca1bf589fd50a7ff155e6b90b90619b979f7eb7fc901f116eb2800b6b69c5d6b14d20be94e873db0f9c94096a793461504c726b06e66491878,0xcf2600f101cbd3e28d387f4a9ac418fcc01fdc53d81145ef893d87396d3e80b124fda4624d67c9491ab0237a514f37a9731c7e8e4b94afcd7c1ab65332f993c4339dbdc9db2ad8c825e6a3aa9c1cb5f282804b7375dc3be6bb2675b7cf7408a031a80d97f09ebe9ca9906ff656846e50971f806bd6c83add4819e,0x8fed66a69f3081b6dad4d6950683d1a9f6f9a8ee540b8bf3825c2bbe87457ffa3e5078b7d773219447d60d2c3da9c0a5d599f23d125daf3312d5d7bd08790007bec58fac3215890d33c2cb26250262b602440f9e6cd34a6c6aaa9df48487aa5f94423f24f269e5af9331f9bb38be42fd4e46cc8f2d2fcbc9d9077368a9e44599dd4234ab3dc7d9946ef51a0ceeb30c901e359d38a87d837960f5eef42ff67043c7b1ff9fc3ce772903414d8e67c961a69e31960b29ec95034ddc2119632451516cbff34701d0e578e57e1893edec9968fb4aa15b73733da70342d194b87ffcc1496806bf11fdbec7686ecab033734a37475a09407bb390028ddaa18a73391afdd6210ab8247255b5eedb5ec08c91f5f42958f7e666692b66e5a08a45d62e4e37074ed7656d4206a3883c0d825e8ec6e58032564a45b106e745e4ccd29421486e74ae5dbea89b7d6145f63ea7fd,0x2043050c6f49c2ce37c172509480654eb31b7924383b6020a64b2cc6127609fb54a2246b55336b0e4ea50262ba0098a0009cf433c9cc137611979a17ac5ee902ccf1363ab8b6b1c4f6b09ff0b5216466b70983eccc802dbd372d7861466594b107a2e48cac5cc47729bd8f38e8766bef95ba03ac51740afdb409270c51896a3fa8d71a76fec304d32fc0f2681c2c2bd3104fa8032ee3df553ea69fa6780a05e23af93c96ed5202d2ca4e4cbe85e4f261a4772552cdd4da3313002e9651299b9fff728fc257aa5e6fc4494126ac6882d3083dc,0x3ebc7f4de9fd7f34d405031e6009738a271fb2600c3cef34216e2263961e1223ce33cffa6f6a6c6ac9c4db2847ac5243631593887950074c71a6d828d170edd70efe24d32e509e13ed2cdd9b8dfc286750eb4efdb7a9ee6ea6a8e739c085e7e9d4772f35c79d1cd3eca9e925745d08bdda83f4b5c1a75bca57f3f8da369dba62be165c0fbec1240efb2b28f36357ca326e154130c59d28227aa2e0a5b9d58fa1457232af9c56488a2caca8feecaadb2651ca285f4f6b8ce6b3bd8bdaa0c36b0ef6e095918f6a0a2189320e13cf19bc58d90e1532495dae93affe4fb3343f9651ad8c774aedcfc47f236f025b034cb21eefea4769df1780e4c0c79280f93e4b44b5251aec7a311a99a20cd5fe5c4d2e36fa5990519546c5227d0fe5a17bb0692bb6f70396cfc5034ac4ccaff00fd213e7c625e489624c96c0c85d504d51b4e9c30d6fa8b00b066fb345274c25358,0x4e94ed5dfafeff073dd24f55fa5143be52f3ed407a1c6088ce2cd2f82d3520704b90eb63d8b9bf5766e328d7234184149d58d6a87ce323915b82b6730c5f4c2fac686a900b5df1b73a887a7d42e607b716a17ffa6c35195519f7a3873653d17d33a50096bb0b3a1795a91b68db29f67287bbab1c97fbbbf709663,0x17d567f52c6c62702afcceadffe78c20c4c95deb0a6c302aba09d10633280d14afd35ab9b0b534563e2eb646da7c1627d9029b742e1b3e6955c07242c301acd7135bff3ea3b846fffca3fb746c55b2785369acbe68ea1a7fa5552bafedc2187fa392882310e9f369c66eedc5889a8b12929a2fd252719e600d7d86cfee0d036da36d841fc3b04b48d36d79951edfcc765d475c31d26cd4df709d0ac65e1e,0x5a549495397479baef0bbadd141816640af513602c29d697f311fceec545cf8ee46138]
  | 26 => [0x7d7661ccd4218158f01a7a0652d50ed1c496033c3916b15e16e647ce51aa8230f7b5847299ea7b1eea3de7e989cf8dc20adff39262e4476eae86791085131fb47c3f1c28d479afdc70c9a65a68fd573fa81e87493ca31462f7cb5c,0x85e30797c3bf5c3aeac2595569fe4a0ad1bcb1c7c1b9fe390b178d4167cd1ad334cb6b9d8c47ec185326a6c93e5ab414a7a8a8c32127f886eac3c52e24cdc542f365aa6384fce5ceff9b56d3f3a1fa319b85af149ecbf7c1a7f510,0x768e7062d1f3e398dcc6877519302d98326f26365b35da39b9b002ec53e364d648f4291713c70e9360eaa7410d94d3b5d3b5bfd329e498c388eebbd8b95de0ad5bc68c5e280b1999e2e153b8ef8cbb67217e277f2f33b133e4150b0bd85175b681f2c3cccec009fd2142005467b9aa9caa176f20c94fba83856c7d33a25c28a9bfb91b5699d429a37650c9649fc2f86868fac78b6b7586f5a3c3b4301e8135c10248c5f5794ded3db7dde28335f18bd20d66cecb0d150c6cead38c81a1334f93e20988201f445dd6fe6613c6e14c0bd24d6627fa2a9f296ff9a8bfb6ae82a9f569f9525c952f84a6db68276842b743030c6f36dbd1019a9fce785efb570ba16ea15c4a0c150e980cdc62ebda916d978cc25,0xb2ab86624abfbd35c10a0ac3affa819e8c319bda52ed0301fe0fa7e5bbd560eedf170f89d1e80d1cc7f7ad6c426174efae9f4f475aec5883688cb4af97d40cafa33db51ca278bc097786f2a5a12782bb0d067436b70fa52d9a7a8b992ac6f5faebf2482135eff01d2f83873b4c4fb8d91912600c6c90402dcfdb432113df4bd826233902d917472ffb448ebbeed2b9173a6556d11bb8792be1bdef017efd8f275eaea5530892f0b701cde587aaed9d6c3d37e352e0bc,0x290516b194f2068b8b73de88627f4813c5187d79dc835b58d43b3c1a406e870a8e3beacc52c5fbb938ea9196148cd04813a70de4e151f8924988c316cd0ee9f273ef29561c42756113d55baa60f81d2dfd5f9d7f3353daa824a35a9d1ab53b80454fbe8a7953eae570fc7ca138d5bfdd0cb818c22cbffab50430944562d39ab1ccd1e96cb053a2ad9d7d67ae1b12000335a1a8df99489c5eb57d5518eb2da72e7656e048f7dd7db48a9aa3ee88da6d697a90a635afd819d8fb05732f1829726fef9a483054f499383e8558d7fb59af51990e914f04aa6a60d6c9d866ec5a419cc8ff21d59e41402b95fabb8abd750b7281633bd5ab80ad2de756bd5abdbb7d985c319db32f8d1a46bdf66f1cf8b5f18dd9c71cfe6c96d6e5ff983a81de0cc5e5545bd62434d978cd83aa06939ca12147d8eccbb6961c2f849d9084653f96869c7d495e0c524e430654f519d9bda26d97ea2c2f188f99b371fad9165ededd290ebe01fa92df7b1889ac987b1e8722073c617b7085fad2093d3a63e48aa360dfca4f2a89f9cbde3291827d01f1edf6de20bed834edb541347d6f9b2105bc3bb6e80bc6db6120f6c4034649c73efa28175bae260ef419ef029467f3bbf25a718b4f8ef3b0a0c2979812,0x918c03805582532bc60b26da099ad9f23ecd302358c8917512c3866da3ad5bfc8d975a2572fed9dcf6bc800f5135fed95bb6f781ef0ef8989dec574cb17b5aa6bdfdd576435b92025ac41f34b9308234f42e6db6457b236037a0c002f345157f390b6aa79dbddaf530bf1f6e25569388cc4cf28af2a5fcc9108dced43d7f5617d04128034272b72a2c8ba011cf6b2757eac9d3177f2eedca10eee935885e308583fcfeb7001f58c2553141e6191dba3d8c71850bad215,0x50c39674e4c586e2bab5a2c4fb72030b4ffd2056558b38414b5be178427c9bd0db12c391578b4e05429199cbfa8bf6683717b6ad005dd87a48044b5b1aa031cbe4a7ce9f94bb2e6cc9e38c58af5eaa8f11a70f8247a3247e7dcfd5132345de9350ce4936b065bb6955f0cceb07a9992a8b8f5ef358b75ee6f7c2b481c5725da379efe8f24b436522d91eca2f4c4a3501ef197c5c868c9176b77f35a0adfba09898edbd2a872560ba1f84092d9e0fe4451f0f4161fd14ff2acf152896f5c26ecf2cf7f057a3482f0ead6aaece8d085be1508e8dedfef855480b0b9d29d766841e0cdc73c0c7e113f40360bf4b02ae022f61f8d10d158a9071f5f59f65d0fa8c8dbe97be171ec944d9c1a72ab3de6247738bd,0x1dcac28a07590e0340dd588465aae3b22a848e5177bd041f443d663360f6cf7396428a4c68fee49523a796192eb4adec9fc393decee51a7fb82c9963d416e548e8c7e19f6ba20294dbd8db18e1f27e8f57301aa43ab898a49483fc4,0x1dc8006ebbc3441806897cdd813d8164bc10a3bc1721abf494ecf68926f3083cabb4a3fa89e380385b1aa231b44a04d9676dfefe3df0bfa5439de2b944dacee2aae2c6f03dea7972efe353707993a3e51e084d22830532dc4f73115]
  | 27 => [0xeda4ac0ff71711a7b3e5c5498f9b84d1d24dd39de16a715d09a5c70723fff3e5d8b3eabf8ba,0xc95ee760ae4517b985d06e5f4c2e2013fca36609d03260e8099f2e9c2f09eaab5edcedd5646dc8810ad6ec6256996d190a3bb06e8da9e52b623e5ae65ddd2b17f17a,0x12c2aa1f49e249222fcfc2f176d3c11f71e27fa4a094d1576668aabc36f449fbeba743032e4cb2fbb230364bd7363b2ca46aec0020543f3bcdf26b38a184b8837b5a21b2cd5ccb86683d662be9a838ef3fa813ad04b953c00b325aea6aca542b0bbd162a4f074ab3948bf2356e6fb712483b8137c299e814775e61c485d64f159bfcbac1b52c3194dc935caed3f1af080fefaea48d1bf941877852662a99d105037fd436ecfc05a13839232f894db326dfeaecc092b9b372765bda63a9845bb97cff27c9317b4b091bcd2cd4c84ef744a2f2e48fb7d99fe137cd92dae8e78623ffdb494,0x15193a952b42cf68d6a9cf50a585de1c203b519e81dca4fd0d59bd85a266c1366eb4b9e3b021f78efce66c06a7ccd354d408508ba234ccade8d739876673f4013096656029b16da3bba15a3170d05fbc30d9735cdce862ade88fa14615102fc01f29026c04fadcc0c4ce0058d1cf7dca9667e11761e2673cfe93810a972da09551db4903f6210e57a5427aa44d13f88998b07d4704839d25004f1ebc22b2a38c02,0x7f859ac5a8cd83765d75d30eae7f2193c31a7f1f9754c00ceee9a8901a49e723a7795f9be12f265a98bf33dd0c3a273326531438a60d053a8c616601b1ce1774a0d1d80908bf6d97cfca9d4c69bdd25464ff39fc010f19fedcc4293852028b4edeabb30bd76f8bcb90b9af74d9be5590604fff7e76dd52c60b9a054d173370e26e662022ddf3dd164b9abc5760d629794a4bb7633d970fd7af8c020d34a73e21d6232c6044374a3e8f47a686c99d05bdefc4ad36baaf8b29c16356a53f99d18184a0a11224daa64c885bb4b7be6e586030693288eb2c2b97ddc83c153bc533370ddacb4303308e83c0954f472264c4939c0c5a00f7e7ebdc242a583142712772dfaadcaa473a5f7bc2d78329036c0309ee87377aaf6f758d873f1c523c4075dd1dfceab160072f7e4c284b8dde1779ed2c807f251e07e2498b9b29fd9afdc9c485371714f25c36f8ef3d708d45c8fdb1deaab4778b2e61bcc874be34231bf1b26daa4cc3094611d20863cdfb86de0ac0aae2a396a8c2912ea13e2c137b7ec732f42b22d7eb02d8c4207050941a1c677873543ac9be85f837f0dffdbccc7733c72,0x6c6ee43c6fea34e33ff72a376beb59275705b79e1e7b66f895a9289cca4eac813a93cf798a09fc7268f6eaff5942c2ea28115e999d887ab05deb6770ead6497ad0a838853a9f1e57a6a54b9186361145bcb2947f2a7ea03507c3fe8baf084ba520839a28fb918ada19bcf4fa4a242ebb24d081b0f5629a220f71b6c3fd97f2857d7efced190c9b4edcc61763f2b822877bb01ad3f6bec824bc18ead499a72d332aeb7775637c1b4ee5beb5bae2ab9552496bc726fb1a384ae3dd6c90816429392eff8200e9c6466c7d452c3d0cb1dac74a98fcdcf05bbc23a12452deb355c773ea6b83d40a25dfeeb215becbc3,0x2fb361891e03be41c8da014e80809c40166619bd178923f5e32b16d7038cffb1f33f593aebd2d4c6ec213d020f9d5b9f8bad03b6fefd0cdb0fb1fdd35e9a4acb0321df614e55b553460c81d21e13503fcc28a01a4af164f199eecd6dbf0de109416fce40467178d63c19c2dddb5eb3828d5fc7c705fded69db74f74564035a4e1ac512ea0c2b6b8bbed8b13065361e52972193b5232637768280ee8cb8e7d6a039befd125f0ac8316772e0eab92a61e726ac6e3aebce061e2e55db25f2d8d617260136ef0d9d1e8c81ea06b29d31a0d1463a50d2c8983b3e1bef23895c07465cceae50882ce6a10dc05b315ffc761ea19ffc05f87885aa6aa85b24eea29d826b5d433419146c4ff9b8873e907025a84450f572c1e40cb2cf1f0259ab3816ce94ba9fc139c2e316026d68f6bd9e2fb5bf3e605608c52f2491469b386ef4f641803a3e451282064f6cdabd9046670dd2bb42a1f7f3bfa2f983142cea77f25d8fa2b8bda3e152e4524e40186c8eaac08ddc0984bd07838af3bb06d779,0xdf0a114e82986fb5aba73897391dc3cf7551cca96d1ad756c5b60103f45302deeca16f4bf6079ed8eb19576c4c93287ad1de9ea96405945344b6210f4e10b0992ff24340e30293e1d074c867889ecffc31825f3feeecdb1d185445946775f641a193b4e27a1f21396e451c6ef3d65577cc87e098412bd4307fa06ca6011288e0925163f6882d3370596b52511a2d,0x5980d558d8093be17a376b93c3f22e52f4dcffdb465586fd05e93437a58b3668d35b83e4e10de71deae8a24883e256ad302147f3254f2574f1749391a3b8bba3d655f207887972938c832521a0eea706b99371a8f21c6d53a91377e656522b77f44e362e832a25aa97575db1413379c4a3f3b7de0c5550a28537941a924c7933bbcd58170d1846694107a86d003bdd2d2066540402f7645abdee792b5bdd02e86e63a47909bcd8a7954c3d387e362089663158bc5d06a84abcb09734d9b,0x51c7f64657266c8a17c38e86c5669373334575224f4ef20aa4ef750e4a00f67805376142b75c7e5f2532b855d50537a]
  | 28 => [0x136d5defe60eb9562cea5fd5c7642d1167715d18a0f9f7969b92d6b97e6f93fe4d06a6f42d70d5a0956fb9e407ea1eabda7147bb7d8ecd252e73896eee9e6e7ff21558047ca2f19240847d1a39841268dd60a959460ef7f1016ea24c4d0cf0cfa894bcf4f1fe62d9b0d62267c1b09c6d634a8c5ab0f07aa633766e1bc9fd631722a45cf47d75713213144aea457273d6ab36a2693f8dcdfaeb5987003f3dde974e6a910feaef81dfc203e7fe6680cfca042523e04fc92c47d8ea50f1eb26a544f2308b298,0x783faed8615934ef4394ae29da9b1d2eac8f718de20b9d73931346abec6b8287216c36d527c0c9097ae7b5e62a0b16ea2e7159d7b6e186cb4d1b43aceb2d26be2a7308a3bf98d8be353563e4b41e265354ac16015587af2b498a786c4afc57ce240d776ce3b25992956cccbb2488b639ea9f00620c33496076dd2452baaa3babc328302f2d137014ce756b103ad17dd97833c4,0x17379c8359ddc65f9e941eb3239774d173ec7ab9ca9d5086092926dcfe1e377bf6657cb6430bf5afee7e5b2220b058b9623fe4c17eccc21b5a971fc953fa06fe10b2aade36c96f73cc2f3abcba8933384b69452439d821c491de3c332b180b3eb2c0ca39f6e9a3e44b46b468459a9a9fa465a2d45e7364b4a481d10717fdd5e270cc1e8fa1612d7e25b177c428c9c79309cfcb0b1514a2d879958ead43f02df0fc96e8c26594bf0e8b4e3e54bc44ec0b507c489968a070127c31381c8c9088eec9ff5d47235eecf37c6c2520c0fbc560858926fda3d5417175343076f93a8e59918c271a2170906fd80d8e47e0797b190aa99da28db7d416fe287c648d684bfa25c30e89a7b90f670f3028e09a13c91bcf326802eaeee5023741e82a79e3b644bd6ec50b5c8481953041bfb688ce99a4fb49723690cd9c0df157e601a12f0a2ffb8c09ed83943fba3325cad1e4533375a2f5b219d8b0dc6bffd01d10ccbf889043ff8f7d752b109805f35a8ab93c5858d5021afa67fcd50dddfae8cbc6dfe0dfa9b9e4cb8774a4a479,0x398d0a1be86aae9ca4c5641ff33357476ea5857b3c4bebc97cebc6b2a5f0eec83e19ccf0a8ab276700f6d949aed7704d565eb3183fe6ecb4ee1260f83bf6a1e3d32b6f1480e2206f917c7c6ad2c091db787142701719584b42d21e37ccc477250453d2731d1a7da5bed3f4b0f08efe0b3b4617f12f2870142b55cf0ae4425e4687192e1b5c9be74469e2a5648c788f3c7910f0786c7989b44c2c85581fee6019542045c4826e3010d9bdb5b6cbe458e1ec15db8c28164d8c0c2b0371d7cd6f772fced674f1eec03ff8ad5274df521a81599c69e9e956307ffeceaf8af8342b71a3349e9b974dfc7a93955c32ff96103f7ff49cb14da,0xe5baefe783bd80e372668c1fcdc5b2faa37664c96d77de1a65f9b9c492b4946f40a3b314ab3f0fd2ca39c799a10420476199126093009c1a07c7e1cc6283900f04aa7071a964bb31809c7c0e5d57015e2839882f7d369c732671d03c878d32505b7443f8f10c5e3042e4658923501e142042449c4539bc37cf23c79f8b0890f016ffa12d7937fe06cd6b35da8cb910a78c1e89aee2b5e7c080d74618ce81f5e0a8ab45e40c2f7da7871ed7b007effaa2af79ffc001d28eb9fbea1385c29b96afbcaf29a7bc2db0f65d6387acebdcb83470bc5cd8be38d404df3c906a3f1c486361d30d6eed50197783963ba3ced1b86b6cb4564a6478dee26098eb6651c22591c4d45f2c0068bf9aa764ac7efd85c2aba3c690c91e7152160415da27d7401b5a51b20c69896679fd8c13f1dd27a284264879a4676d92a00707da81e6b6640d4737877695b9a696a77fc816c6cd51be1e2244afbba9c0d32efe07dbfdc381b6adc0ecc109c58b5bf6cb259bf7c2adecb3545aef235f96476c86cdcc84ea8b44fd284dca265c7dd9ccbd917f1f728ccdc1484f3d0459a46dd4b25b44c2f0dbb999eb7e1af14d335f9f135b489f7d73000500bf879481dbd3c994f4904272fb80b081cff26cf3871502d1de11fc56e745d97536df5ab770822,0x2bdc41a7ba0cc9c18b8aea846640359d580c096a9e44a3ec598bbb62cad6af61fd7cfbb672c88c7f9a68045377904c2522334af55736ab662ae99557943f0a13c0151ebf493ebad67daff81aa60bc913ab372e0e779f22ecfd70f4e7dd176bd3fc489208221ad4a04077f314dbcf4f892530d4f69ce2fc7ad5742f479c74395f10dc320d7080474f79c8a1d5bec81e411ac66a106a6f1390d785d3b5a482e1101447551de147c91000f1d7289cebee357df908686258dcbb6e743c,0x1c2402721102f7e32e904c5484c4ffea43f8fd7f0febce2054fda605f34ac89c5ef1d5ff1f6dcc7906ef5c742119ec5f03c387faf4132b3cf7ad1c9b1af19283c87888167e8d7f70ca923038ce7589c88340de729b7c6e9193b73b3c111a8a3d51c320def9b77abd195dc10497a44965e755c0a502d7860df394f4f109429d3a7f3283b2ffe3bca0827ba93e0c50f54a8c7adc8c259ca32d29fe13d599b4f8d3e6288bfc2c046d5e46581d4cdc11b23fd8303bb2c796abb5b5f336bdc81616dc4e65f0aefe3876ac9d3a3bb18f9744418ea600a70d2082fc8edc2843879a790337272849d0fc1e952c481c3eadd1f3aaee653914a98556d724aea921c975c10cddb2fef1ebdbd6786f4eed56de1736d331c7122,0x21f78f7198e30e188c03a478bbc8bb0a0bf620e082396b8317ee439f10a9fd89262f30e093c9c4e44e36cf7d95af1aa21ec9fe731b10f00f6b1e25c8bad65bd9e185bd75727994a574edb8f29b8c35af9a6a72b591e8f9aae,0x594577b4131fb0715b6933f21449e1483add9da07bf28466f16a9932572b2f121325c4ff8667d0194bcbd8fd4948ae047959c6d03c92eecf9587e1b78f9d46f55b59bd5f099eef4f13b0eef79e625]
  | 29 => [0x5fca6be80cdc62295dda39f96dfa5fd32dee3cbee4aea0e069885228368e554870d3bc0e92fa8cda0ac53b00a4c19292e88bcb5c23462eb900ab438383c9f3a6ed51c2d447952516f1b95304dbd084ba90f3ba4cd47764f12b168ac6e4a2b196e1140ebf78fead0a2379a57577bb8d8cc098ccb5d5881205ad3248d2537a93875f3a0faff0908fbac18909b50dd12e7b9ecb3d99678be8d6d19bc024ad985d3b8925689708d7d3688dab8955458c6381aab4119abc485ee9cb940d5da69e0255fc9aff391fc41c50862703971fd2cc51760c93bdba6b063caeba842294c27bfb4c4cc0135d83d9ab897136865762242709ebd26ff70f8c19220795d7d6534d4ad20392af74148c9cd4436a3414620020dd90afe0296373bb433ed61edba2861d1f533de9258b2c74e235c9471c7b08cfd35efc395a9d43e8e551644264cd74fd1d6c98f09a61efe82c044c5a4c8cd5fc43b70aa5c33891e5f26c89d56811f132a17f18246f29b99df53ae395367f67eae6abcd1c40405d2173a4e73bd785cd97b74877f57d88e6b4c14a956ade4641fc5442cd3f5e871cb7038d2abf3834cbc0ccb790df84718e00489b1c7d8219e4350c6b903e6208f9d33e8c4aeb6c99664d331d7cb8aea1ad424020761f6dd7debb7c57be82a477c713b8b98016c1c4bb282631eb30b9cce75009ad1c7549e42c4602c4298ec275e270b193ef00b77efd40443f7710eb2b0feb16eddf130e36be37109e3581f9039dcbad78f3ecc76b7176589f510eba1,0xdd63397349795e10bf01784e6c1b6cc56e4f067f7d0f0ae4e5832e795dcd1233b7f6af9d85743b20309cdc575d9200b6fe29ce4acdbbb159609fdc8baf1fd8253cadd6f964491c0b9e46df4277f65024e9c08e1a946a235ac186f9261de7e0df3acb5aa523a431610cf7e64d7c73a8623da5375967ee9bee28433dbf76616772f325b474c43c05847c65895aef27b972c5979cd555018ad85876a48c418518c731868e3cb5fc3abafc36701a1a5a1873e608bf87e5b08c5f2e8be664d42f7e3446a09ee86fc379ba1c79ec649395e6eca3e0495b121330aaf2b5abbe55fa30b,0xc9205990a2a7aca258af08707bd047f377d0dde52638bcc752fb6a80b61fd41e80ff5deb1ea3b8f6f7bd499fc96b60cd505e6f9e2dee1e238ded1fff489da9381f49372d3442c4620896281a38ecbb2c45281b7b23f2168e6f5d316d86ccf08222e50ab1af3f67180c91f13f72457e603713a1bcaccae319ac8d3abdfbbe22911aa9b552d314bca5c5f882f064c69c53b3f3f807bed138048bf63942a4bc8f32132379ac117560269686921254f5eea196bdbd4b9c2937274637c04586b59d1ca5f13c104e1bfa3d635134c6629fc918cf77a8fb6314ad4d43033eaf23062ca9387de1afeeea447963b0d42d6f90d2d8d32517fc35f6b3b4cc6b1773b5663450c34e9850ef02a2194561305dc11563e865d97039a9a8b8a5c77afe2d00c71636fb1d8326f5df7d8459111fdaab008ee75f503acd2c02c7172aa23950e5631254617be433c0b4ad5cc4d68cac1f949ebfb1909c4561e57036b90a,0x1615394cc50621f582ebe5bf7c3bd706e93672fd56158cc24944310b29eb058978cb23fc87d67ae6c84857b88ff028dc6a656005e06462ff6f8ad8b9c08ddc18ff10e497f33e33d2f8dbf2d00fc9045bae9e2648d6a9f929b01bb7643528e2495e353bb63987f245f2dced13e30f958391d54e3844fef01281d7e,0xc378f9d9c93f81e9c19935c7a85136ce1dbbaac603d5b6eb9b62b2752d4f7fb73e2f41741b5685aee96d6d41cc29e0a979fb658dd292ce34855183d4e1d42e9728a9b4a967dc80efe114abace5e260d8d605800fe5e307ce1c7dd5d3306bca12009db67b2c81dd592efbd4ea39011c891edf9cd3d84220c3850dd1ca946b0735766a7e544826c54e719d1990fa18a,0x6d084c18c47a40cd43916419ad702f215a91008a1]
  | 30 => [0x31bd575a2d05161571f1c67fde179e6c132894a733a79a9517a9af72ecdee3068aabb15bf4b9c5942cdd09f8219cf78abea33207bfd191a25537c99a62a48e0dfd70434dbd098d2c5327c556cad9ff74934d44db6353ea055160a10921a44da934ba18fe9f15161a70717014a9fd81e3cff559db10fb8f50ab95838439e1293c910c0787afd4b3b56c48093c733e879d43d2d60fa53f99771a869a71ba4e212f3d69da1bf5002d2a794c7482daa787574b70568483a34b9d680bca5ae1c,0x14e799485e8598df7eef671238016131ec18baf3e3ee5f13ca0648cb1bb2cceac59092199bf667e57a3ee]
  | _ => []

private lemma check4 : ∀ k : Fin 48, 0 < k.val → blockCheck k 4 (cMax k 4+1-cMin k 4) (proofRows4 k) = true := by decide +kernel

private def proofRows5 : ℕ → List ℕ
  | 24 => [0x12eff588b665dd7d63e25dace8b665cbfd63dc4b67c8b6655bfd63bb893ea8b662bbfd639771f585368cbbfd6312eff5853665dd7d6342eff5463665dd7d635c5daf463665cbfd635b8b7e4636655bfd635771f5463662bbfd63,0x1ba93e35a70ddd7d634377f335c88ddd7d63b877deb0b2a5dd7d635b893e35a70ddd7d639771f585a665dd7d63bb923ead48cddd7d63dcc847c9d74cdd7d63e54888f9d74cdd7d632a7f1119d74ccbfd63537fa221d74c5bfd63577faa2c48cabbfd63]
  | 25 => [0xe5dfeb1a25cbbafac7c3976b1f44b972ff58f70e5b1fc8972adfeb1ddc391fd512e2bbfd639770dfd6225a977fac6e5dc7d6329172eff58c3977fac65172eebeb1a12eff588b2e5dd7d635c4bb59d165cb97fac6b712d9f22cb956ff58d5dc49f5459715dfeb1a9771f588b2d4bbfd63,0x1774dfd4c4ccbbafac645dd7d4a8d99775f58e91baf8ab1b32eebeb1dc475cad63665dd7d6397704fd6329cbbafac6e5dc7d6328b9775f58e5dc91f589b32eebeb1ddca447d63665dd7d63b8afd11ac6ccb97fac74adfe4458d9956ff58cabbfd5111b315dfeb1a977fac443654bbfd63,0x12eff588b4ccbbafac705dfeaa16999775f58e51bfcac2d332eebeb1cb87eb585a665dd7d639770beb0b4ccbbafac72ee87d616999775f58e5cbf1ac2d332eebeb1cab7f8585a665dd7d638aeff510b4ccbbafac6a5dfeb016999775f58ccbbfd610d332eebeb1a777fab2848cddd7d6352eff588b0ccbbafac625dfeb116199775f58f8976b3a2c332e5feb1ee25b3e4586655bfd63bb893ea8b0cc577fac72ee3eb0a61a32eff58c4bbfd6264a72eebeb1c177faa8c94e5dd7d63946ff2b1929cbbafac72e1fad632539775f58e5dc2fac64a72eebeb1cbba1f58c94e5dd7d63972fc6b1929cbbafac72adfe1632539775f58e2bbfd4464a72eebeb1a977fac0c94e5dd7d6372eff58c129cbbafac6e5dfeb1908b9775f58dcbbfd6328172eebeb1b977fac6890e5dd7d6312eff589921cbbafac7c4bb59d3243972ff58f712d9f264872adfeb1ddc49f54c90e2bbfd63,0x12eff588b665dd2fac7c4bb59d16ccb975f58f712d9f22d9956ebeb1ddc49f545b315dd7d639771f585368cbbafac777487d616ca9775f58ee5d71ac2d952eebeb1dc38eb585b2a5dd7d63bb80beb0b654bbafac72eebeb016ca9775f58e5dd7d610da32eebeb1cbbafac2c2665dd7d639775f585a0ccbbafac72eebeb0a6c19775f58ee5df7ac29912eebeb1cbb8fac21b465dd7d639771f58584ccbbafac72ee3eb0b4199775f58e5dc7d614d832eebeb1cbb8fac45b225dd7d63bba43eb0b644bbafac772fd0d616c8972ff58eadfe42c2d912adfeb1abbfd5085b222bbfd63]
  | 26 => [0x9cbbfd6344a72eff58d072eff58d129cbbfd63,0x9cbbfd6344b9775f58d072eff58d12e5dd7d635c3976b1f44b972ff58d6e1cb63f912e55bfd635770e47f544b8aeff58d4bb86feb112d4bbfd634e5dc7d6344a72eff58dcbb923eb1a45cbbfd6309cbbfd6328b9775f58d072eff58ca2e5dd7d63684bbfd622cb9775f58dae25dace8b2e5cbfd636b712d9f22cb956ff58dabb893ea8b2e2bbfd636a5dc7d622cb52eff58dcbb923eb1a29cbbfd63,0xe5dd7d6328b9775f58c89775f58532e5dd7d63845dd7d4a8cb9775f58e52375f15632e5dd7d639711d72b58cb9775f58e5dc8457d632e5dd7d634e5dc7d6328b9775f58dcbb923eb1a2e5dd7d639772911f58cb9775f58e5c57e88d632e5cbfd6394adfe4458cb956ff58e1577faa2232e2bbfd632a5dfeb110cb52eff58d3977fac68829cbbfd63,0xe5dfeb1a28b9775f58d8977fac4ca2e5dd7d63705dfeaa328b9775f58dca37f958ca2e5dd7d6372e1fad6328b9775f58dcbb85f58ca2e5dd7d6372ee87d6328b9775f58dcb97e358ca2e5dd7d6372adfe16328b9775f58dc577fa88ca2e5dd7d636a5dfeb0328b9775f58d3977fac60a2e5dd7d632e5dfeb1908b9775f58d3977fac6882e5dd7d630e5dfeb1a20b9775f58f872ed63e882e5cbfd63dc396c7f220b956ff58eee1c8fea882e2bbfd639770dfd6220b52eff58dcbb8fac65045cbbfd630e5dfeb1948b9775f58d0977fac45a2e5dd7d63845dfea5468b9775f58e5237f8ab1a2e5dd7d639711f95ac68b9775f58e5dc82beb1a2e5dd7d6352ee87d6168b9775f58e5dca23eb1a2e5dd7d639715f91ac68b9775f58e52b7f88b1a2e5dd7d63855dfea4468b9775f58ca977fac21a2e5dd7d634e5dfeb1908b9775f58d3977fac6502e5dd7d630e5dfeb1940b9775f58d0977fac4582e5dd7d635c4bb59d160b972ff58d6e25b3e4582e55bfd63577127d5160b8aeff58d4bb8fac4582d4bbfd63,0xe1cbb58fa25cb975f58f70e5b1fc8972add7d63bb8723faa25c5775f58e5dc37f58896a5dd7d6372ee3eb1948b9775f58e5dd21f58c94e5dd7d63972eb8d632539775f58e55baf858c94e5dd7d63970e3ad632539775f58e5dc05f58c94e5dd7d6372eebeb182539775f58dcbbafac6422e5dd7d6372eebeb1940b9775f58e55b8f858c94e5dd7d638aee3ea232539775f58e0bbafaa8c90e5dd7d63946ebe5632439775f58dcbb8fac6422e5dd7d6372ee3eb1940b9775f58dcbb8fac6890e5dd7d63977487d632439775f58e5cbf4358c90e5cbfd63956ff2163243956ff58e2bbfd508c90e2bbfd63,0x972fd0d616ccb975f58e55bfc8585b32add7d638aeff54216cc5775f58ccbbfd6109b465dd7d6352eff58886d19775f58d4bbfd622c2665dd7d6312eff588b0999775f58e0bbfd542c2665dd7d63946ff2b0b0999775f58e5c3f5ac2c2665dd7d639770beb0b0999775f58e5dc2fac2d0665dd7d6397743eb0b4199775f58e5cbf1ac2d0665dd7d63956ff0b0b4199775f58e2bbfd442d0665dd7d6352eff580b4199775f58ccbbfd610d0665dd7d63bb9488fac6ccbba5f58ee2bf446b1b32e5d7d63a56ff222c6ccab75f58cabbfd5111b315dd7d6352eff58886ca9775f58dcbbfd632822e5dd7d6372eff58ca40b9775f58e0bbfd546414e5dd7d63946ff2b190539775f58e5c3f5ac6414e5dd7d639770beb190539775f58e5dd0fac6414e5dd7d639770beb194439775f58e5dd0fac6510e5dd7d63972fc6b194439775f58e55bfc2c6510e5dd7d638aeff51194439775f58dcbbfd632022e5dd7d63,0x12eff588b0ccbba5f58f8976b3a2c332e5d7d63dc4b67c8b0ccab75f58eee24faa2c3315dd7d639771f58530d19775f58e5dc7d61690665dd7d639771f58534c19775f58ee1c75ac2c32a5dd7d63bba43eb0b4c89775f58ee5d71ac2d3225dd7d639775f58430d19775f58e5dd7d61602665dd7d63]
  | 27 => [0xb8aeff54632e2bbfd6321a977fac4596a5dfeb1941cbbfd6328a72eff58cb425dfeb11653977fac65a82eff550b29cbbfd63,0x16a5dfeb0b45cbbafac64272eff58ca2e5dd7d63283977fac65172eebeb19684bbfd622cb9775f58cb5c4bb59d165cb97fac65adc4b67c8b2e55bfd632d5dc49f5459715dfeb196a5dc7d622cb52eff58d3977247d63453977fac6e5dca447d6329cbbfd6372e3d23c6b1a2e5dfeb182e2bbfd4c68b9775f58c86a5dfeb0b45cbbafac69072eff58ca2e5dd7d63298977fac2d172eebeb19710bbfd518cb9775f58cb8b8bb5e8c65cb97fac65c5b8b7e4632e55bfd632e2bb8faa319715dfeb186a5dc7d622cb52eff58d3971e78d63453977fac6e5c7a478d6329cbbfd63,0x1cb8f3d6b1a2e5dd7d6341cbbafac65172eebeb19625dd7d6168b9775f58d982eebea6265cbbafac6e1a375f1aa32e5dd7d63729c3ae72b1972eebeb1b971e11eb58cb9775f58cb52ee3eb0b45cbbafac6139771f58ca2e5dd7d634e5c79e358d172eebeb1b971e91e358cb9775f58dca72fd1c2c65cb97fac6e1ab7f91a232e55bfd63662bbfd51819715dfeb1b0a5dfeb102cb52eff58c272eff58d1053977fac683977fac68829cbbfd63,0x272eff58d145cbbafac683977fac68a2e5dd7d63644bbfd614d172eebeb1b845dfea5468b9775f58dca46ff156345cbbafac6e5c47e56b1a2e5dd7d6372ee415f58d172eebeb1a72ee87d6328b9775f58dcbb9447d6345cbbafac6e5c57e46b1a2e5dd7d637295bfc458d172eebeb1b855dfea4468b9775f58d952eff584345cbbafac653977fac6422e5dd7d6341cbbfd6305172eebeb184e5dfeb1a20b9775f58d072eff58d105cbbafac6b872ed63e882e5cbfd635b872d8fe44172adfeb1abb8723faa20b8aeff58d4bb86feb1105a977fac69cbb8fac68829cbbfd6372ee48fac6822e5dfeb184e5dfeb1a2539775f58d072eff58d129cbbafac6d0977fac45a2e5dd7d636a0bbfd542d172eebeb1b868dfe35468b9775f58dca70fce56345cbbafac6e5c783d6b1a2e5dd7d6372ee485f58d172eebeb1b977250fac68b9775f58dcb8f478d6345cbbafac6e5397e70b1a2e5dd7d6370d5bfc688d172eebeb1b315dfea6068b9775f58d852eff580b45cbbafac613977fac6422e5dd7d6309cbbfd6328172eebeb1a0e5dfeb1940b9775f58da12eff588b05cbbafac6d712ed674582e5cbfd636b712d9f22c172adfeb1b577127d5160b8aeff58da9771f588b05a977fac6e5dc91f58d029cbbfd63,0x2dc396c7f225cab75f58d5dc391fd512e2bbafac6a5dc37f58896a5dd7d634e5dc7d6344a72eebeb1b977247d6348b9775f58e5dca447d6345cbbafac72e5c95c6b1a2e5dd7d63956e4af858d172eebeb1cb872475ac68b9775f58e5dc1217d6345cbbafac6e5dc95f58c22e5dd7d630e5dd7d6321172eebeb1cbb9408fac68b9775f58e5c571c8d6345cbbafac7295b8f88b1a2e5dd7d63948dd7c558c172eebeb1cb88eb95ac60b9775f58e5dc8457d6305cbbafac69cbb8fac6502e5dd7d6372ee48fac68172eebeb1cbb9488fac60b9775f58e5c57e88d6305cb97fac7295bfc88b182e55bfd63,0x1cab7f90b192e55bafac6e2bbfd508c9715dd7d636a5dfeb1064b52eebeb1972eff58c848b9775f58d3977fac68845cbbafac61cbbfd634422e5dd7d63625dfeb1321172eebeb1b82eff551908b9775f58dca37f958c845cbbafac6e5c3f5ac6422e5dd7d6372ee17d6321172eebeb1b9770beb1940b9775f58dcbba1f58ca05cbbafac6e5cbf1ac6502e5dd7d6372adfe16328172eebeb1b8aeff511940b9775f58da977fac0ca05cbbafac72e2bf446b1972e5d7d6394adfe4458cb956ebeb1c2aeff544465c5775f58ca977fac4432d4bbafac69cbbfd634414e5dd7d630e5dfeb1941172eebeb1a12eff588b08b9775f58e1177fa951845cbbafac7291bfc558c22e5dd7d639711f95ac61172eebeb1cbb9057d6308b9775f58d4bba1f585845cbbafac6a5dd0fac2d02e5dd7d63977288fac68172eebeb1cb8afc8d6340b9775f58e52b7f88b1a05cbbafac70abbfd488d02e5dd7d63,0x70e5dac7d105cb975f58f70e5b1fc882e55bafac7770e47f5441715dd7d639770dfd6220b52eebeb1b9771f58ca08b9775f58dcbb8fac65205cbbafac72e5d71ac6414e5dd7d63956ebe16320a72eebeb1cb975c6b194439775f58e55baf858ca21cbbafac72e1c75ac6510e5dd7d63,0x25cbf435858665cbafac72adfe42c2c332add7d638aeff54216198aeebeb19977fac2130d19775f58ccbbfd610d20ccbbafac72ee90fac64872ee97d63972fd0d63243972ebeb1cab7f90b1921cab75f58e2bbfd508c90e2bbafac6a5dfeb106486a5dd7d63]
  | 28 => [0x123372eb9d6329cbbfd63619956ebe36329cbbfd63243956ebe36345cbbfd6312337748fd6329cbbfd63619972eb9d6329cbbfd63243956ebe36329cbbfd63,0x12337748fd632e5dd7d63619972fd1d632e5cbfd63243956ff23632e55bfd636588aeff54632e2bbfd6365a12eff58532d4bbfd6348b82eff531a29cbbfd636cca86ff236329cbbfd636ccab0fd636329cbbfd636ccab70be36329cbbfd63,0x123372fceb1a2e5dd7d63619956ff1b1a2e5dd7d632438aeff531a2e5dd7d6365852eff585a2e5dd7d6365a12eff585a2e5dd7d6348b82eff531a2e5dd7d636cca86ff23632e5dd7d636ccab8dba3632e5cbfd636ccab71f23632e55bfd6305c5771f54632e2bbfd636d4b8f3c6b132d4bbfd6309cb8f3c6b1a29cbbfd630e5c7a478d6329cbbfd630e53975ce16329cbbfd630e1b975cea2345cbbfd6312337747eb1a2e5dd7d63619972fceb1a2e5dd7d63243956ff1b1a2e5dd7d636588aeff531a2e5dd7d6329312eff585a2e5dd7d6365a82eff531a2e5dd7d6348b946ff1b1a2e5dd7d636ccb90fd1d632e5dd7d636ccb971d1d632e5cbfd6305cab71f23632e55bfd6321c5771f54632e2bbfd636d4a773f0b132d4bbfd6309ca773f0b1a29cbbfd630e53ba47e16329cbbfd630e1b975cea2329cbbfd63,0x9ca773f2b1a2e5dd7d6341ca773f2b1a2e5dd7d636c4a773f2b1a2e5dd7d632989775f585a2e5dd7d6345c1775f531a2e5dd7d636cca375f1b1a2e5dd7d638e1b875ceb132e5dd7d63ae53b847eaa32e5dd7d636ccab71f1b1a2e5dd7d6305c5771f531a2e5dd7d6321a9771f585a2e5dd7d636d4a773f0b1a2e5dd7d6309ca773f0b1a2e5dd7d630e53ba47e1632e5dd7d630e1b97e8ea232e5cbfd632e0ab7f90a632e55bfd632e0577faa0632e2bbfd6321a977fac4582d4bbfd63283977fac65029cbbfd632d0977fac45829cbbfd632d4177faa85829cbbfd63,0x5a977fac4596a5dd7d63213977fac6894e5dd7d63283977fac6894e5dd7d632d0977fac45a2e5dd7d632d4177faa85a2e5dd7d634e1a37f8d51a2e5dd7d634e5387e72b1a2e5dd7d634e5c783d6b1a2e5dd7d634e5dc90beb1a2e5dd7d634e5dc943eb1a2e5dd7d630e5dc943eb1a2e5dd7d630e5c7a3c6b1a2e5dd7d630e5397e70b1a2e5dd7d630e1ab7f8d11a2e5dd7d630cc577fa981a2e5dd7d632c2977fac05a2e5dd7d63213977fac6422e5dd7d63213977fac6502e5dd7d63283977fac6502e5dd7d632d0977fac4582e5dd7d632d712ed674582e5cbfd632d6e25b3e4582e55bfd632d5dc49f54582e2bbfd632d4bb8fac4582d4bbfd634e5dc91f58d029cbbfd6372ee5223eb1829cbbfd6372e3d23c6b1845cbbfd6305c577faa319715dd7d6321a977fac4596a5dd7d63283977fac6514e5dd7d632d0977fac4594e5dd7d632d4177faa8594e5dd7d632e2a37f9531a2e5dd7d632e2b87eb531a2e5dd7d634e53b83f2b1a2e5dd7d634e5c791d6b1a2e5dd7d630e5c791d6b1a2e5dd7d634e5c795c6b1a2e5dd7d630e5c795c6b1a2e5dd7d630e53ba3f0b1a2e5dd7d630e1b97e7511a2e5dd7d632e0ab7f8531a2e5dd7d632e0577fa831a2e5dd7d6321a977fac2c22e5dd7d63483977fac6422e5dd7d63483977fac6502e5dd7d63298977fac2d02e5dd7d632e2177faa3182e5dd7d632e2e2ed7a3182e5cbfd632e2dc5bf23182e55bfd632e2bb8faa3182e2bbfd630d4bb8fac4582d4bbfd634e5c79e358d029cbbfd6372e3d23c6b1829cbbfd63,0x2d5dc49f5459715dd7d632d4bb8fac4596a5dd7d634e5dc91f58d14e5dd7d6372ee5223eb194e5dd7d6372e3d23c6b1a2e5dd7d63729cbae70b1a2e5dd7d63715c79eb511a2e5dd7d63728c79e32b1a2e5dd7d6372e3c03d6b1a2e5dd7d630e5c79eb58c22e5dd7d6341cbbafac6422e5dd7d632c4bbafac2c22e5dd7d6372e3d03c6b1a2e5dd7d63729cb8e70b1a2e5dd7d6370d1baf8d5182e5dd7d63729c3ae72b182e5dd7d6372e3c23d6b182e5dd7d632d4bb8fac2d02e5dd7d6309cbb8fac6502e5dd7d634e5c79e358d02e5dd7d6372e3d23c6b182e5dd7d63,0x70abbfd51119715dd7d63654bbfd622196a5dd7d6329cbbfd634414e5dd7d6309cbbfd634422e5dd7d6341cbbfd634422e5dd7d63644bbfd614c22e5dd7d63708bbfd4a8c22e5dd7d637291bfc558c22e5dd7d6372e23f2b58c22e5dd7d6372ee415f58c22e5dd7d634e5dd0fac6422e5dd7d634e5dd0fac6502e5dd7d6372ee511f58d02e5dd7d6372e2bf2358d02e5dd7d637295bfc458d02e5dd7d6370d5bfc8d11972add7d63662bbfd51819715dd7d63614bbfd620596a5dd7d6309cbbfd634414e5dd7d6341cbbfd634414e5dd7d63684bbfd622c22e5dd7d636a0bbfd542c22e5dd7d6370d1bfc6a8c22e5dd7d63729c3f3958c22e5dd7d6372e3c1eb58c22e5dd7d6372ee485f58c22e5dd7d6372ee485f58d02e5dd7d6372ee4a1f58d02e5dd7d6372e3d1e358d02e5dd7d63729cbf3858d02e5dd7d63,0x5b872d8fe44172add7d635770e47f5441715dd7d6352ee1bfac4416a5dd7d634e5dc7d634414e5dd7d6372ee48fac6822e5dd7d639772911f58c22e5dd7d63972e4ae358c22e5dd7d63956e4af858c22e5dd7d63956e4af858d02e5dd7d63,0x72adfe42c64172add7d63715dfea84641715dd7d636a5dfeb106416a5dd7d639715fa2358c172e5d7d6394adfe4458c172add7d63855dfea888c1715dd7d63]
  | 29 => [0x29133772beb194e5dfeb1b1232aee8fd6329cbbfd63,0xa44cddcfd5465c577fac6c48d1bb9fac4cb52eff58e30d43773f58d14e5dfeb1c6c437748fd6329cbbfd632d912e5d73ac653977fac71b3055baf8d8ca72eff58d431a1775f53194e5dfeb1c6d4346e7e56345cbbfd630eba62dcfcac65cab7fac6c48cabb9faa8cb8aeff58d30d19773f58996a5dfeb1b48332ee7eb1a29cbbfd632d912ee91fac653977fac71b305cbae758ca72eff58ec31d0b75f1b194e5dfeb1c6d4346e7e56329cbbfd63,0x3ae98b73f58d172eebeb1b1232aee7eb1a2e5dd7d634c3465dcfd6345cbbafac6d20ccbb9fac68b9775f58cb644bba47eb1972eebeb1c6cc172fd1d632e5cbfd63b0c742dfe46c65cab7fac71b3151bfc6a8cb8aeff58d368cb87e758996a5dfeb1c6d437707eb1a29cbbfd63123377411fac653977fac62466ee903f58ca72eff58c48d5c4fe16b194e5dfeb1b0ccb92fc1d6329cbbfd63,0x11466ee8fd6345cbbafac685ae1dcafac68b9775f58d4119bba3f58d172eebeb1c6c437747eb1a2e5dd7d632d912e5f9d6345cbbafac71b3055bfc6c68b9775f58d431a177fa98d172eebeb1c6cc546ff1b1a2e5dd7d634da32e1f9d6345cbbafac71b50ddc1fac68b9775f58c48cddd047eb1972eebeb1b0ccb971d1d632e5cbfd63b23a8ee7e0ac65cab7fac6246a9dcfc2a8cb8aeff58d86a53b9f858996a5dfeb1a41ca773f0b1a29cbbfd636c4a7748fc2c653977fac6d99465d718d8ca72eff58db32adc05f1b194e5dfeb1921cab75f1b1845cbbfd630da32ee8fd6345cbbafac6c2665dd1fac68b9775f58da0ccbba3f58d172eebeb1a6c197747eb1a2e5dd7d632d912ee8fd6345cbbafac71b305cbf3ac68b9775f58ec31d0b7f8d8d172eebeb1d863a86ff1b1a2e5dd7d638d98ae1f9d6345cbbafac69b465dc1fac68b9775f58c368cbb83f58d172eebeb1b0ccbba08fd632e5dd7d63243972e3a3ac65cb97fac6cb12adc7c8d8cb956ff58c48d1bb9fa8519715dfeb1b0d43773f51132d4bbfd6348b946e3e363453977fac6d9970e90e758ca72eff58db32e5c05ceb194e5dfeb1921cab75f1b1829cbbfd63,0x48cdcbae758ca72eebeb1b0ccab75f1b194e5dd7d63243956ebe36345cbbafac6cb115dd7d4c68b9775f58d48c1bb9faa8d172eebeb1b2d41775f531a2e5dd7d6348b946ebe36345cbbafac6d332e1d73ac68b9775f58d48cddc23f58d172eebeb1a919bba07eb1a2e5dd7d6312337740fd6345cbbafac6c332e5c73ac68b9775f58c90e55b8f8d8d172eebeb1b2c45771f531a2e5dd7d6312346ee7ea2345cbbafac6c350ddcfd4468b9775f58d22e51b8f8d8d172eebeb1b665c3a439d632e5dd7d636ccb82fd03ac65cb97fac64872adfe46c60b956ff58d9622bbfd518c1715dfeb1b2d0977fac2982d4bbfd6348b82eff531a053977fac6d9950dfe46c60a72eff58db32ac3f58d8c14e5dfeb1b6655b85f1b1829cbbfd63,0x48b12eff585a29cbbafac6d9885dfea8c6539775f58db3151bfca98ca72eebeb1b665587eb1b1a2e5dd7d636ccab70be36345cbbafac6da971e475ac68b9775f58c272e3c8eb58d172eebeb1a0e5c791d6b1a2e5dd7d6309cb8f2b8d6345cbbafac683971e571ac68b9775f58db12e3cae358d172eebeb1b6253ba3f0b1a2e5dd7d636cca32fc636345cbbafac6d9942dfe06c68b9775f58c90e2bbfd4c61172eebeb1b2c2977fac2c22e5dd7d6365852eff585a05cbbafac6cb425dfeb0b40b9775f58d22e0bbfd4c68172eebeb1b665437f91b182e5dd7d636ccab8dba36305cb97fac6d9956e3e46c60b956ff58c1715dc7d518c1715dfeb1b6a5c79e358982d4bbfd6365a12eff58532d4bbafac691705dfea634539775f58db32a1bfc8d8ca72eebeb1b665587eb1b194e5dd7d636ccab70be36329cbbafac6d9972e873ac68b9775f58db32e4bf0758d172eebeb184e5c4fe16b1a2e5dd7d6309cb89fd0d6345cbbafac6839713fa1ac68b9775f58db12e27f4358d172eebeb1b665c385ceb1a2e5dd7d636ccb87439d6345cbbafac6d99705f83ac68b9775f58c90e55bfc6c61172eebeb1b2c4577fa98c22e5dd7d6329312eff585845cbbafac652625dfeb0b40b9775f58d96a0bbfd4c68172eebeb1a45ca37f8d8d02e5dd7d636ccb90fd1d6305cbbafac6d9972e3a3ac60b972ff58c172adc7c8d8c172adfeb190e2bb8faa3182e2bbfd63,0x1b52e3cf1ac4cb52eebeb184e5c79e358d14e5dd7d630e5c7a478d6329cbbafac61ca72eb9c2c6539775f58c386e5d73a88d172eebeb19715c38eb531a2e5dd7d634e53b807e56345cbbafac68394ee7e56308b9775f58db129dcfcac61172eebeb194c4bbafac2c22e5dd7d6345c1775f531845cbbafac6d9946ebe36308b9775f58eb94ee81fa88d172eebeb1c70dc3ae758982e5dd7d63ae53b847eaa305cbbafac6d9956e3e36340b9775f58c1715dc7d4c68172eebeb190d4bb8fac2d02e5dd7d63,0x2c2977fac40b2d4bbafac64272eff58d10539775f58ca0e5dfeb1a20a72eebeb19684bbfd622c22e5dd7d632d4177faa85845cbbafac69c346ff1aa308b9775f58d394e1f9cac61172eebeb1a72e3c1eb58c22e5dd7d634e5dc90beb1845cbbafac69cbb9287d6308b9775f58d3977250fac68172eebeb1872ee4a1f58d02e5dd7d632e0577faa0632e2bbafac64352eff588b05a9775f58ca0e5dfeb1940a72eebeb19684bbfd622c14e5dd7d632d4177faa85829cbbafac65c546ff2a6308b9775f58cb8ae1fad4c61172eebeb1a729dc1f958c22e5dd7d634e5c791d6b1845cbbafac61cb8f23ad6308b9775f58c3971e475ac68172eebeb1a72e3cae358d02e5dd7d63,0xb577127d5160b8aeebeb196a5dc7d622c16a5dd7d634e5dc91f58d029cbbafac6e5dca447d630539775f58dcb8f48f1ac61172eebeb1b94e5d73858c22e5dd7d63]
  | 30 => [0x1dd74a9f1fac68b9775f58f84b62e5e7eb1a2e5dd7d63ec678cbd15f58cb9775f58f3a1d332e7ad632e5cbfd63b1b10d5b9f958cb956ff58e16c88aee7eaa32e2bbfd6329b444bb9fac4cb52eff58e16ca82ee7eb1a29cbbfd63ceba661d23f58ca72eff58e990bab0e7ad6329cbbfd63a642eadc15f58ca72eff58c2913377057d6329cbbfd63624655dc23f58ca72eff58d30d1977057d6345cbbfd631ec86b5f1fac68b9775f58f8799ca5e7eb1a2e5dd7d63f84853d79fac68b9775f58fe8217af457d632e5dd7d63d5b06ccb9eb58cb972ff58e9860756e7e5632e55bfd6381b062bb9faa8cb8aeff58e26d182ee7eb132d4bbfd63aa285d1b9fac68a72eff58fe90bd7848fd6329cbbfd63ceba665c15f58ca72eff58c3ae98b7057d6329cbbfd63624655dc15f58ca72eff58d30d1977057d6329cbbfd63,0x1d5a5cf91fac68b9775f58f0569732e7eb1a2e5dd7d635c5a5cf91fac68b9775f58fe8217af47eb1a2e5dd7d63d5b06ccb9fac68b9775f58e9860756e7eb1a2e5dd7d6381b062bb9fac68b9775f58e26d182ee7eb1a2e5dd7d63aa285d1b9fac68b9775f58fe90bd7848fd632e5dd7d63ceba665c1eb58cb972ff58c3ae98b707e5632e55bfd63624655dc1faa8cb8aeff58d30d197707eb132d4bbfd63690665dc1fac68a72eff58cb644bba08fd6329cbbfd632d912ee903f58ca72eff58e3621b97478d6329cbbfd632d912e4bf2358ca72eff58e3662b870b9d6329cbbfd63,0xa44cddcafac68b9775f58d891957747eb1a2e5dd7d634c3465dd1fac68b9775f58da41997747eb1a2e5dd7d63602665dd1fac68b9775f58cb4c897747eb1a2e5dd7d636a4645dd1fac68b9775f58d3ae983747eb1a2e5dd7d63ceba661d1fac68b9775f58d690bd50fceb1a2e5dd7d63ceba665c1fac68b9775f58c3ae98b707eb1a2e5dd7d63624655dc1fac68b9775f58d30d197707eb1a2e5dd7d63690665dc1fac68b9775f58cb644bba08fd632e5dd7d638d982e5c74758cb972ff58ec11d2b73f21632e55bfd638d98a8dc7c6a8cb8aeff58d368cb871ceb132d4bbfd638da86ee01fac68a72eff58e3621bba47eb1829cbbfd632d912e5d73ac60a72eff58e3660ab75f1b1829cbbfd6350c685dd7d4c60a72eff58e36a1a373f2b1845cbbfd630a44cddcafac6539775f58d891957747eb194e5dd7d634c3465dcafac68b9775f58d921a97747eb1a2e5dd7d632910e5dd1fac68b9775f58d929897747eb1a2e5dd7d638d3305dd1fac68b9775f58ea90ba3747eb1a2e5dd7d635a42f51d1fac68b9775f58fe90bd7847eb1a2e5dd7d63fa42f5e81fac68b9775f58c690bd5707eb1a2e5dd7d63a242eadc1fac68b9775f58e30cc57707eb1a2e5dd7d636486a5dc1fac68b9775f58ca44397707eb1a2e5dd7d638d886ee8a1f58cb9775f58e3621b973d0d632e5cbfd63b0c750dc7c558cb956ff58e3662b871ceaa32e2bbfd634da32ee01fac4cb52eff58da4199773f58d029cbbfd632d912ee91fac60a72eff58e3660b975ceb1829cbbfd63b0c742dd7c6c60a72eff58e36a1a373f2b1829cbbfd63,0x8d886ee91fac6539775f58cb644b975ceb194e5dd7d638d982add7c6c6539775f58d431a1775f53194e5dd7d638da868dcfcac68b9775f58e3662b875ceb1a2e5dd7d634da32ee11fac68b9775f58c368cbb847eb1a2e5dd7d6361332ee11fac68b9775f58d84ccbba07eb1a2e5dd7d6368332ee81fac68b9775f58d360cbba07eb1a2e5dd7d632d912ee81fac68b9775f58e3621b973c6b1a2e5dd7d638d886adcfc2c68b9775f58ec31d4371f1b1a2e5dd7d638d98ae1c73ac68b9775f58d368cbb807eb1a2e5dd7d63690665dcfd6340b9775f58cb644bba47eb182e5dd7d638d982e5fa3ac60b972ff58ec31d0b7f91b182e55bfd638d98a8dfe35460b8aeff58d368cb87e758982d4bbfd638da86ee0fd6340a72eff58c48cddd047eb1829cbbfd63,0xb23a77411fac6539775f58ec8e9dd207eb194e5dd7d63123372e873ac6539775f58c48d5c4fe16b1a2e5dd7d636199725f83ac68b9775f58d20e5c4fe16b1a2e5dd7d634839713fa1ac68b9775f58da625c4fe86b1a2e5dd7d635231713fa1ac68b9775f58d48cddc047eb1a2e5dd7d63523377081fac68b9775f58e3621bba3f58c22e5dd7d632d912e5f9d6308b9775f58e3660ab7f8d8c22e5dd7d6350c685dfea6308b9775f58d431a177fa98d02e5dd7d638d98a8dfe36340b9775f58d368cb87e758d02e5dd7d638da86ee0fd6340b9775f58c48cddd047eb182e5dd7d638da86ee0fd634539775f58c48cddd047eb194e5dd7d63123377481fac6539775f58c48d5c4fe16b194e5dd7d636199725f83ac6539775f58c90e5c97e0eb1a2e5dd7d636199565f9c2c68b9775f58d22e5c07e8eb1a2e5dd7d6348b970e173ac68b9775f58da665dc047eb1a2e5dd7d63699977081fac68b9775f58d360cbba3f58c22e5dd7d632d912ee8fd6308b9775f58e3660b97e758c22e5dd7d63b0c742dfe36308b9775f58ec31d0b7f8d8d02e5dd7d63b0c750dfe36340b9775f58e3662b87e758d02e5dd7d634da32ee0fd6340b9775f58c368cbb83f58d02e5dd7d63,0x48394ee7e1634539775f58db129dd23f0b194e5dd7d636cca32eb8c6c6539775f58db32adc05f1b194e5dd7d63243956ebe36308b9775f58d9622bbafa98c22e5dd7d6352306ee7eaa308b9775f58d96a0bbafa98c22e5dd7d6348b946ebe36308b9775f58da665c3ae758c22e5dd7d6352337708fd6308b9775f58d48cddd03f58c22e5dd7d6352337740fd6340b9775f58c48cddd03f58d02e5dd7d63,0x48b12eff585a0539775f58db310bbfd518c14e5dd7d636cc546ff2a630539775f58db32ac3f58d8c22e5dd7d636ccab70be36308b9775f58db52e3c8eb58c22e5dd7d6309cb8f23ad6308b9775f58d072e3c8eb58c22e5dd7d6365a12eff585305a9775f58d22e0bbfd4c6814e5dd7d636cca86ff23630539775f58db32ac3f58d8c14e5dd7d636ccab70be3630539775f58db32e5d0e758c22e5dd7d636ccb92fc1d6308b9775f58c272e27f0b58c22e5dd7d63,0x6d4b8f3c6b1305a9775f58c272e3cf1ac6814e5dd7d63]
  | 31 => [0x29821756e57d6329cbbafac6a36223772beb194e5dd7d6385b222bba3f58ca72eebeb194da225dcafac68b9775f58e26d182ee8fd6345cbbafac75450ba3747eb1a2e5dd7d63d5b46cc3a3f58d172eebeb1fd142f5e11fac68b9775f58c756973e08fd6345cbbafac790b4b98747eb1a2e5dd7d63c15a5ccb83f58d172eebeb1ae2d2e7c81fac68b9775f58fe8217af40fd6345cbbafac7ab60d99707eb1a2e5dd7d63a6181d5b83f58d172eebeb1c2d9115dc8fac68b9775f58ca6d112ee47d6345cbbafac70b65417723eb1a2e5dd7d63a642e8dd143eb1972eebeb1e75d332e01eb58cb972ff58e990ba16e7e42c65cab7fac70b6445773f55182e2bbfd6329b444bb9fac4c16a5dfeb1c2d9505dcfd6340a72eff58f3ae998748fd63053977fac74c85d5873d6b1829cbbfd63a642eadc15f58c14e5dfeb1e743a665cafac6539775f58ec6c4356e57d6329cbbafac70b6445772beb194e5dd7d6329b444bb95f58ca72eebeb1c4da305dd1fac6539775f58ea8a1746e57d6345cbbafac7ab65598747eb1a2e5dd7d63e9639cbc23f58d172eebeb18f51ae7c11fac68b9775f58f858e72f08fd6345cbbafac7c2c7397a07eb1a2e5dd7d63e8639cbd03f58d172eebeb1af41ae7c81fac68b9775f58f938672f40fd6345cbbafac7ab60d99723eb1a2e5dd7d63a6181d5b91f58d172eebeb1c0d8315dc8fac68b9775f58e26d182ee47d6345cbbafac75450ba3723eb1a2e5dd7d63fa42f5e802beb1972eebeb1e75d3305cf4358cb972ff58e9860756e7e56305cab7fac70360c5773f55182e2bbfd6389b460bb9fac4c16a5dfeb1d5142e8dcfd6340a72eff58fe90bd7848fd63053977fac79d74ccb82beb1829cbbfd63,0x14c85d5873d6b194e5dd7d63a642eadc15f58ca72eebeb1852266ee0afac6539775f58d891957708fd6329cbbafac69868cbb82beb1a2e5dd7d636486a5dc23f58d172eebeb1948872ee11fac68b9775f58ca44397740fd6345cbbafac6c04ccbba23eb1a2e5dd7d632d3225dd11f58d172eebeb1b52322ee88fac68b9775f58d3ae9837447d6345cbbafac79d74cc3a23eb1a2e5dd7d63fa42f5e803f58d172eebeb1d30c0eadcfd6308b9775f58e06c18aee7eb1845cbbafac70360c5773f58d02e5dd7d6389b460bb9fac68172eebeb1d5142e8dcfd6340b9775f58fe90bd7848fd6305cbbafac79d74ccb83d6b182e5cbfd63,0x23621bba40fd6329cbbafac71b115c4fe16b194e5dd7d632d912e4bf0758ca72eebeb196c89725f91ac68b9775f58e3662b870b9d6345cbbafac69b465dc047eb1a2e5dd7d634da32ee103f58d172eebeb1b01332ee8fd6308b9775f58cb4c897747eb1845cbbafac6d48c8bba3f58c22e5dd7d634eba60dd1fac61172eebeb1e75d330e8fd6308b9775f58d690bd50fceb1845cbbafac6b485ea87e758d02e5dd7d63ceba665c1fac68172eebeb196c8977411fac6539775f58cb644bba40fd6329cbbafac71b10dcba3c6b194e5dd7d632d912e4bf2358ca72eebeb1c6cc570e173ac6539775f58d368cbb8057d6345cbbafac71b315dc207eb1a2e5dd7d632910e5dd1fac61172eebeb1b25312ee8fd6308b9775f58e34cc17747eb1845cbbafac75485d1ba3f58c22e5dd7d635a42f51d1fac61172eebeb1fd217af08fd6308b9775f58fe90bd7847eb1a05cbbafac7f485ebd03f58d02e5dd7d63,0x11b10ddd23f58c14e5dd7d632d912e5d73ac60a72eebeb1c6cc156ebe3630539775f58d431a1775f531829cbbafac71b50d1b9f958c22e5dd7d638d98ae1d73ac61172eebeb1a6d197708fd6308b9775f58c368cbb847eb1845cbbafac6c2665dc23f58c22e5dd7d63,0x2c8e9dd047eb1829cbbafac76474ee903f58c14e5dd7d63123372e873ac60a72eebeb1c6d437707eb1a0539775f58c48cddd047eb1829cbbafac62466ee903f58c14e5dd7d63]
  | 32 => [0xa642eadc02beb194e5dd7d63aa44e9dc10beb194e5dd7d6385b222bba3f58c14e5dd7d6329b444bb95f58c22e5dd7d6389b460bba3f58c22e5dd7d63aa285d1ba3f58c22e5dd7d63d5b46cc3a3f58c22e5dd7d63fa285ebc23f58c22e5dd7d631d5a5cf823f58c22e5dd7d63ceba661d223eb194e5dd7d63a642eadc10beb194e5dd7d6385b222bb95f58c14e5dd7d6329b444bb95f58c14e5dd7d6389b460bba3f58c14e5dd7d63aa285d1b95f58c22e5dd7d63d5b2acc3a3f58c22e5dd7d63e9639cbc23f58c22e5dd7d631ea35cf823f58c22e5dd7d63,0xa642eac39eb58c14e5dd7d63a642eadc15f58c14e5dd7d630a44cddc15f58c14e5dd7d63]
  | _ => []

private lemma check5 : ∀ k : Fin 48, 0 < k.val → blockCheck k 5 (cMax k 5+1-cMin k 5) (proofRows5 k) = true := by decide +kernel

private def proofRows6 : ℕ → List ℕ
  | 28 => [0x1f534f1513ae7c37b34c61531f2fa2327d3dd57ff742b6a3c4138493ad30fd3a79b1861426f7308310d69a5f7b0dc51b6038b74d05f00b7942d55a9513fd21a21db5b5eb0ce3e247e25e3546adfaefe025342caebc8cad76172860322184f26025bee472c40a84345aa24e423ca895b93f52909c99f21a865edf9080c13905aab493968eba,0x4e88d663cd50262fe0f116d1ad162dcab13875ee46824a6bfcd71b25a3235835203a09201d7fe3de7432ff715a1eb6201c0ffb844117c9e202b0f19b6b1c228964330565c0043f91ef43ec6efe9029cb6297d22db59cc75c779f92371e3f85c8ae802af0329e57a1c4e0874fedf6c61d48c40e07c58fb8cb6e1b4a81c709432c591fd4381ace39a94de3bd48f015a758]
  | 29 => [0x583f50dffe9afd28383ca39a457bd65d1f4c505446436da5c83fb3c2e8f337455476a506095c9d67dbe15d52f68b54d900f62f04c7fe5c8e62b618b6442297548156fcda17d598b1719eb75c1750ee97817fad1e3cfc4d967a4a4a0bfce5f0f1ea21c905a83f96f55984a0044352cc981cae4a91c881c9d1929d35680a8ad5c542f83bd7a58b517377c57ee69640c02f4f571c33a05e7f807db7c5c59aafa8ed6,0x90b210ab9255768dbff6f8d64f0f0127e40979b1a8c94afaf70276fae82f15404633cc7b6273ba35dfabe67ea6b2bb8ecb77d812fc3df61b9b79440c79bfe3af9f9185061bdbdfa2ce60248e4c6fdeccffe2a474fda49272f9ded9ecc221205afac22d99b76f7b08157a0a48566d8752da840dd5a852eeb7bccc8cde1309d50b72c729e10ffbda0e59c53853bb572986a7da8fd5ad72facf0980d4a06d3a1deb9,0x1cb3e2bdb3d1ae772ae546dcf03443706316713258ebe47c674aa96b45e64e9346bed77bac806bb8e7757aa8802145715d708d9168445ccb9a12d9d6cc9a4edf01d716c8f9bafb2fab9cad2b4155e73b4dfa59e13e1ef524766f820a934968efccb5168985f84d9e3ffccae6b85ea5812168c9a786163c688a0f80d84d1e2c3dada54bdbe1201d1cae9a88872ef55ed21473dfa77d4e0885b90585a12965035809187447223680f89844dc048181b714d7f0bebd3a1b092ba9a180022c1d304c09d83a189f108569a933d7a19f4e05976850a9a0d41b875692c57a5a1b0202f27188d53afa554a92049b7ba0de34ec3f29e5c831492a98e89a5e1380de7978d710550e9a2531b2589194b39fb49559f4aa07a7115c3556e30acba840d7f82b0fe33ae501c169724f4c4641f2084a4227e2b239c80cf4c807b84f76e2ba5f9d22e9b48f37f08be8105564f731c9b29c587381cd2fbdcf25975442d2ca3ca1f7086ebb24d191e83b23e1de5bd44c64e28c6dfe7ee09695de50b02a8162d056c1347e244b4ac7c92f84a80902510a016418671b2450a92f03a2578fe65f9bd970c7ccfef76c2d2ea7baf5fa1eaa488f85f8584c99edb6c90c17d7573a4c24f37c55bd1362660b55f6bccf368be83aa7ed2867df4467fc7ec71f11da341ce8dd9cff3dcde,0x39d2995a30edab1e271445d1daa36cdc37dca4906b088705c4d29a1df23d4a61fb462d22c2945b964628833ecf4e83a1ae829c7964120d2423c91739a6d2981742b502df5cbb04640dda43b8a04e8b470974e19b13eefaca8d49ada123c2b839036fe4255e6aae5328383bd59a24a9d015aafe66b47a358c261cab6fae34740e4c90910641b0aa91e62a79c01e59e9b2fff63c07067a90aff72a4e59ea001201b8d4b7afa6e4d1724fd79ea02eeb0d92dad1d38c2150d71738d65fe0dda89f9b69b2404b8c0f858d5623f9fb0b9fad8bdf58fb7f059f341b8704b1f553485e254d3c220578c2bb5843fd6ae587b5ca035dfda23030f7310be356a9c6b1c4833b5f2c55046fe9cdb0341200929e43c2981b43e7fb6f4840b7bfbff2e5d5b593ea03711e7db2e4773e2e72969810d9246b9317134fdcc6905d80d3671a1a3fae829e8]
  | 30 => [0x229bac4ed1c02cbbe86d59f2a486e2b4c9f7b57afdde458,0x6653a0d3e7904477fab18527b7b0e3355da35fac85524301070fcede54a3a006e11172341a4bd8258a16262eec19c2430ace31636686bd13d6b960be23e2ac0815a183ae4d1e4aef6fdc51e6906b4ff6d02a30b20004e724b047c8c0d381d51930371e6709916faa9379ce654f9cac58c95b6f62b1f34ab0e8efc2c57bb2d586751cdf8fa95df67b6d4cfef6b5972d17f9f742d844f78169b7ba596199bad36cf79c2ad3c7d32f8abc12b06ec9f4a967cfdb9cc58f39882e6380dd05d53fa526c3ee67ec1fc387ca1c69b40f0dfa762aa4cf3fc207e,0x20da35fb7f55acff32f1fa83257299874552b6d9aa6a7fcc885a0fa9304d771680d8a0e8fa7e766de7078d5eb26955857573df9fe7f07f97cc547618dee3c7ea6b282cfa247c4a91fadaffd04fe1b1269fe59220a422bd5071f00c8619fff1676176bb58d0cb5330d0e43d37a3dbb35b1211ba2e953f0bd4f3f000e8de18ebefd22fa074685b27a9ea55b8daaa668b9774204fddf6209b5fa37be2e647e645c3aca22ca6b03aa8295833d81ad8bb023c8540c9f067e21430418467960467,0x3eb3a103a5f25fcd4888dbeb5a1709b757941d3eb7a5eacac5a6c04db91dd8557a1ce479bd273a90515e693199cb4095b9da4d729b127d4a4fefd8f889576ddc9f3863dd13d4aa78521f9ab9c5dc5184451a95b70b72e18e7c83a0a04905c3dc9c6fae1240ed636fa07f9782f0d7e3c0de338a1946e7d575b058f661c4eeef5cf6022159c8fd57bc445961d02f56eff928f1505fbf6971ebca1e75209fb3e3d1f761b46e0c93bca11728a701853ad38406782c6d77d7c27979fbc51783be18c30eafa2ab5b1046c0b33bedc11cfc46d3d37d51534bf2c14e3f6e300f504d28a6be45604726d4df4eafa25f74416f2285a6cb5145e9b822ca9ff6944400e3b770c7031162cff5cd370991b0bf40ba85e3e05cea57b457de8e19bf2f384ce5109d6cccab8af8007388f56a1eb4536169d556acc4b95d293bb3552aa2c313c00c2220fa9a0a8a64cd944c42ed8379f8e44809112f7dfd2101a77a5f9ba53b388a81a0603d36b39b7528b433ad5fd0584e896d795b6d801aa9aa913be29132a3b9ade72387f115663ba2e83ddd9191783e9fbae4897ad80eefb08bb394367b3d7ea1a8580adbdd30374902628d577d6197aedc09ea8fb1a4452f1b0019460e07e533b420ee1337ba115a3c8259b303b2957b45d8d175447298f8c339223c768d9b7cb7d1380842e0aca279ba8d9e5f6705edd89795c4f4be1096b3c64d49ddf6c73bee89c072022d987b83c54213678786b60dee4b7f61f4ff58daaac2082de120f5a9d95,0x5f54e1a66d547bb633d2211ef796ac3744720b974c08207d308377b0de7e9ddad724655c40d3132ba9801ec3b463b14c488fb7747a65b33869df80ce315c3fc6bf5dd016d9abe91788f05475fe353846b02af5b5462144fb7fd916175be7bafc652659451e73128fdabbbbb5c74e6eb96c1311dcf88c15985cc95bfc22098efd775b0d14dc6b257bad53aa0d34b2f17e62b3e40a67176eb578cc92313db537e79b0db304ca3de65a6010e5feabcb999f3cff10bafb50c092de124282a1201e94f63b77f86fbd454d4a6cf0649b7c348e6d8c7c837046e41832156159276fa424afd3b281ad02b95fb978db6734a4fac57573aee0798ddce5631c6264c4c09f85a069f851d2c9adace1bfb4f397ed4feac4883a41eba63e14d0c637f5b4172e95cb5eaa00b43a9dc4346325d142f9557ef8fa4b88958bb442dddff835f36e0d4e59fbf03107c2b505659245cab0,0x237f1a024e6ac649a473408d35d69393bd1056d27c84b4ac7c394efc33ff22f6b18966077d4c7d5ba91bc7530cacb532b65a81c8a83cf4005568390a0fbb41134a5a241884aa170d99a101135ffb66437e5043aee42b06ba10e323bdf038b719907dbaff7fe395be1cef55b4d80c6fd8b0f7493f5a171af7b27c0152e261a4c7d1fb8c9f4efe436d76cda7c7e4f62ad5a253c9acc296beebc207f5c3b0dfae36e81b0019ef33a6161a6108440ec02faf8f6a9a4ceaa5be9e439f953fef071f806a1d6ace5c2dac5b96a321332d894aa44e7530b241a47a1f04cc039dba0773840606be05df10fd083d305d46d73e3eed3d15352c5eb25fdb97edfaf827d612776634fc1ccd4cb48b3da48ef066dadedd2156d9268b5c1d63807d195c5bee70082ae22b231b1ab3b4c3adc09fec8bf5452451633e8616b153d84f4519b3c35e9d494eb36492d7bc9455f04d7df130f03fd0adfb7ab7340d77a11aa6cf8feb1a7931d2abb9d12602fc27493061944c3d387884722c7e7d1fadf627a2697ab5b716683d66b4768e1a33dc472e3d4a0bd222ea6fb86c2763f0b7b9819ea179d5ee7f88dc773a9690d6ef500523d66c887b163df582f3d38e3f5bd646d20213a0f2711bccbcd9bf5f8d95cc13c30a4c9a28f911ee580038d16bc3892c08ca0da781d13465fd642693dcbcc0e1181194207e126a1c0a2,0x977a4f6d416d5d40962267ecd097629b6e15b12b1135fcbee9a966da24024f97b2f0b7c88041718912991eb9614b744678c1a07798296df07d1389aeddbdc8963f2cd70776357809f6c0f0d0f16ce3006d247051d7802ce8503acbad21891da3305f8fd91215c565193ed5ad5e39402177b58ca1c1a3b9572fee66ce6d6c30aaa24f79acdaf6c4518b9467a0cf0bf7d453bd0acfc5c5c6fd3539c6617789c290be29b6bc7034]
  | 31 => [0x2c514794e4a949c6d789ddc883c23123b3a81a718904802f57014d3eb4ee825b799fbec34983ee9e07c2c91dd0ee1070f4181edfaddcb0ca0e622430e1,0x1725088ee669a0f1da6b5e05fc39f333d534e7e540bf5c64695c01226203eb921289a2b4651414b2c237aa6606d5850e6ad249cb06fb09b8311d2141825a521759f0f1f78688a8de3e2a0d7cc0886934c3269ceb9834a8f770842248e7c11dc93e6fdd455805999c74b0e1f8122f7e86807d111a0da2c14606d8b8faa3b36c2b8063900820e6cfbf84794a499a825ea9cc8ecb2205f4d366dc152ec8e9040bc7d1d18a4c7495ce7e9246635b520398afe0702823067250857f71682d1ce41e326606148e4abdabc521ea376c721ddd7ae67cda9c52ffa417181ee8c349c09d955b5d1530c470897a9ee43065fe0dd5f20725faf0c47302aad9af91205ac033e278961761b6427689630a16f2ec2a0f0e8d60a5c688b338ba0b47d509bc359ddd1288821b0be40,0x5e5584bdf8194d3038c2fb95576d2371b383f930b9dc7f3578dce1d945777273f97bf9da14a282f886c0d8b868fed4227debfb7cf77f0a908d1a54fd4cd3fa4bb5b4718ac108e99307a3456d7e06b21988e3cc971ff9212cab3db042e8f01955cb85b0bbf9009553afdf9596ca424feae5ed1968fc0697b5ca4972aca43a08710e70f88e25ddb1ed2eca5e8ee74f043b4add253995622fc5799e41d4a2778787738dd7496155333019595bb68b4b81e6add8f9d746e042989ec796c87c0e887608c2fcfa232f5f98f287731cde1209df7dafcb7237dcf64c56b84d19120ce0667d5cd819af59dfa724,0x1c92fd31b47404f83910ee0cef50fc9ea3da51bf29f17e15f0e27da74b292c1d588c2b993fbd2739c85b8ce4effc6babcd361d7c89fffc96cba9a5e7819aa54bddc73b99f97d85db0ebda4a5387504adaa6ddfa5c45b9943c20cd19699ca1006032251c6f8822ca517fb64c903d37fd8606a8921849fad3e987838b404d218066174a8c3bd24e6e1898e800f5065fc8ccf21ae2114239fccbc990bdbbf36cba21ab1aa27671e2cf86bd984380b68cce242f35a84ae5136a6a6d362722471ad8d9708490df49fba00b9a93f3a1f59f92abce3ced708f5c8e4194337e14b97c0b1c7007661686d3bb7fa7384e2fa510dab656d7f75a3e52fd8ffd62c6a20ed1a221814209efef509eaba55ea07495fc25fcb28316d2f25c0068a728ffc7b1aae5f26d7886f8ee9fb5bee6375fa6e048c8ba25e72bd89242b7bfd9077509f558b9bc85e458e1e4f20cc762955ee1affa5044580e38a2f69880bf8df32f9d0494e6f66bc130b7499ee19995c6c43216021d855ad9b3f267ce844925c32024fc1e994f0083a770a12f3d03c21a78f46a0cdab6e11f675aa8bfea999c1cc0602ebc2502adbd02668fd791a9c16721b660eb6bc0a96e96b8a8790b78da96126466928c7c5a152fb04b1db4240e83adecdf8156dac1602e1f1949aad8287bd1ea0f3945a71ca989818537c9979e274aa0055e2e0c5109109edaf519a6942d22324eb78371b4517ef38a7d65b841b54c29fd90ffebce989fe501aff93bad33e6bbd12bd880098005e7bf4077aa4f7714150bf0d311914e087a115ebe7ca1a09ff26df30cefe3636b3a0ea1986a902011d347bc46f06c3c05963a9f42153ffb0765b4dc9d1cfb23048229f8be1f199c7b3051251195003831b344fce098b7acc0f3ee94,0xbf97fa6c46f2ed45c62bbaa36456f5fef63f5968657e7795c6482d0aee090e2060110e0720716581479ea5533ee31485088acbb15cb3f608a1c09d12c3176ae4ff9710998235bb6f06080e4a45415b0f84d892f6e7206c4b126308e8a6808048d5ba70b08a1265b3c125e0a106f3cd3c826a96262e23c75b959c7230172b71817c8b7d7a279aeb3bbaa2224cdd3e010b0490061c09cec71eab546f25bbed2c1ed1fc5da2f7623966d2825c6fea4eb1d2f030dbb7e1eba9d99f5737ebc5cae33ad3faaa1e52c32990e426be672f1b78fe82ff7c5b25fd4af13f038d3fe20c5356b01136e25d7ca2822eee4b17d682b61193b8ac9b15abf4c0c068c5724fee2c06efff7069b5e17e7571139a9b1a9f490461b01c73f838c1769d59f07f17706f7fd7a5b6a03b14d87ef8efdfc3af041c6432a73970b76b64b3a5735359b4b2ee7f5b2899d17c31800e6c968ab,0x28cd16f939dd1eca6bd71e6dad08b6eda20ba95e682b4709741cc69e654e89e8479871fa3b7e46e68fc81bd12310e0bc5e4c2e495e452371e76c52ab99d379fa0856686ce083a0a7c32e01a973a03c0a1ca133daaeb4a2a3a4f6e3cdea30a07b4fb9469956c5aa92c1e3e240093c8188be4d00a8f01b81710b0b42f9e1aa8153aef16fb122521384aeedbcf132e809b690058df255d14bd20dd6f2634f6c566182331e5e79ae3d459b04364f503801163ac307097619e283f2e2e1a0a202b6d2f9a812dcff90acbd222f3287c5f302b63da0cf052356b66c824723e0835f70423b453a9c5e075d73977b429439fadfa20a8c16032bcd1704e1624c11208370326693f3c4e353df03a2a037c9c9909eb45470281c97e1ee68547a9b914cf029f2f8a3af64da1c47e596b2bb2e3be88d3b1c5e053bfe6c30e4b39032c8242c8ccbefa670f01989229ce7d262b8452fe541149cb5edf1fe0da53df52b63d6f463b61a77c624a40caa4eba5935dbe3e49d647f7807b6e438c303e118ec4e6e7de700c34ce841dfa0ffddcba408a4df95c1e0f9587327b4a43939bcfb68e581d6003278d55fa2a287b8c9e864ed9172995754759b3974090d32946746885ec3d60e348a61cbb96300af1fff2fcabc7d89df02b4047e08a0f8261fc5ead72ee6eb683c56ab91e700f551b8a177636,0x27e1b9ca8a183f14e0e41eddfa5804227667b473f352121dd4cf80169abb5777340f9e088c070251b92c0dfc51b169dd1218b4f0887d22ca91c326c13ddac56dff8696835e2fcb2460f65ae3f0360df4594aa30579dba4929afcd8cbf6a3cac32f62f6f68711dc86fa2f37965e13f82ba69639e0257e156800b396bb873573c1b19d0ad63b9c1091a52ba233643933f652691e08dbd7090b338a6f60a37be5c8,0x4c6fecfca1aca2df2d39db681e18d79c32d24f5df4fc89cf45f686f4c31643ec29aabe66c8bcdf33b2f6bc2d23df184eb7493ca46cde2b073e06bf5a3e055bd37eff572abda351f7a611ea3e810bc5798a812359b195f31cd540ab4fbc79ff7d50a8ae47b5a91bdd86586946f43294f46444426db0ed1534eb73ba414e9bc0daa0280651ff7c3402bd9083eb19866bbe6871efa]
  | 32 => [0x38cf1cb9d17076b2c1fe9818b480a4de24398ac51d19dfa6eeb71e6cfd0e60f12b8efe5bfcfcec528dc2686723b13435d739c2e3d41c16ebfcc106aaeeb709e2ba941129f19100d326dabe825a51b4c622a5c605f7f6cdb235a20fc722ef24b12bbc5a2de495be070b4b1b7ae015b5783436de385c3cd9c93363e07a9a5b9e71d7ff8cfdd1cd581f7b9980acfb4b5edafde69df0a2a63204c914a31bc68cd19a074004f5da22496300e43db1fd6920a33b9225e6d225f676a1e36884fe01181a7e24aca42a0952cfd18c1cfbd4e5dd0fe03e2f7963a293a6291ed4673f72719a9b8e216b6c46a21d893aae0d379ecae0de7da4cc04ab1045af54f9f798c001b1d1daeed0c8c4eab55e1cb48c8ca1ee1659dd1b7889658c78560e806610f423b987b0d8f7a3c0dc0f9259ab3159e4794651ba3f02ab9919c2beed5b4d74e1a110c020eee53ea8aefba330bd8ee4c52e47947055872532a28c4959f940ba89c78518388ae4d9e35c9b5e0472f23cd35232c9f03885c8174dc08ebbac25965ef90fc157578c5f28bf43f6b7bf05806e982139b00cad29d,0xfcdfcd3f6e73c2fdf44451ad2e00085ddf70b0157ec29dd6885378165c68f6c1aa9e175fcfacf9d9112b76bd53f5308dbd4ab6ef1ac32e9d941834eaec39ae056e5de8a0d26660f15cf41ea5048691b3c313f8f0f7b4d64dcac4ecdfc0ac14ccb6d198b31a91ecb445ba98bbb77100f99898c2148d2d0b4b18d5dfd9be3126814603f9fcfad3b876e57d64abb2e5114ec2aace2a92a80c0da8ea126c04aa20b3e371b29e08d0b1f08fdef529f9627385e7f52f86037ab6b43ac44781a1cc1d572b469ac85d55d96341af8909aae85eb2a07f39eab602bb04ceba6b89cfe74a609bfc3ea789f68606bf03243f8336ff6c8d9e12f4b6f604a917cbbfe9ed6acf1c4b5a6a72359876679a93b55ddccdcbadccd85806bbde19c73d95154123eae9542eb06e,0x149900edfa59b698721829386ad5403da35ab345ab0b2e5695a74afd31a680d6eac8f3b6cddf5d7d7f2ccdd3d6ebaead9fca6461f0af40020fc3d5a431d0bf12e33d9486283bbd5617435d868d531d3de20449ebc7a6f5cfd1ef04e3a4e8cceb2c366a7c55b1ff7643c306ad2d84f59e75bda1d24dd83c82e20accdd90917919be32c078d6275383a1b2d9fc80f0e71faaf534ba49bd5f8b982959bac7a39de49ef925bb8903131472b145eec4bc5e483a1f70dac46553988e9b451b2f9c2030ed6027ea3a80e4e70ca31f7099992e4606f6c9f8c5ea1c5eee562e33cf1eceeaa91e444d15f0257534a2fe70ddf3dce5efa51f7cb026c01fec195dd12edc456b996eb7d7bab9046197227393779c56c32f440009870f56d83f10e606dcc1368fd877aef48a49ba7d8e8474fa78bb3f70e5be8a1b8a312066750cc9f773e19ed2a03ba9db6069c4519a2c85c23c469ecf6447aa0033e390f46e5c81e4ccfc7a5e8c47d2b8fd7e936febf2fe2bb69bc040012edefbd4d5893f57c4ad911e0d065930bbd79278bce55b05f8ea2a83fb1594077c99e78c506c255b5febbb8124f4570b25f9fe4719ac9f326c85d0b9ce7e0d782c11d2de9d76eecc581872ddfa4abe93ad80ebb594524ebb306f7b4855b57f5f50d9ed7871de098e5d39fa94cf9b87114b6fa46b49f6f7b7cc8a6727661f379523dbc35ca4a3d10877d9bbe906f5c84d2318d988403b83fbb8ad90d0fee759ed3b60ef38ef87b40ae2613a6e494c6e3603b080203af11cf1ab0c297805769355651367903448aabba41f662e988ee97b5618e043704f6165fccda77210ba2a81b50a5a32442150589754f34662e0ccf81d690737d7d55f422a833ccb7c3f077efce389600cdc5a590a008908e25210f7c9c7b697de6a8e9d8c7c437986ff83a5a8d3a4bee7bfe19cc3707a295ca1e29fae4a77e6da7d49689b833badb31915f63c1920e0c16cf96f98d194e7bbfb52b0f11fe8dd81a0a89d4496034cfe47df8ddf0994a49a7dc914a186408146faafe40ea0a0da6cd9ed1001ef60e23085abf5c42a9640f9e88c9,0x254fe8699acd2fa4afb164b8f48aa034bf6dbdba98f9f681f42d098426c7bc8e7abe13a39054d52982070a00e99600ed459386c5ed4b445b164f0ca9bd2fc1a081beeabe141cd180a1e25e49f9b9dce90c7589d6d0568c467fe852e6031563cf520f44adddc9ffc6df051ad35242b823b7de74b2f4cb9fa4122f32178fa103a736909e7f8b9fcc3bc5ab66a6bb41c364783817200248e611effbd9ef173bb21d1c3b540a56cb6c7cbfa003618995c8d6f09608356e72a24c8a59c29200a4314810ee19b2038f14b29d006b83b26aaa8012e5a4ae6cec2daa4a858a5bf00031048452ae62f7391197cb223af945fc4bfc0347d26b242ce90e96562f554d78ade7e1fb54de225688da2943e1ac2cbe658703378f8bdb742311abca8896eeec536219d7247844ee87324d73b09f51f3daa8079fc0e93da6d194550413672d,0x541dbe12f30b8c064df2283cc8f09c9ce44c14431102ed9b4bcaa2f56c6018d4bb55cddcc28e62c7e5b1d29b0d1b62e9887f1f5af81a34c14f9f4b1c4c3d9fac3388682d068df40e01f6e04d4147e84ada9c1a410c5dfad0b5213193aecee2813150f86e9866095abae57a5ef337128af222460929a623b16cdea61ac8af9cbf0046d722d289a6cca6949ade77210f144fea5ad0b37159b997116f04cf00a28d59fe96bed2294e9ea3a49ab6c4793539538408cd9c87f7030fb0bd781f9f3e5983138c7e13cce15cfc0127a3c527fb272da55dae46f360db3958d9b9d81df8f6bd569da58c34695d11d46ba29100c2963c629c0cfe7542fa46cb8c7d751583b7a64eb47e7a086c33dcb9e7d6c256ab1dfadeac0181d3a70325ebc369afbb4927d79d44f24f8f70e3f1c155a33916bad1bc15458540a0448ab9730932db7f3dd2b053a62c1ef4ba21cee4932367e42ae7c64fa532db8d320fb65de377908b39325e501684375a50c9e6fe31c39dcde88e87be7bdaebd530d1abe04eb16e2072d4832063312f578a5c804f54c2207355962e5446c0dcae88872234030d2de18395a090021ccf0de6f4d1deb0cefb5b41f6036e69764cf97ab44801c58fce83e81b2b334dc9685b9a1fb,0x47eaffef631d3b6d09d3bc15451ddb55b2db809c9c9e0b83e6c72f8f50ad0cb26e17f9414f75560689e7b1e97ef1545b29de2759ef8f6589fc4d5edf73ec70fd41708d75907a2b97ea3b8dc3349b81777e21ac0f69f11ff5927adeccf777437eadd8b45e665a6c5662563c7ee485e72f8b705eb960a7d9ed76da90ad7427471780331d873598bc784919d3d,0x46bbf3f8ccf28d0bffc879505bf9d2876722f941129eee3b51e402444abd2b03074238e5a0a91f4e9943c5c8b16b3f39e6f189951da94c2d1f0687c6ff9c78f0c95bf069f76144dbd155667c74b9ec7c63c6e370811b911654b7610cf1eaff9bcac5cbf53c8]
  | 33 => [0x34c102172931e12ec0434bd5ed762d6b204b9d3a77c7816c1291caff368e3a05ded997ca29059e594560130f726d6f4748dd07e367978b6e4723d94dfb80b5dd224dd21dd12acc6f7839d1888eeee1d332c003b6cb8a9329eeaf78ccf9ef8dc26dd11e973aa09dba6219b0ee9870bc7bbdedf1302eeec19bab2a93ce4eaa61b828c2a2f8c6c228627a9a712ed78d10bb2b8113f4ad8b5ade4a1c1a12555146166ec50c04973a565b6d748f0b977f4cc3fa83b71b5c23c32130a27e1d90f5ca414e3d9f8be0b1d2f5e9724ca8c63d1b7d5d4270810a2d027297df1c3395ae7c000f2748773fec85b79a25c518319add3fd55c9141cda01ba51a6303c19418fd8123bbe33c1fe329be17c2fe81674bcdcf47c95b6f4b7859ed343d647ba71b869e6421d3794e2304a21e9efb2bf6eb4942d65961adc8bd451559a862e69d65004e7b721b6ee52ddfa3ed9ece238271041fa95bcc5e1fcf334415e6c003a0b32cb4e92138f81884dfe70e01c479a2b0d6f23b62df933c663b1842ce16986804ae50170433fd320d07a7d2d6eff3f9480599b995378b1671fd4dfe6d69e9c3e9e24044dd6a2a0dbcc7929cfd97616f4807e665ea7e9ce1b2c0207f8f44a515489c2012648360181d554551e65786e88e55678bfab0a74919e9d7ab69b95a1f5395eac38ceef6edf6fc487eba3390b62b70c7948fb7f24610e036ca3ba14f43177c9bb03831ad70c1bd7abb6586f38ae113622f77a27c569178e59a0499d18b88ce14dcd07eebd36a3d754e258469552b9cc054ce50c1795a2299e5335b11696680f3d8fa94bf9b56f04f0b92e91e2f529261e10df89c1137d18587e4c4cf7d7c58f7edff8c647f48e7956cac9e54d406439ddbd8f6f70455391f87a722fbc77895bac72c84ce1e11981dde6df2a73ec360248adace1cf26103cb11ca4d392bfea9d6ea4e564813995214b79287084bf58b54aadc139dbf34ddd311e8c8f713fdfcf90d9e3e8c36ce473674840bf1ae2c04c0dce793351ff24be4f8fd185e419388780a4151438e4ad34d256849133f97d927661739a1c9c15,0xb4a40d2e3476f4638f2409aafe5554e32c7474578a9ac98076ec478efec44449b39f4ad2a692a8004fc3354d35dc87af985f79c596c18768e5a073e6c44367258f876c1a0df3de0fb108be159c7fcd50874eeb51e935a4cfbf360edb14db6dae0e970bdf077f857258e89edbc293a5c74985582c811835b465884de9e330566b53199ad6d95f935011551a14b1c6e20db2334eef64e4e31429705f6eca02f4315c083047e52d1822754b6b5444b982c0c45cbe863c5bb4de2d8e767fde230e50221a705d1ee36bd2dfb07a1b831862cdb97a5b9d17683f080f2e646f86293ea519773a4f57c40d0bbbd2bb9b5747e043f0bdd42a717d9aedad71641dbff1e36736763393588252d5362e1f7e98096f86e622ca267df58c2d98e875bd61c6c3,0x2ec6b78cf0fd71db428b9962daa6f39fc8865f63e146986041e235045c641d3b76d874fcde1b2b882ae734004ed51f539da18f31e1dd58bcd467b2fdd8b104fc391750af14fc44a1a29acf19d7a0f16d30d197657d6bc3f501d934e68dc60dd8fb505138c415827e2377d56dfc5c677503ccec79647eb4e66b8041e9c0ff6728c3b991484766f07f70d0cc6d6ff1c46a5dc389f1008389bab5de51574c6530b7b3f18d6fe296a507fa8e41d37d0fc71e069dd8b08c1d67e5e37800424f62519d00819d178cb74a8653c4a22dee73658f62387ec951d794032f80ed62cde21410beb7a4d06565c42503a41512627b0b836dd49f0f875e5a5b5ff7154500dc02cc259a9b9208153e0865406b99501a9cb710ff0ba576e14db102c3fedf690070393f7d7d5c7018064eb1e02df53d99f84ad9cf1135ae361e88792cdb9518753cb22248bc345c6a332a60e01a8e92599958e9b5af1152df11f21b57114b7b6b0d939a0aff1c803b8454ca16bd956169cd9776eb963f47877de161b819ac46f985efcc624b33ef5d0728,0x469bce92bfa74ed552433b35af9b4e8d7ef8a48063d9e15edc42476db758db4959f1a9d1d65db31034502a7ad53aea1161a86596fca5b378a1e9e1c656e5bc53bb3a3af746a5baa07f26c9a8745789aef250613849b99e4a9f51e73c707e2e63ccad190b69945c498,0xe7a4a218def7c88b27b90c2c7ff9f90679ba611070917d77e36e]
  | 34 => [0x301f7e172ffeeda1c5f5009ed8236c4c0b44655d2a8baf3537cf42c92753ce82a5d741da66ab79ba84c73094acbc16612951f5514bf3370f19146b6a5a8b1b6618048c85a3267ac71627ca612f64c17609841ac9928aa2de067ddc9df447543fe30f66ee3190ea24ad34a09ac81bd543eed7ffe21080a29272f9d506dad7b4318e0fbafe7e5dd8324d82dc046026c2ad1ea375fcb1dd4dc32701767489429648f5d7f473701ffe15bbe56c1142a62c2c88122719f2a706f151453b26fc6cb32472a5925fcb6d91770f87c3b25d27b6eb61ec863f47075aeed52a368ac9b11b0416916bb4e8f34028b9114a3e6cbbd5d0a4ae8145b007fb54c6058832eb115b9842073784a3b7ec0fca3d37b83b585b52fc785b8c855e9237512dc51d368dec8a95c62289da8f1cb03,0x25d2f072b8fce00b41a4ae214848105f93b6363c79bf19ec192fed99ff599947f8c3248716b5e5c54737d4135f846d5e3ffd091964f]
  | _ => []

private lemma check6 : ∀ k : Fin 48, 0 < k.val → blockCheck k 6 (cMax k 6+1-cMin k 6) (proofRows6 k) = true := by decide +kernel

private def proofRows7 : ℕ → List ℕ
  | 32 => [0xda7ee8e27dd210bffd8661bd062b1b09f3085c1790bb2e3c69f1183c42eeeef74c70178cde4ee38182a18318650a7bea91b82c3e47c5326141de5d08805121aba8743ef451e2142d553d8aec88ea3e013d78a440a47942c83b61d40ab7f53e418f6f0cf67829325b541a22272322f1e956abecf706b52a14c90a3e3178cb4e51e51d10fd0a283eca357c1d3cf113b3ea4a68d7e5d7d58bae7e65835542cc5ceebd265c80dfea5f693d9944de930ff2f927f41cac3c6b3c9ccbf,0x64122eb35e25f45abf5062b3622d76ba19e313e675ccba646905ef53de5dbba8921c11a7fcf445ee7dfe145762c349b2825523477e32201e909234353897a1ed8d1521ccb2b301b2db35ca579083fdecf6c9ed2745cde8443707229a54e70a13cbe926544869e7f0dbb0ff31133cf42c1f99991dfee52a0465006823211509beee4edb37ba9f8a1367b773f3927606761c7200bbe1518a3a23172a169385a41d4234ecbed88c476faa3d0b7932a5aaa196105d9e8be76ddb6d9a31f6afb507856c829f9515ecbf]
  | 33 => [0x22dcd77af2d901c98683fa61f116e2a3272e31affda260ce665de6051921dee7584db2be0541e9eae07790be8722918bd0affe2cea9a6e7d4836ad35102d7814fa9844fcabdae5e98e3c57323c1b0a2d510fb878baca1fa72aa89517f5347a72e37352678d0e7581d5f89a19fc591f35b144896be149b0642323b39ac84b4b881409064a2bbaa9abbe467b3471036daf88062ad0623ad333accc8228f5363d5708f03a39888d59691bbd303e76bfb0bc2201a3dc119c73281e5471594b315dc77c861a3d69ffe786ab2ad455857724acf983185e9cdf2a3a2c2cbf,0x394602ca3e933c946770ddb379977d0e511b438e8187a278a4b12722bb49d06ce4f49b6c2cf3efbc14229dd0f61dabff39dd0ba139caa6b2413322c905a87214d9046ec13ece36f5de8825de665026c598f26def7641e34f93d1d52577843c5947471ab2e49f27e71c4f22499aa2b0def6bfa038afe36cd6da90e3182d5a72d289954815ed632b14e5a4e8c43caad7cf41bbd76fd017facfa81be55cc960123a125e45a2aa4a0f0c7223b300afccf8ceb67d00dfe7b07e60eda4aeef2810e9984f38dcde00f33541cf041942461f4bd198bd2f400d89b05896acbf,0x2cafd2bff438fab75f36dba08a7afb2ec953abbe5063a66fcd97878884fd2ecbed64b5db8dcab9b05051f57024463e82bd4a42a5e7f069d43f47dc01145b4743bb0db66d7eb6a3a804dec923cec822ce8f0c565b3fbf09978bcb714fd35c3d8eda8e5995a00dab9372ebfd1a65ef604b7e56d24413982af277797b9d0e1c9f981f4a9674d12d5f8c8bf4fe99e2ae73737b02eb8f1fe8323d7a1583176964b65f8621a029f5b177e8ba838af4943ac48d52b6ab08c97b3385ae97eeea4e20cc7b8c08d1e9fd19984335523283042e49d37a39107de93a8f589801d5afef5e60e6c3e237db53c9ce6cfbfbef97f0872a5c7ff23ad64bc5536a129f5c8cd7f4a06cd03f45954c524d878a5bdf536113c5171f70ad51b6b60c3fe54f63fbe175fd4c70361bc854711bc35ac7cb5d47f6b8a9c0a5c0a59bfeeb45c4fc83e39be9d0a568b68ec298fec10f85e531add26413f49e67ad1e5f37159c2d6816abdf4223ec64c61f86be466290caa7324a138c3e8341766755a3e306839f284eb2ae322f2a45ec67061b7132e3fc0360140804fa1b88f20eab235151ebc12f1b042c221c0f4372299c4bdc1b9ff8c49163e50e27eb11a49e960fcf4aa17b9bd651d42e35ee2ad6e189e9d3a0a2cc46d59afa79d83bc3aa0aca1ed7316a4ecaa1763f673c7647d0ffdb2b456ea330713ee3cfd4b897f48ed172813904d555f92021ca2f548846434e19c7c8309eb84f2aa28e5a5d6e4ea35eded8897e20e6bcba79604e768a8e8bd5c41d53dc88c366e15d9d8b1794b77aa715f78f616c7b83ca802d7256c8c8ae56e7d865a616f681f8301b56dc0ab146c6921352df724a4be5a118dd2398731704262a93ec99a8785fe805ebb190f31bec5ea0b83c2acaeed698dba43b7aa64525b9812bab92138253dace79112ccbf,0xb57d56302a4533b41a74abe7ee761c52d3f5c80cad93a14bb5b6f1854e5783fdc8f60f04b3ca99cab7b85a7fc6ee30aeb7fbd2fc8d1ff303e9fa6fcf95b112583860d4c62bb219348bb98ff95587034bcef7e9549b68dfc8e11cfee3a693561e4cf325560cd0ba6070450caeaa8814ec2ce51d8c3177b8035e48580518d427c574e5dc40ff2432e87a2f4f539232d6c88c7306a231da6c5a2a8e2962bc3a05fc802c1e047381046bbed663e62e792a638dad8907ada9e0c22225d96f66309fdc1350ac1ef2be7580e9de395229d67541c365e8b3b5f6cf03f5eb68187a0f51fedaa1976ea2e40ee857a9acc3a4ef0e6b679d61558957f39dd3184bccbd4d212915ed77ff82ee9e6acf6590b1890f9612cea2e2cc0ab3baf56ee74431ef6f2656ee3a27d54efff1688e18b9587e86524d1217d635d9cac7e4331c73bdb857dc10490d7bc187d55a8286a1fa8ddf19ce2b1608533e1aca9a83cf1529b5179b27e2ae652e2e0c83a5e252c6687dadb3ef7da984ed376858d2d324c493a3ddb695f3b408d252cbbf259ce3c74d8895e6b28f6b53c47dcdc76a465202ec97ad32a051b52d0c57be405b562b81b1318ab0dc8242c7bab88cbf]
  | 34 => [0x11f21cddab792e342fbeac6881a36b7a5df6d3991fe125a770c61b1d5e34484ae011149fe0563c8be6e8c1b10d2d6d66e5c47f5304a543df5fc008558ef1c3796c1ec0761e29189090503e518587d122d4368134502b2ce858db57859736b8ba16ed40d32533af0f486c4931ec62f9e119bba9b76b9041ad2264832e4d55cfc531df7f6a8a0e215695c1928c1d39535a284f81b5081d166ab3180e6e78740687230c2727177d395d9d03a8ce3b453f9306c1e8f9d4956a2b668fc43bb79f5ddd389b4ef151b10039cc282e0d7c4fa46c71f99a969440a168c41a0d240112b21ff37971618825dfe0d23bde97b2c1be6c2b1ec80a0344a2148ad2ad898cbf,0x13e5863c259f84f6379cdc4cbc8cfcce811cc02c6e739008237691fcaec8ece5f51ab4bb9be2e63b049f6382c5d5a67f1895bb17d9063664bcae14e19ff6edf7b3210110d3262be1bf0cd051d4b3abdfdd6b8869044b1cd4e9e65fa849c74fbc29fbd8243a1088d64eb2916e4381b834422db4d27e55bcf5fc63b70183e92d3936e048d99f488ad4902b8d3a90a3d1b6f2572741a99bc0b2e255fe37bb5ece09b2e5935183083ff16d171ebdf335331cd3be5ef19f7a252d5693b2c8c3f984f825d988cdf8a746030dbaf471be209322483617f7255789c3b9dd47f78a3376e146e08c03d310395c3ae77d67c2f13b652d6668913ff529758bdf6aeab8f079149b6daa5cb574b482a6da22cc702425dcc79172bdbb9bbb78312642abf2cd72db55a66f98260c7ec1cb5e646fee705611cbb174e29af5c0fec710ce98a78ddedf4716b87f872855c8c5c9046d56199d3c35ddf0d576a6753f90c73f4a01a5b33413d4e3bb2e114d22a4ac2a681758cda7610f90e961539590c33e32083dc5c4fca999974956ca79fb2ed7c94fec3d26c37b4d339e05f0434ae4bc4d3f4f3458f2c7fe718f42ad39dd267a67856b27febe73f7f02e144292636a6b18b0878ed713eedff3acb8d545e04b8db9e6b47dbe9d8e582a785c0186987db9b740f323d45012b01be56509894144cea10b80667a14065f715bf342377ce38238f755f38153fab95f09314dd214bc9b9a35674ab85fda84d77ae2e50c85cf3486db7548e9e89c9725689052e48972543da9353bd99b2055e35c84c45ac2b265f936fa60f5c3150cc63d5338332581605516bc853a2ddff39b88316c6865b6fea1e631319e131cd7bf67406af76b94e206a600576d459716e350365daab58fa326e68df185f19aeed37f204d65abf0e3890ba2b4f74c79c7a610e51c0f6b89f0b1e4b27cddc66e5b7285b6de84d500f5adefa6a77cd4335f307da26943f92003a44c11954a7bc67eff03eb87318364ac82dcf0a334173be55e5e86df56ea5d764d592cbf,0x4521f38746bb5fa153710fa9deae72c10ee03b0f729ea7d2e8951de84b0a03d8c6d3bfcb2695e4f5ed314c9bc5b0d6a92bcd781f6dc8f79fdf1fb3299205836f50b00b789aa5e135c32fdd8e82d431b5a9a4bc956e2361407a5e032716b9fd87bb35b41db4c80976ece6c9a70033bf95773d74840ef8db9cadeb18cff3e3a6aa86ad0fe9324282f4ef88274f4dace1650627763c0ba78a364835ab2ceb21eb6f66fe0d8c650fdddb05eb46782802dc2bb0c4bdb0e3ffc4d28a820d5ccab545e9bcb9df831b4577d6f08c0ed4dd1e6ce810998bb9eb805e0c73cde97cbb6bdfc665f9636c49978a7a2ffea2ea6f230ab988cbc8611bd4ac17d0ba40a0aa16592c7873e5afff4cbfc9101fdfd0d27ff832aec87a48e80c4ff66808778953222ab73776e4ebf7f53b51c99193b7e6fa5e301158190c40c9d4be58eaa6f05560cebfdb0c9c4eb7d620685d379537d17464bf115776290638d4818716e88bc2d221c0291965d5c0f54e229be1543fb91241c010703e9f02bdb31b6f450b0a37218c9e89e6783805adc271c7ee14070f5384deb932cda46a47407f16af4b0758df4c10a05b4ff76723c748ec554ce88c1442a6790abf6868332d57a36806b628cfbf01fb92ccbf,0x131c13f8c138a0b02bf9d1a53984cb9b39808598fb1ebfa0c1eda75fe88411f39655252173026890e0abe3e9b1a8ec242163fc0e6f0a26c005c12a3a4789b6562c0e90d4e69d39b6887e89200c13045b64875f165b71bf402375dc2273fd9f68d2eccfd6e1e3ede31848b57b4d9c4ae145d1f6c34600627f0c56a8dbedbe0f4f6cf267a97a749b768f7f55a799e2e76b04ecf876c0c7f7f72c2854a9b0f10b91d9c3daafb3b7e0ecb282f873206275eef228785138a35bb29b72714b6150882a4fe43a1152e82651d29cf0e602964521f4e730ae6be688ebc0c928da3d346e4d49b686d1c1fe6a590abf1ce8c0cf0df8cd8e6663ca8523e30688064308a44573cef65a0550459489d4fcdca604bda88ca28ecf14a286f89a4b1890fba3e838c92f290665888225f0ba30cbc1786772ec1aaa35af3ef2710e96f0ef1b9cdffc469634fcad4da0cac086b16599395afe336a7763dee1fbfb05cd32447811acdf5b8241ea8c36754cf962cfda65b1694e602dbaac920edb648206448b2f86545902906bfce6bd7ba366477364f8c33782951403414506bcfda5c385b5862a8883b84867fa449653e9100280667711b10b67db3c4f048b0ae5765b873c3bda2e929df62c79cf91b0c55bbfa9a8742af78399d652703184e0a8ae079b7c6ddefa96753dbd1f6bad6ebe10cc92f9cbd2e9233a6bef8df5e83e4c5d2504e6171ad3f4f9ab99168472dc4a1d248e76911ef24fad34b76d32e50577ba63ee04bac2e101a73f8603623839b09a96cdbfe336e01f006039083660f1e1cd1c58f77308cc8087d7b6bf43666bb48a7bb3d4bac6caa92ae114e84ff72f4dcd0cdd2eb96a9997773c1ba7a9cb24cd55992b1e12d853116ec9fe3ec520443f075fada32f6a7aee3ea94b01877d487b5439a2cbe580d5ea9f7218be176eb1a227632abf6e6615dff1d3b25cf2d63f,0x664aea173f7a238034f56e7254c87dcd800eb75c85e3744db4df1ff13b5455e342ca7e6fe71c8783408cda1821d7c01cc60ba6781a25173ac00695db6c5a5e41b64614206dca7b53752a8b8533eb8f0e9461b06bea8c3e62f04d41528126466a36ee066d63ea7784ee18dafc4ad7574b59817100a46b5143b069cc4cc5af630fcee5b277e2dc886be0d1683653f0667e9dc6589f88646450dad198c2e52a67aac8bc8cf8d554ff04969fc0e1f63dcb583a3a643d9d951ce80feee774d6bf62b30d7e978dc5f8b839c6d8d623bef4f9ff9116998e9874f1ec44def59de94eb3b563f]
  | 35 => [0x5a975037de5d7bc6cfcd0e28d1b41cf8143f799c5a5679954b03a0211eb54aa5104630b31bc5fc4e0f31c07fca57df7b15f96771e8f51fee25f833dc551e42dcdff40f43cb88a7889bc97b078ffc358acd93ddcf024114836b9d4f2972edefee7bcb80776e8da2c962a69becad056e91899afa2415acc1b7b124a6982e481bd2ebd12db66295d4c46a3b7ed3bc233d9896ec367d8fbeb61a943378a0d0a0d2f6ccd4f1cf0b117298aff5e5971fac7a3927968538013e0be3c6f1f3cc8858361465c34d0e6f18f0f7f7249e5eb243e06d97005e86ecd82dadf0094d1f7e08bb92e6130312302a67e298400869da5987b0445fa56deee0e0808cadd42b400234213d5ee102f4c5fdeda048e5c3f053048b19bee130fe33fce42c45707d39eb230ffd7b068171540ec3b3972b03378797f4af066ef982383c52adb9a98a6ad5b17a0a530e7bb6f9ebad2eae75b3ae8aa8cbdc4d1f4cdba8fff82b39b1f474b1faca00c967f71b068389e22f787858330bf3406e9e0d6074b1a3eee62b6ed18db65a68b9ebc1ecad2447057295691e09f384b8acfb13d355718efb06d666d08bda5637ef16bb50758d0a6e5e3edb8f3109daf6ba0941110a2b1751dfcf54596d74c22c4bf,0x6d4451567b7128504863b089fc85fda590e98e555a5739371c9b391ef5f3ed5143d00762e5ad9bc0b84d2d3519790619634ecc6f7a2785a90042e3be62c154f1eb6e95722021a064ba504241fc63a181e84cbdee7ee266c43d1bd07de1bc8deee5e3afc3ee6729734515b3c8177e051ce1dd3abda2bc263dc68d755d5dec5d9f0d144a0790ad3045c180f3231725d105e8ede6868db0e8207f7d80054bcc7ec1514343c066d6e1a2000972e281f1c43266468517effc8a6e5b325ab9d9d6bc8092125d1ddda64b8f27859dbe97becdc07c68416167d550fce527e9284568a396ff1671728b0807199d7a8d7505debf33f504f1ce4ac0d308772df9733dcd2e262c00508d0d945d9abc6a5d72274cd8d762f6359c5467a835e0e718e384300eb33c7c803267a6513ee26b14fbd1ad279fd8e6dde62ef68fd854188a6a7754f7176ce892b45cf0f36a68a9a48286f63b55e3ae01b3fd76ec44f2c895ad70c8fb91a97f9e79f99484059401196fa1b608011c0ea327e91f4588d721c770624be5a3422adf8f6f2ddb06dc41985a5170b1804f1d7e82f5e4d064e8f67f917898e77401f896ea227dda9bd0cc5fc6de68685dc9bc8ea1cf383ab233bcc0dce0135b6f5f183d1bb9646f73c1119fc4afb0ed5e78a66c0550627d79cd4f2f75828757bc3d057ad45e78b5b2914156c259a660838ef67b1e6ee865fd97c41e7674fd4b2e49af1be3ab26c6029468eb98f137475eb6e10f86255fba7c869777441a9ca1677e616b41d17a3a18f6eacfbe31dedda9ce7662eeb119498ef7501dfdec7f07fe37243bec58d173a0b8ddcfd49280534eeb0f422240270d18f929a81b64328c90523dcc4fc0e175cde876b4e76b802de8774c96c6cbe743addefcfaac29c39fc5cedec188ab211e152431dfe026c31dd8f1d5a80368f2016030758d63f,0xe941d2c01e7fbe3c7a7866d3088750eb6e476486753c3227e1a9b521e4049f1b8f17cd6c9496bd9dfbc74ed863a6bca0be4b7421f39b237cd5e145926d64b00971a8f86f4d30e32d2cfa3e877bbd56e288f8652f2b03172ca9555d8b00915f0bdee11c82da6ed3c86887d0c7917c6fdd0b138cf27da5614bc09e06df0512fa420eecd99140540ea69b81e5cf6277e920dc2c755b4416919e8c298d1500e15df6804ae0fdf175ee114fcf51a0fb4af05ebcf7fafa2fc27a2b41951944a4e683b1f7d966863420b626e8778699ffdb7e6d83ca79f695199623563f,0x61f9b26577eeb177e849f3b73238f93d1e393f6bc65a5f546f86be173098a2568a4c93aaec13996cb943c0b163a4fef4e7f6b9d024c87ded894de67bd09dfadb98160eb3bc99aebb5885b137cca2b61c77d4c086d24747904dfc08893be431bbf4984b0fab73f3edcccd788acea56d874fc327dcbbb51f8cb328b0f9d4bd3b5f198e818c6a6b09d8da36921163a5f5a7c5da6eb6ffcc312b548ff5dba7b9e233aa5f5c3faa789067526163d5ac7c780811277b0e7c4a4028fba6d3b4c53400a9609b8b7e23e3df5e111963f]
  | 36 => [0x1d46bcf703ad83b97de995da474719882ae52d132ffd4a78873cee1b18473ad74b4d388f1f17f8643f7ad1b455d7f944da05f4e47b8ca2c5fd8e20699243d9bff70a02434f47d2703b755ffe99102ad0cbf1471f8b3697129a406319b7c8ac77108fb69524b612f8a6e55039f6cbb94fcd3ddc5195bd37a1426d4c638b01f3b2b19da57f0a09dc0d8072f6251735251bf5c2fdad10f98a66d3609ec4bc8c961e9886496d33ba225997be214ab97efbf7a0191626bb5229946442eaee0a9865148d63f,0x523ae3af739df284da39df9ae99d528379f0496065caf64f41af9c8445752bf0b3c6d2f1b724878d113df19cb91d20912e036b55175fb9050ac50c2331ed613b83f0b7b52a43bfa7bcb59eb5bab05d295568326ddbdeba1a2318f27258ce3037d03b9c703f45f23b2a0c2bea132c50621e01c84e3ef5ef295660f546a277b6559455dbe72dc2870512e9c723e805a4098560ce7d63f]
  | _ => []

private lemma check7 : ∀ k : Fin 48, 0 < k.val → blockCheck k 7 (cMax k 7+1-cMin k 7) (proofRows7 k) = true := by decide +kernel

private def proofRows8 : ℕ → List ℕ
  | 36 => [0x1ffda7ccd65d3c4b5ed8c5ce0465ebde2dd574e5cdb5df649ae237df10e9a2bd048ca0620fe02a00e1e3933ee4bdf5bbd715fe0e965bc88a6ee68e8cf41fb32110fa59c11bcff405a24c01882370c3284e40c693f5ee14eaad0927fce2df400505502629ab5f06a3ce47771917b73090a0ac292e22141f20f75dc3248cd8f50d5f239fd8cbb8a7bfe56507a9bb0b5ca9dc2697e316ea7c3411d886ee37da95c3bca6aa2db6389b9b14348734662d2d9a011a8f9a7b2982c12c4696207db02997a51364e153b03e9ac88c5afae19e17664aa45e6fc4bc165f0f58df2788446735146f5757bd22e7d318e106542822230b3a2d9b61bf0eace2787c48a5a1f02acb0e6fc043ffed96098]
  | 37 => [0x94cb7757b232d3f4c58600945a96ce0edf5d31f162b69959a8de3e52c91fcc9801270ce2e561159c20f4f98cd4c0d40dbcb1158dd3804c91c69384de6947dafdffd8a22d9ddadbad34acdd7dd4b806e2e126f092e85daaa22728a7e6fc63dbb056ff04338de271f0b59d87d0faba3e2b350247cd86de5fbe0099a4904f2980f9aaf6481c743b9c889f40f5cd397ae8f030b00c9c9f1e5000c593ee8d2bbfbda9dd6593d114a6d4c13cbf4e17dc7c75ac20f545f035103bd1dff541f46bca197b34590e6c798684ea237cbb3289667acd7cf136989ad6fbae38a85a874f620a56e2a90ff995799442e9d4464ff04445f3e076a246dbdca5067adac46631fdf47292f0de1258b2fb876046ec20ef57e631b93e084419f4c505338e228daf4189d22d769b8438b9b52c2dab859b31ccb1d8d26e29cba5dc14b418ebdc057e40afb4e41507201d77003d10a5cd4da28b47e809edd71b157dd3b75ada79ee71e870dc70b8eee9d163408e0ee6a105d29ada7b5a564a55ee129f4985add76028d8c48d8cb3af9245c324ac85c437d21cabea41ebcaf92463e95549aaade843420403ed6a8246aa0bdd508badd569d05f6f98f4b0230f8f941ffb51dc3338b002b79c2e156971f0678f0a7ace76a33816efc873910487b01dab92f2e1393574974cb8aa83f4bccb6ce122ef276cc91e290d2e0296f38e2ea01076bed81bb7ac620937453d5f5800cabb88d34243373fcb62123ae3ffa8b5a2d13164f721a419cfc6cdb4a6639c720efc1c64f4648e05b3af82d8354c620a26cba9dfb9d8585488d54f6]
  | 38 => [0x2d6d6b19a5b04daa431a782f06c0a9f5466fd811ffd9977fa867fa66d3aaaeb7d027b94ae984262741dcaee776ef3be8b5359ff637ba3e87cb64ed7d02b453a98341c426ae1183db900f04143ef1819e0db3033042c650c4da8424c77dd93a069551958d59b3802e66cb47be46a80277a87ae0c7838040db746e514f0160ee4172ed7f8bd023fffac35678217eb57529f06aaf322764cd7a98020887c6567ce04d491d0036feacd0687c83c8c366672c72dd2fa677ca997e1100881f4ca7bdbb1696decdb50449cfa26ea0301e7acb8abdec748eb289056ff61052bdc1e39f2533da7d72b90226c35c1e9241eefd225d371836bf4673715889db64e17956f95c26d85f5cc75ee768fec47322414283f22018c2d698f71178e4c34faee7641e9f3deb49c996ec3b2]
  | _ => []

private lemma check8 : ∀ k : Fin 48, 0 < k.val → blockCheck k 8 (cMax k 8+1-cMin k 8) (proofRows8 k) = true := by decide +kernel

lemma finite_split {k c q d r t : ℕ} (hk : 0 < k) (hc : 2*k ≤ c)
    (hd : 0 < d) (hd' : d < k) (hr : 0 < r) (hr' : r < k)
    (ht : t=c/2 ∨ t=c-c/2) (tot : k*(k+1)/2=d+(q+1)*c+r)
    (hq : 0 < q) (hw : (if q=1 then c else q*(c-2*k+2*q-1)) ≤ 120) :
    Packed (slab k) ((c-t+r) ::ₘ t ::ₘ d ::ₘ many q c) := by
  apply byWitness hk hc hd hd' hr hr' ht tot hq hw
  intro i hi j hj hj'
  rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,check1 i hi⟩
  · exact ⟨_,check2 i hi⟩
  · exact ⟨_,check3 i hi⟩
  · exact ⟨_,check4 i hi⟩
  · exact ⟨_,check5 i hi⟩
  · exact ⟨_,check6 i hi⟩
  · exact ⟨_,check7 i hi⟩
  · exact ⟨_,check8 i hi⟩

lemma triple_packet (A B C : Multiset ℕ) :
    Packed (A+B+C) (C.sum ::ₘ B.sum ::ₘ A.sum ::ₘ 0) := by
  rw [add_comm _ C, add_comm A B]
  exact pack_cons rfl (pack_cons rfl (packed_one A))

lemma layer_split : H2 := by
  intro k c q d r t hk hc hd hd' hr hr' ht tot
  by_cases z : q=0
  · subst q
    exact layer_split_zero hc hd hd' hr ht (by simpa using tot)
  by_cases sm : (if q=1 then c else q*(c-2*k+2*q-1)) ≤ 120
  · exact finite_split hk hc hd hd' hr hr' ht tot (by omega) sm
  by_cases one : q=1
  · subst q
    rw [if_pos rfl] at sm
    obtain ⟨A,B,C,S,ha,hb,hc',e,_,_⟩ :=
      triple_split k d t (c-t+r) hd (by omega) (by omega) (by rw [slab_mass]; omega)
    have pay : S.sum = c := by
      rw [← slab_mass,e, Multiset.sum_add,Multiset.sum_add,Multiset.sum_add] at tot
      omega
    rw [e, ←ha,←hc',←hb]
    have p := packed_add (triple_packet A B C) (packed_one S)
    rw [Multiset.cons_add,Multiset.cons_add,Multiset.cons_add,zero_add,pay] at p
    rw [many_inc 0]
    simpa [many] using p
  rw [if_neg one] at sm
  have q2 : 2 ≤ q := by omega
  have big : 12 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_right c (show 3 ≤ q+1 by omega)
    have : k*(k+1) ≤ 12*k := by nlinarith
    omega
  have lt : 2*q ≤ k := by
    by_contra! h
    have : 2*(d+(q+1)*c+r) ≤ k*(k+1) := by omega
    nlinarith [Nat.mul_le_mul_left q hc, Nat.mul_le_mul_left k (show k+1 ≤ 2*q by omega)]
  let l := k-2*q
  have kl : k=l+q+q := by omega
  let w := c-2*k+2*q-1
  change ¬ q*w ≤ 120 at sm
  have lc : c = w + (2*l+2*q+1) := by omega
  have bounds : d+t+(c-t+r)+121 ≤ (slab l).sum := by
    rw [slab_mass]
    have eq : 2*(d+(q+1)*c+r) ≤ k*(k+1) := by omega
    have a : 2*(d+c+r+q*w) ≤ l*(l+1) := by
      rw [kl,lc] at eq
      rw [lc]
      nlinarith
    omega
  obtain ⟨A,B,C,S,ha,hb,hc',e,good,nz⟩ :=
    triple_split l d t (c-t+r) hd (by omega) (by omega) bounds
  have m : (slab (l+q+q)).sum = (A+B+C).sum + q*c := by
    rw [← kl,slab_mass,Multiset.sum_add,Multiset.sum_add]
    rw [Nat.succ_mul] at tot
    omega
  have p := refill q2 _ _ (triple_packet A B C) (dense_deal (by omega) _ good nz) e m
  rw [kl,←ha,←hc',←hb]
  simpa only [Multiset.cons_add,zero_add] using p

/-- Partition the whole positive inventory into m equal-weight rows.
No restriction relating m and k is needed. The value y 0 only appears in
the monotonicity assumption and does not affect the inventory. -/
theorem free_rows (k m c : ℕ) (hc : 0 < c) (kc : k ≤ c)
    (y : ℕ → ℕ) (hy : ∀ i < k, y (i+1) ≤ y i)
    (wt : ∑ i ∈ range (k+1), i*y i = c*m) :
    ∃ f : Fin m → Multiset ℕ,
      (∑ i, f i) = ∑ i ∈ range k, many (y (i+1)) (i+1) ∧ ∀ i, (f i).sum = c := by
  obtain ⟨A,hA,eA⟩ := layers_of_counts k y hy
  rw [←eA]
  apply rows_of_packed
  apply pack_any layer_regular layer_split c hc A (fun j hj => le_trans (hA j hj) kc)
  rw [eA,weight_add,mul_comm m c,← wt,sum_range_succ',zero_mul,add_zero]
  apply sum_congr rfl
  intro i _
  rw [many_mass,mul_comm]

lemma keep_sum {ι : Type} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).filter (fun v => 3 ≤ v) = ∑ i ∈ s, (f i).filter (fun v => 3 ≤ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hn ih => rw [sum_insert hn,Multiset.filter_add,ih,sum_insert hn]

lemma ones_sum {ι : Type} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).count 1 = ∑ i ∈ s, (f i).count 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hn ih => rw [sum_insert hn,Multiset.count_add,ih,sum_insert hn]

lemma packet_budget (s : Multiset ℕ) :
    (s.filter (fun v => 3 ≤ v)).sum ≤ s.sum ∧
    (s.sum - (s.filter (fun v => 3 ≤ v)).sum)%2 ≤ s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons v s ih =>
    rw [Multiset.sum_cons, Multiset.count_cons]
    by_cases h : 3 ≤ v
    · rw [Multiset.filter_cons_of_pos (p := fun v => 3 ≤ v) _ h,Multiset.sum_cons]
      omega
    · rw [Multiset.filter_cons_of_neg (p := fun v => 3 ≤ v) _ h]
      split <;> omega

lemma many_keep (t v : ℕ) :
    (many t v).filter (fun x => 3 ≤ x) = if 3 ≤ v then many t v else 0 := by
  induction t with
  | zero => simp [many]
  | succ t ih =>
    rw [many_inc]
    by_cases h : 3 ≤ v
    · rw [Multiset.filter_cons_of_pos _ h,ih,if_pos h,if_pos h]
    · rw [Multiset.filter_cons_of_neg _ h,ih,if_neg h,if_neg h]

lemma keep_pool (y : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range (k+2), many (y (i+1)) (i+1)).filter (fun v => 3 ≤ v) =
      ∑ v ∈ range k, Multiset.replicate (y (3+v)) (3+v) := by
  rw [keep_sum,sum_range_succ',sum_range_succ']
  simp only [many_keep, show ¬3 ≤ 0+1 by decide, show ¬3 ≤ 0+1+1 by decide,
    if_false, add_zero]
  apply sum_congr rfl
  intro i _
  rw [if_pos (by omega : 3 ≤ i+1+1+1), show i+1+1+1 = 3+i by omega]

lemma ones_pool (y : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range (k+2), many (y (i+1)) (i+1)).count 1 = y 1 := by
  rw [ones_sum,sum_range_succ']
  have hz : (∑ i ∈ range (k+1), (many (y (i+1+1)) (i+1+1)).count 1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [many, Multiset.count_replicate, if_neg (by omega : i+1+1 ≠ 1)]
  rw [hz,zero_add,many,Multiset.count_replicate,if_pos rfl]

/-! ## Packing with one remainder and controlling the long rows -/

/-- A packet of weight d plus full packets at the halved capacity.
An odd packet count augments the residue by one half. -/
lemma nest_half {s : Multiset ℕ} {l d h : ℕ} (a : Packed s (d ::ₘ many (l*2) h)) :
    Packed s (d ::ₘ many l (2*h)) := by
  obtain ⟨x,u,rfl,hx,rest⟩ := unpack_head a
  exact pack_cons hx (pair_all h l u rest)

lemma nest_more {s : Multiset ℕ} {l d h : ℕ}
    (a : Packed s (d ::ₘ many (l*2+1) h)) :
    Packed s ((d+h) ::ₘ many l (2*h)) := by
  obtain ⟨x,u,rfl,hx,rest⟩ := unpack_head a
  rw [many_inc] at rest
  obtain ⟨y,v,rfl,hy,rr⟩ := unpack_head rest
  rw [← add_assoc]
  exact pack_cons (by rw [Multiset.sum_add,hx,hy]) (pair_all h l v rr)

lemma quot_aux {a b k d : ℕ} (hd : d < k) (hle : a*k ≤ d+b*k) : a ≤ b := by
  by_contra! h
  have z := Nat.mul_le_mul_right k h
  rw [Nat.succ_mul] at z
  omega

lemma pack_tail (a : H1) (b : H2) (c : ℕ) (hc : 0 < c)
    (A : Multiset ℕ) (small : ∀ k ∈ A, k ≤ c)
    (m d : ℕ) (hd : d < c) (total : (pile A).sum = d+m*c) :
    Packed (pile A) (d ::ₘ many m c) := by
  induction c using Nat.strong_induction_on generalizing A m d with
  | h c ih =>
    obtain ⟨B,q,t,x,hb,ex,ht,px⟩ := peel_pile c hc A small
    have mass := packed_mass px
    rw [many_mass] at mass
    rw [ex,Multiset.sum_add,Multiset.sum_add,many_mass,mass] at total
    have qm : q ≤ m := quot_aux hd (by omega)
    let l := m-q
    have e : (pile B).sum + t*(c/2) = d+l*c := by
      unfold l
      have := Nat.mul_le_mul_right c qm
      rw [Nat.sub_mul]; omega
    have main : Packed (pile B + many t (c/2)) (d ::ₘ many l c) := by
      rcases ht with ht|ht
      · subst t
        have z : many 0 (c/2) = 0 := by simp [many]
        rw [z,add_zero]
        have p := pack_layers a b c hc B.card B rfl (fun i him => (hb i him).le)
          l d 0 hd (Or.inl rfl) (by omega)
        rw [Multiset.cons_swap] at p
        exact remove_zero p (pile_pos _)
      · have pos : 0 < c/2 := by omega
        have half : ∀ M u : ℕ, u < c/2 → d+l*c = u+M*(c/2) →
            Packed (pile B + many t (c/2)) (u ::ₘ many M (c/2)) := by
          intro M u hu sum
          have tt : t ≤ M := quot_aux hu (by omega)
          have := Nat.mul_le_mul_right (c/2) tt
          have bp := ih (c/2) (by omega) pos B
            (fun i him => by have hi := hb i him; omega) (M-t) u hu
            (by rw [Nat.sub_mul]; omega)
          have z := packed_add bp (alone t (c/2))
          rw [Multiset.cons_add,many_add,Nat.sub_add_cancel tt] at z
          exact z
        have size : l*c = l*2*(c/2) := by rw [mul_assoc, ← ht]
        by_cases small_d : d < c/2
        · have got := nest_half (half (l*2) d small_d (by omega))
          rw [←ht] at got
          exact got
        have got := nest_more (half (l*2+1) (d-c/2) (by omega)
          (by rw [Nat.succ_mul];omega))
        rw [←ht,Nat.sub_add_cancel (by omega : c/2 ≤ d)] at got
        exact got
    rw [ex]
    have z := packed_add main px
    rw [Multiset.cons_add,many_add, show l+q = m by exact Nat.sub_add_cancel qm] at z
    exact z

lemma packets_from_prefix (a : H1) (b : H2) (k c : ℕ) (hc : 0 < c) (kc : k ≤ c)
    (y : ℕ → ℕ) (hy : ∀ i < k, y (i+1) ≤ y i) (m : ℕ)
    (wt : m*c ≤ ∑ i ∈ range k, (i+1)*y (i+1)) :
    ∃ (R : Multiset ℕ) (f : Fin m → Multiset ℕ),
      R + (∑ i, f i) = ∑ i ∈ range k, many (y (i+1)) (i+1) ∧ ∀ i, (f i).sum = c := by
  obtain ⟨A,hA,eA⟩ := layers_of_counts k y hy
  rw [←eA]
  have mass : (pile A).sum = ∑ i ∈ range k, (i+1)*y (i+1) := by
    rw [eA,weight_add]
    apply sum_congr rfl
    intro i _
    rw [many_mass,mul_comm]
  let q := (pile A).sum / c
  let d := (pile A).sum % c
  have leas : m ≤ q := (Nat.le_div_iff_mul_le hc).mpr (mass ▸ wt)
  have pay := pack_tail a b c hc A (fun j hj => le_trans (hA j hj) kc)
    q d (Nat.mod_lt _ hc) (by unfold q d; rw [Nat.mul_comm _ c,Nat.mod_add_div])
  obtain ⟨x,s,es,_,rest⟩ := unpack_head pay
  obtain ⟨f,ef,hf⟩ := rows_of_packed _ _ _ rest
  let g : Fin m → Multiset ℕ := fun i => f (Fin.castLE leas i)
  have le : (∑ i, g i) ≤ s := by
    rw [←ef]
    have z : (∑ i, g i) = ∑ j ∈ univ.image (Fin.castLE leas), f j := by
      unfold g
      rw [sum_image]
      intro i _ j _ eq
      exact Fin.castLE_injective _ eq
    rw [z]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => Multiset.zero_le _)
  exact ⟨x + (s-∑ i, g i),g,by rw [add_assoc,Multiset.sub_add_cancel le,es],
    fun i => hf _⟩

def rowCost (k : ℕ) (active : Bool) (v : ℕ) : ℕ :=
  if v < 2 then 0 else if active then
    (if v=3 ∨ v=k then 6*(v-1) else min (4*v-2) (3*k))
  else
    (if v=2 then 9 else min (4*v-2) (3*k))

private lemma remove_units (B : Multiset ℕ) (pos : 0 ∉ B) :
    ∃ (u : ℕ) (X : Multiset ℕ), B = many u 1 + X ∧ ∀ v ∈ X, 2 ≤ v := by
  let X := B.filter (fun v => ¬ 1 = v)
  have he := Multiset.filter_add_not (Eq 1) B
  rw [Multiset.filter_eq] at he
  refine ⟨B.count 1, X, he.symm, ?_⟩
  intro v hv
  obtain ⟨h,h'⟩ := Multiset.mem_filter.mp hv
  have hn : v ≠ 0 := by rintro rfl; exact pos h
  omega

private lemma unit_payment (u : ℕ) (X : Multiset ℕ)
    (bounds : ∀ t ∈ X, 2 ≤ t ∧ t ≤ u)
    (v : ℕ) (hv : 0 < v) (lim : v ≤ u + X.sum) :
    ∃ A R : Multiset ℕ, many u 1 + X = A + R ∧ A.sum = v ∧
      0 < A.card ∧ A.card ≤ v ∧ (2 ≤ v → 2 ≤ A.card) := by
  induction X using Multiset.induction_on generalizing v with
  | empty =>
    rw [Multiset.sum_zero] at lim
    refine ⟨many v 1,many (u-v) 1,?_,by simp [many],by simp [many,hv]⟩
    rw [many_add,add_zero,show v+(u-v)=u by omega]
  | cons a X ih =>
    by_cases h : v ≤ u
    · refine ⟨many v 1,many (u-v) 1 + a ::ₘ X,?_,by simp [many],by simp [many,hv]⟩
      rw [← add_assoc, many_add,show v+(u-v)=u by omega]
    obtain ⟨hal,hau⟩ := bounds a (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons] at lim
    obtain ⟨A,R,he,hs,hc,hc',_⟩ := ih
      (fun t ht => bounds t (Multiset.mem_cons_of_mem ht)) (v-a) (by omega) (by omega)
    exact ⟨a ::ₘ A,R,by rw [Multiset.add_cons,he,Multiset.cons_add],
      by rw [Multiset.sum_cons]; omega, by rw [Multiset.card_cons]; omega⟩

private lemma long_payment (B : Multiset ℕ) (pos : 0 ∉ B)
    (long : B.sum + 2 ≤ 2*B.card) (v : ℕ) (hv : 0 < v) (lim : v ≤ B.sum) :
    ∃ A R : Multiset ℕ, B = A + R ∧ A.sum = v ∧
      0 < A.card ∧ A.card ≤ v ∧ (2 ≤ v → 2 ≤ A.card) := by
  obtain ⟨u,X,rfl,good⟩ := remove_units B pos
  simp only [many,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one,
    Multiset.card_add,Multiset.card_replicate] at long lim
  apply unit_payment _ _ _ _ hv lim
  intro t ht
  refine ⟨good t ht,?_⟩
  obtain ⟨Y,hy⟩ := Multiset.exists_cons_of_mem ht
  rw [hy, Multiset.sum_cons, Multiset.card_cons] at long
  have lo : Y.card * 2 ≤ Y.sum := Multiset.card_nsmul_le_sum
    (fun a ha => good a (by rw [hy]; exact Multiset.mem_cons_of_mem ha))
  omega

private lemma two_payment (B : Multiset ℕ) (pos : 0 ∉ B)
    (long : B.sum + 2 ≤ 2*B.card) (two : 2 ∈ B)
    (v : ℕ) (hv : 3 ≤ v) (lim : v ≤ B.sum) :
    ∃ A R : Multiset ℕ, B = A + R ∧ A.sum = v ∧ 2 ≤ A.card ∧ A.card < v := by
  obtain ⟨Y,rfl⟩ := Multiset.exists_cons_of_mem two
  rw [Multiset.sum_cons,Multiset.card_cons] at long
  rw [Multiset.sum_cons] at lim
  have py : 0 ∉ Y := fun h => pos (Multiset.mem_cons_of_mem h)
  obtain ⟨A,R,he,hs,hl,hu,_⟩ := long_payment Y py (by omega) (v-2) (by omega) (by omega)
  exact ⟨2 ::ₘ A,R,by rw [he,Multiset.cons_add],by rw [Multiset.sum_cons]; omega,
    by rw [Multiset.card_cons]; omega⟩

lemma isolate_large {n k v : ℕ} (B : Multiset ℕ) (pos : 0 ∉ B) (sm : B.sum = n+k)
    (stable : ∀ t, t ∈ B → 2 ≤ t → n+2 ≤ B.card + t)
    (hv : v ∈ B) (large : k+1 ≤ v) (_hv2 : 2 ≤ v) :
    B = v ::ₘ many (n+k-v) 1 := by
  obtain ⟨Y,rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [Multiset.sum_cons] at sm
  have every : ∀ b ∈ Y, b = 1 := by
    intro b hb
    have pb : b ≠ 0 := by rintro rfl; exact pos (Multiset.mem_cons_of_mem hb)
    by_contra hn
    have st := stable b (Multiset.mem_cons_of_mem hb) (by omega)
    obtain ⟨Z,hz⟩ := Multiset.exists_cons_of_mem hb
    have lo : Z.card ≤ Z.sum := by
      simpa only [smul_eq_mul,mul_one] using Multiset.card_nsmul_le_sum (s:=Z) (a:=1)
        (fun a ha => Nat.pos_of_ne_zero (fun he => pos (by
          rw [hz,←he]
          exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ha))))
    rw [hz,Multiset.sum_cons] at sm
    rw [hz,Multiset.card_cons,Multiset.card_cons] at st
    omega
  have h := Multiset.eq_replicate_of_mem every
  have he : Y.sum = Y.card := by
    conv => lhs; rw [h,Multiset.sum_replicate]
    simp
  rw [show n+k-v=Y.card by omega]
  exact congrArg (fun Z => v ::ₘ Z) h


private lemma charged_linear (f : ℕ → ℕ) (u v : ℕ) (X : Multiset ℕ)
    (h : ∀ t ∈ X, f t + v ≤ u*t) : (X.map f).sum + v*X.card ≤ u*X.sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih =>
    have h1 := h a (Multiset.mem_cons_self _ _)
    have h2 := ih (fun t ht => h t (Multiset.mem_cons_of_mem ht))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Multiset.sum_cons,mul_add,mul_one,mul_add]
    omega

private lemma basic_cost {k : ℕ} (X : Multiset ℕ) (f : ℕ → ℕ)
    (lo : ∀ t ∈ X, 2 ≤ t) (stable : ∀ v ∈ X, X.sum + 2 ≤ k + X.card + v)
    (bound : ∀ t ∈ X, f t ≤ 3*k ∧ f t + 2 ≤ 4*t) :
    (X.map f).sum ≤ 6*k := by
  by_cases h : X.card ≤ 2
  · have hl := Multiset.sum_le_card_nsmul (X.map f) (3*k) (by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hi
      exact (bound _ ht).1)
    rw [Multiset.card_map,smul_eq_mul] at hl
    nlinarith
  obtain ⟨a,ha,hm⟩ := Multiset.exists_min_image id
    (show X ≠ 0 by rintro rfl; simp at h)
  have st := stable _ ha
  have ha2 := lo _ ha
  have hl : X.card * a ≤ X.sum := Multiset.card_nsmul_le_sum (fun t ht => hm t ht)
  have he : 2*a + X.card ≤ k+4 := by nlinarith
  have up := charged_linear f 4 2 X (fun t ht => (bound t ht).2)
  omega

private lemma active_cost {k : ℕ} (X : Multiset ℕ)
    (lo : ∀ t ∈ X, 2 ≤ t)
    (stable : ∀ v ∈ X, X.sum + 2 ≤ k + X.card + v)
    (strong : ∀ v ∈ X, 3 ≤ v → X.sum + 3 ≤ k + X.card + v) :
    (X.map (rowCost k true)).sum ≤ 6*k := by
  by_cases h : X.sum ≤ k + X.card
  · have bound := charged_linear (rowCost k true) 6 6 X (by
      intro t ht
      have := lo t ht
      simp only [rowCost, if_true]
      split_ifs <;> omega)
    omega
  have h2 : 2 ∉ X := by intro m; have := stable _ m; omega
  have h3 : 3 ∉ X := by intro m; have := strong _ m (by decide); omega
  have hk : k ∉ X := by
    intro m
    obtain ⟨Y,hy⟩ := Multiset.exists_cons_of_mem m
    have ne : Y ≠ 0 := by
      intro e
      rw [hy,e,Multiset.sum_cons,Multiset.sum_zero] at h
      omega
    obtain ⟨v,hv,_⟩ := Multiset.exists_min_image id ne
    have vx : v ∈ X := by rw [hy]; exact Multiset.mem_cons_of_mem hv
    have v2 := lo _ vx
    have vne : v ≠ 2 := by rintro rfl; contradiction
    have st := strong _ vx (by omega)
    obtain ⟨R,hr⟩ := Multiset.exists_cons_of_mem hv
    have low : R.card * 2 ≤ R.sum := Multiset.card_nsmul_le_sum (fun a ha =>
      lo a (by rw [hy,hr]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ha)))
    rw [hy,hr,Multiset.sum_cons,Multiset.sum_cons,Multiset.card_cons,Multiset.card_cons] at st
    omega
  refine basic_cost X _ lo stable ?_
  intro v hv
  have v3 : v ≠ 3 := by rintro rfl; contradiction
  have vk : v ≠ k := by rintro rfl; contradiction
  have v2 := lo _ hv
  simp only [rowCost, if_true]
  split_ifs <;> omega

private lemma inactive_cost {k : ℕ} (X : Multiset ℕ)
    (lo : ∀ t ∈ X, 2 ≤ t) (hi : ∀ t ∈ X, t ≤ k)
    (stable : ∀ v ∈ X, X.sum + 2 ≤ k + X.card + v)
    (unique : X.count 2 ≤ 1) :
    (X.map (rowCost k false)).sum ≤ 6*k := by
  by_cases h2 : 2 ∈ X
  · have k2 := hi _ h2
    have st := stable _ h2
    obtain ⟨Y,rfl⟩ := Multiset.exists_cons_of_mem h2
    rw [Multiset.count_cons_self] at unique
    rw [Multiset.sum_cons,Multiset.card_cons] at st
    rw [Multiset.map_cons,Multiset.sum_cons]
    have up : ∀ t ∈ Y, 3 ≤ t ∧ rowCost k false t ≤ 3*k ∧ rowCost k false t+2 ≤ 4*t := by
      intro t ht
      have lv := lo t (Multiset.mem_cons_of_mem ht)
      have ne : t ≠ 2 := by
        intro e
        subst t
        have := Multiset.count_pos.mpr ht
        omega
      simp only [rowCost, Bool.false_eq_true, if_false]
      split_ifs <;> omega
    have he : rowCost k false 2 = 9 := by simp [rowCost]
    rw [he]
    by_cases small : Y.card ≤ 1
    · by_cases emp : Y = 0
      · simp [emp]; omega
      obtain ⟨v,hv,_⟩ := Multiset.exists_min_image id emp
      have k3 := hi _ (Multiset.mem_cons_of_mem hv)
      have h3 := (up v hv).1
      have hsum := Multiset.sum_le_card_nsmul (Y.map (rowCost k false)) (3*k) (by
        intro t ht
        obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp ht
        exact (up _ ha).2.1)
      rw [Multiset.card_map,smul_eq_mul] at hsum
      nlinarith
    have bound := charged_linear (rowCost k false) 6 8 Y (by
      intro t ht
      obtain ⟨ht3,_,ht4⟩ := up t ht
      omega)
    omega
  refine basic_cost X _ lo stable ?_
  intro t ht
  have t2 := lo _ ht
  have ne : t ≠ 2 := by rintro rfl; contradiction
  simp only [rowCost, Bool.false_eq_true, if_false]
  split_ifs <;> omega


private lemma row_charge {n k : ℕ} (a : Bool) (B : Multiset ℕ)
    (pos : 0 ∉ B) (sm : B.sum = n+k) (hi : ∀ t ∈ B, t ≤ k)
    (weak : ∀ t ∈ B, 2 ≤ t → n+2 ≤ B.card + t)
    (st : a = true → ∀ t ∈ B, 3 ≤ t → n+3 ≤ B.card + t)
    (inact : a = false → B.count 2 ≤ 1) :
    (B.map (rowCost k a)).sum ≤ 6*k := by
  obtain ⟨u,X,rfl,lo⟩ := remove_units B pos
  have one : ((many u 1).map (rowCost k a)).sum = 0 := by
    clear pos sm hi weak st inact
    induction u with
    | zero => simp [many]
    | succ u ih =>
      rw [many_inc,Multiset.map_cons,Multiset.sum_cons,ih]
      simp [rowCost]
  rw [Multiset.map_add,Multiset.sum_add,one,zero_add]
  rw [Multiset.sum_add] at sm
  have sum1 : (many u 1).sum = u := by simp [many]
  have card1 : (many u 1).card = u := Multiset.card_replicate _ _
  have incl : ∀ t ∈ X, t ∈ many u 1 + X := fun _ h => Multiset.mem_add.mpr (Or.inr h)
  have stab : ∀ t ∈ X, X.sum + 2 ≤ k + X.card + t := by
    intro t ht
    have := weak t (incl _ ht) (lo _ ht)
    rw [Multiset.card_add] at this
    omega
  cases a with
  | false =>
    apply inactive_cost X lo (fun t ht => hi t (incl _ ht)) stab
    have := inact rfl
    rw [Multiset.count_add] at this
    omega
  | true =>
    apply active_cost X lo stab
    intro v hv h3
    have := st rfl v (incl _ hv) h3
    rw [Multiset.card_add] at this
    omega

private lemma variance_edit {m : ℕ} {α : Type} [AddCommMonoid α]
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

private def varScore {m : ℕ} (f : Fin m → Multiset ℕ) := ∑ i, (f i).card ^ 2

private def covers {m : ℕ} (S : Multiset ℕ) (c : ℕ) (f : Fin m → Multiset ℕ) :=
  (∑ i, f i) = S ∧ ∀ i, (f i).sum = c

private lemma swap_rows {m c v : ℕ} {S : Multiset ℕ} (f : Fin m → Multiset ℕ)
    (hf : covers S c f) (best : ∀ g : Fin m → Multiset ℕ, covers S c g → varScore f ≤ varScore g)
    (i j : Fin m) (ij : i ≠ j) (A B C : Multiset ℕ)
    (hi : f i = A+B) (hj : f j = v ::ₘ C) (ha : A.sum = v) (hp : 2 ≤ A.card) :
    (f i).card + 1 ≤ (f j).card + A.card ∧
    ((f i).card + 1 = (f j).card + A.card →
      ∃ g : Fin m → Multiset ℕ, covers S c g ∧ varScore g = varScore f ∧ g j = A+C) := by
  let g := fun t => if t=i then v ::ₘ B else if t=j then A+C else f t
  have gi : g i = v ::ₘ B := by simp [g]
  have gj : g j = A+C := by simp [g,Ne.symm ij]
  have off : ∀ t, t ≠ i → t ≠ j → g t = f t := by
    intro t ti tj
    simp [g,ti,tj]
  have gy : covers S c g := by
    constructor
    · have h := variance_edit f g id i j ij off
      have pair : g i + g j = f i + f j := by
        rw [hi,hj,gi,gj,Multiset.cons_add,Multiset.add_cons]
        ac_rfl
      simp only [id_eq, add_assoc, pair, add_left_inj] at h
      exact h.trans hf.1
    intro t
    by_cases ti : t=i
    · subst t
      have ht := hf.2 i
      rwa [gi,Multiset.sum_cons,←ha,←Multiset.sum_add,←hi]
    by_cases tj : t=j
    · subst t
      rw [gj,Multiset.sum_add,ha,←Multiset.sum_cons,←hj]
      exact hf.2 _
    rw [off _ ti tj]
    exact hf.2 _
  have vs := variance_edit f g (fun b => b.card^2) i j ij off
  change varScore g + (f i).card^2 + (f j).card^2 =
    varScore f + (g i).card^2 + (g j).card^2 at vs
  have score := best g gy
  have lt : (f i).card + 1 ≤ (f j).card + A.card := by
    have le : (f i).card^2 + (f j).card^2 ≤ (g i).card^2 + (g j).card^2 := by omega
    rw [hi,hj,gi,gj, Multiset.card_add,Multiset.card_cons,Multiset.card_cons,
      Multiset.card_add] at le
    rw [hi,hj,Multiset.card_add,Multiset.card_cons]
    by_contra hn
    have gt : C.card < B.card := by omega
    nlinarith
  refine ⟨lt,fun he => ⟨g,gy,?_,gj⟩⟩
  have sz : (g i).card = (f j).card ∧ (g j).card = (f i).card := by
    rw [hi,hj,Multiset.card_add,Multiset.card_cons] at he
    rw [gi,gj,hj,hi,Multiset.card_cons,Multiset.card_cons,Multiset.card_add,Multiset.card_add]
    omega
  rw [sz.1,sz.2] at vs
  omega


private lemma optimal_row {m n k : ℕ} (hk : k ≤ n) {S : Multiset ℕ} (pos : 0 ∉ S)
    (f : Fin m → Multiset ℕ) (hf : covers S (n+k) f)
    (best : ∀ g : Fin m → Multiset ℕ, covers S (n+k) g → varScore f ≤ varScore g)
    (i : Fin m) (hi : n < (f i).card) (active : Bool)
    (yes : active = true → 2 ∈ f i)
    (no : active = false → ∀ g : Fin m → Multiset ℕ, covers S (n+k) g →
      varScore g = varScore f → ∀ j, n < (g j).card → 2 ∉ g j) :
    (∀ j v, v ∈ f j → 2 ≤ v → n+2 ≤ (f j).card + v) ∧
    (∀ j, (∀ v ∈ f j, v ≤ k) → ((f j).map (rowCost k active)).sum ≤ 6*k) := by
  have p : ∀ j, 0 ∉ f j := by
    intro j h
    apply pos
    rw [←hf.1]
    exact Multiset.mem_sum.mpr ⟨j,mem_univ _,h⟩
  have long : (f i).sum+2 ≤ 2*(f i).card := by rw [hf.2]; omega
  have lim : ∀ j v, v ∈ f j → v ≤ (f i).sum := by
    intro j v hv
    obtain ⟨C,hC⟩ := Multiset.exists_cons_of_mem hv
    have := hf.2 j
    rw [hC,Multiset.sum_cons] at this
    rw [hf.2]
    omega
  have weak : ∀ j v, v ∈ f j → 2 ≤ v → n+2 ≤ (f j).card + v := by
    intro j v hv lv
    by_cases ij : i=j
    · subst j; omega
    obtain ⟨A,B,hA,ha,_,hu,hl⟩ := long_payment (f i) (p i) long v (by omega) (lim j v hv)
    obtain ⟨C,hC⟩ := Multiset.exists_cons_of_mem hv
    have := (swap_rows f hf best i j ij A B C hA hC ha (hl lv)).1
    omega
  refine ⟨weak,?_⟩
  intro j hj
  apply row_charge active (f j) (p j) (hf.2 j) hj (weak j)
  · intro ac v hv lv
    by_cases ij : i=j
    · subst j; omega
    obtain ⟨A,B,hA,ha,hl,hu⟩ := two_payment (f i) (p i) long (yes ac) v lv (lim j v hv)
    obtain ⟨C,hC⟩ := Multiset.exists_cons_of_mem hv
    have := (swap_rows f hf best i j ij A B C hA hC ha hl).1
    omega
  intro inac
  by_contra hn
  have hv : 2 ∈ f j := Multiset.count_pos.mp (by omega)
  have short : (f j).card ≤ n := by
    by_contra hn'
    exact no inac f hf rfl j (by omega) hv
  have ij : i ≠ j := by rintro rfl; omega
  obtain ⟨A,B,hA,ha,_,hu,hl⟩ := long_payment (f i) (p i) long 2 (by decide) (lim j _ hv)
  obtain ⟨C,hC⟩ := Multiset.exists_cons_of_mem hv
  have h2 := hl (by decide)
  obtain ⟨hstep,heq⟩ := swap_rows f hf best i j ij A B C hA hC ha h2
  obtain ⟨g,hg,hscore,gj⟩ := heq (by omega)
  rw [hC,Multiset.count_cons_self] at hn
  rw [hC,Multiset.card_cons] at hstep
  have ghigh : n < (g j).card := by rw [gj,Multiset.card_add]; omega
  apply no inac g hg hscore j ghigh
  rw [gj]
  exact Multiset.mem_add.mpr (Or.inr (Multiset.count_pos.mp (by omega)))

/-- Either all lengths already fit, or there is a packing with the
stability inequalities needed for the prefix estimates. -/
lemma trim_rows {m n k : ℕ} (hk : k ≤ n) (S : Multiset ℕ) (pos : 0 ∉ S)
    (rows : ∃ f : Fin m → Multiset ℕ, (∑ i, f i) = S ∧ ∀ i, (f i).sum = n+k) :
    (∃ f : Fin m → Multiset ℕ, (∑ i, f i) = S ∧
      ∀ i, (f i).sum = n+k ∧ (f i).card ≤ n) ∨
    ∃ (f : Fin m → Multiset ℕ) (active : Bool), (∑ i, f i) = S ∧
      (∀ i, (f i).sum = n+k) ∧
      (∀ i v, v ∈ f i → 2 ≤ v → n+2 ≤ (f i).card + v) ∧
      (∀ i, (∀ v ∈ f i, v ≤ k) → ((f i).map (rowCost k active)).sum ≤ 6*k) := by
  classical
  let P (v : ℕ) := ∃ f : Fin m → Multiset ℕ, covers S (n+k) f ∧ varScore f = v
  have ex : ∃ v, P v := by
    obtain ⟨f,hf⟩ := rows
    exact ⟨_,f,hf,rfl⟩
  have low : ∀ g : Fin m → Multiset ℕ, covers S (n+k) g → Nat.find ex ≤ varScore g :=
    fun g hg => Nat.find_min' ex ⟨g,hg,rfl⟩
  by_cases act : ∃ (f : Fin m → Multiset ℕ) (i : Fin m), covers S (n+k) f ∧
      varScore f = Nat.find ex ∧ n < (f i).card ∧ 2 ∈ f i
  · obtain ⟨f,i,hf,he,hi,h2⟩ := act
    right
    refine ⟨f,true,hf.1,hf.2,?_⟩
    exact optimal_row hk pos f hf (fun g hg => he.symm ▸ low g hg) i hi true
      (fun _ => h2) (fun h => by contradiction)
  obtain ⟨f,hf,he⟩ := Nat.find_spec ex
  by_cases high : ∃ i, n < (f i).card
  · obtain ⟨i,hi⟩ := high
    right
    refine ⟨f,false,hf.1,hf.2,?_⟩
    apply optimal_row hk pos f hf (fun g hg => he.symm ▸ low g hg) i hi false
    · intro h; contradiction
    intro _ g hg hg' j hj h2
    exact act ⟨g,j,hg,hg'.trans he,hj,h2⟩
  left
  exact ⟨f,hf.1,fun i => ⟨hf.2 i,le_of_not_gt (fun h => high ⟨i,h⟩)⟩⟩

/-! ## Charges and prefix inequalities for decreasing multiplicities -/

/-- A nonincreasing inventory on a run has center of mass at most
the midpoint. Pair positions equidistant from the two ends of the run. -/
lemma left_moment (n : ℕ) (u : ℕ → ℕ)
    (dec : ∀ i j, i ≤ j → j < n → u j ≤ u i) :
    2*(∑ i ∈ range n, i*u i) + (∑ i ∈ range n, u i) ≤ n*(∑ i ∈ range n, u i) := by
  let f := fun i => 2*(i*u i)+u i
  have bound : ∀ i ∈ range n, f i + f (n-1-i) ≤ n*u i + n*u (n-1-i) := by
    intro i hi
    have := mem_range.mp hi
    let j := n-1-i
    change f i + f j ≤ n*u i+n*u j
    have h : n = i+j+1 := by omega
    unfold f
    rcases le_total i j with ij|ji
    · nlinarith [dec i j ij (by omega),congrArg (· * u i) h,congrArg (· * u j) h]
    nlinarith [dec j i ji this,congrArg (· * u i) h,congrArg (· * u j) h]
  have z := sum_le_sum bound
  rw [sum_add_distrib, sum_range_reflect] at z
  conv_rhs at z => rw [sum_add_distrib, sum_range_reflect (fun i => n*u i)]
  unfold f at z
  simp only [sum_add_distrib, ← mul_sum] at z
  omega

lemma dec_on {c : ℕ} {y : ℕ → ℕ} (hy : ∀ i < c, y (i+1) ≤ y i)
    (i j : ℕ) (le : i ≤ j) (h : j ≤ c) : y j ≤ y i := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (hy j h).trans (ih (by omega))

/-- The extra contribution of v is v-1. Even if each such contribution
is capped at k, the positive labels provide at least k per row. -/
lemma enough_extras {n k m : ℕ} (kp : 0 < k) (kn : k ≤ n)
    (y : ℕ → ℕ) (hy : ∀ i < n+k, y (i+1) ≤ y i)
    (num : ∑ i ∈ range (n+k+1), y i = n*m)
    (wt : ∑ i ∈ range (n+k+1), i*y i = (n+k)*m) :
    m*k ≤ (∑ i ∈ range k, i*y (i+1)) + (∑ i ∈ range n, y (k+i+1))*k := by
  let L := ∑ i ∈ range k, y (i+1)
  let E := ∑ i ∈ range k, i*y (i+1)
  let H := ∑ i ∈ range n, y (k+i+1)
  let B := ∑ i ∈ range n, i*y (k+i+1)
  have size : y 0 + L + H = n*m := by
    rw [sum_range_succ',add_comm n k,sum_range_add] at num
    unfold H L
    omega
  have mass : E+L+(k+1)*H+B=(n+k)*m := by
    rw [sum_range_succ',zero_mul,add_zero,add_comm n k,sum_range_add] at wt
    have h (i : ℕ) : (k+i+1)*y (k+i+1) = (k+1)*y (k+i+1) + i*y (k+i+1) := by ring
    simp only [h,show ∀ i, (i+1)*y (i+1) = i*y (i+1)+y (i+1) from
      fun i => by rw [Nat.succ_mul],sum_add_distrib, ← mul_sum] at wt
    unfold E L H B
    rw [add_comm n k]
    omega
  have small : L ≤ y 0 + E := by
    obtain ⟨j,hj⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
    unfold L E
    rw [hj,sum_range_succ',sum_range_succ' (fun i => i*y (i+1)),zero_mul,add_zero,add_comm]
    have low := hy 0 (by omega)
    exact Nat.add_le_add low (sum_le_sum (fun i _ => Nat.le_mul_of_pos_left _ (by omega)))
  have moment : 2*B + H ≤ n*H := left_moment n (fun i => y (k+i+1))
    (fun i j l h => dec_on hy _ _ (by omega) (by omega))
  have control : B ≤ y 0 := by
    have u : (n+2*k)*B ≤ (n+2*k)*y 0 := by
      nlinarith [congrArg (n * ·) mass, congrArg ((n+k) * ·) size,
        Nat.mul_le_mul_left k small,Nat.mul_le_mul_right E kn,Nat.mul_le_mul_left k moment]
    exact Nat.le_of_mul_le_mul_left u (by omega)
  change m*k ≤ E + H*k
  nlinarith

def baseCost (k v : ℕ) : ℕ :=
  if v < 2 then 0 else min (4*v-2) (3*k)

def W (k : ℕ) (a : Bool) (l : ℕ) := ∑ v ∈ range (l+1), rowCost k a v

lemma cost_below {l k : ℕ} (h : l ≤ k) (v : ℕ) (a : Bool) :
    baseCost l v ≤ rowCost k a v := by
  unfold baseCost rowCost
  split_ifs <;> omega

lemma sum_first {j k : ℕ} (hj : 1 ≤ j) (valid : 4*j ≤ 3*k+2) :
    (∑ v ∈ range (j+1), baseCost k v) + 2 = 2*j*j := by
  induction j,hj using Nat.le_induction with
  | base => simp [sum_range_succ,baseCost]
  | succ j pos ih =>
    rw [sum_range_succ _ (j+1)]
    have e : baseCost k (j+1) = 4*(j+1)-2 := by unfold baseCost; split <;> omega
    rw [e,add_right_comm]
    rw [ih (by omega)]
    have : 2*(j+1)*(j+1) = 2*j*j + 4*(j+1)-2 := by
      exact (Nat.sub_eq_of_eq_add (by ring : 2*j*j + 4*(j+1) = 2*(j+1)*(j+1) + 2)).symm
    omega

lemma twice_prod (x y : ℕ) : 2*x*y ≤ x*x+y*y := by
  rcases le_total x y with h|h
  · nlinarith
  · nlinarith

/-- Sum the uncapped initial interval, then use the cap on the tail.
The cut near 3l/4 gives a uniform quadratic lower bound. -/
lemma W_bound {l k : ℕ} (a : Bool) (lo : 1 ≤ l) (le : l ≤ k) :
    15*l*l ≤ 8*W k a l + 16 := by
  let j := (3*l+2)/4
  have jl : j ≤ l := by omega
  have part := sum_first (k:=l) (j:=j) (by omega) (by omega)
  have tail : 3*l*(l-j) = ∑ v ∈ range (l-j), baseCost l (j+1+v) := by
    calc
      _ = ∑ _v ∈ range (l-j), 3*l := by simp [Nat.mul_comm]
      _ = _ := by
        apply sum_congr rfl
        intro v _
        unfold baseCost
        split <;> omega
  have bw : (∑ v ∈ range (l+1), baseCost l v) ≤ W k a l :=
    sum_le_sum (fun v _ => cost_below le v a)
  rw [show l+1 = j+1+(l-j) by omega, sum_range_add,←tail] at bw
  have h : 3*l*(l-j)+3*l*j = 3*l*l := by rw [←mul_add,Nat.sub_add_cancel jl]
  nlinarith [twice_prod (4*j) (3*l)]

lemma tiny_parity : ∀ (k : Fin 10) (l : Fin 8) (a : Bool), 1 ≤ l.val → l.val ≤ k.val →
    3*(l.val*(l.val+1)+2*((l.val-1)/2)) ≤ 2*W k.val a l.val + 6 := by
  decide +kernel

/-- The extra charge in either of the two cases pays for all odd labels. -/
lemma W_parity {l k : ℕ} (a : Bool) (lo : 1 ≤ l) (le : l ≤ k) :
    3*(l*(l+1)+2*((l-1)/2)) ≤ 2*W k a l+6 := by
  by_cases hl : l < 8
  · by_cases hk : k < 10
    · exact tiny_parity ⟨k,hk⟩ ⟨l,hl⟩ a lo le
    have eq : W k a l = W 9 a l := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold rowCost
      split_ifs <;> omega
    rw [eq]
    exact tiny_parity ⟨9,by decide⟩ ⟨l,hl⟩ a lo (by change l ≤ 9;omega)
  have e := W_bound a lo le
  have l8 : 8 ≤ l := by omega
  nlinarith [show 2*((l-1)/2) + 1 ≤ l by omega]

lemma tiny_prefix : ∀ (l b : Fin 7), 2 ≤ b.val → b.val ≤ l.val →
    3*l.val*(l.val*(l.val+1)) ≤
      (2*l.val-b.val)*(∑ v ∈ range (l.val+1), baseCost l.val v)
        + 3*l.val*(b.val*(b.val+1)) := by
  decide +kernel

lemma W_self {l k b : ℕ} (a : Bool) (bl : 2 ≤ b) (le : b ≤ l) (hk : l ≤ k) :
    3*l*(l*(l+1)) ≤ (2*l-b)*W k a l + 3*l*(b*(b+1)) := by
  by_cases sm : l < 7
  · have h : (∑ v ∈ range (l+1), baseCost l v) ≤ W k a l :=
      sum_le_sum (fun v _ => cost_below hk v a)
    exact le_trans (tiny_prefix ⟨l,sm⟩ ⟨b,by omega⟩ bl le)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  have cut : 2*l-b+b=2*l := by omega
  have sq : 10*l*(16*b+8) ≤ (16*b+8)*(16*b+8)+25*l*l := by
    nlinarith [twice_prod (16*b+8) (5*l)]
  have poly : 528*l+1216 ≤ 117*l*l := by
    have hl : 7 ≤ l := by omega
    nlinarith
  have t := Nat.mul_le_mul_left l sq
  have u := Nat.mul_le_mul_left l poly
  have w := Nat.mul_le_mul_left (2*l-b) (W_bound a (by omega) hk)
  have r := congrArg (· * (l*l)) cut
  nlinarith

lemma W_prefix {l k b n : ℕ} (a : Bool) (hb : 2 ≤ b) (le : b ≤ l) (hk : l ≤ k) (kn : k ≤ n) :
    3*k*(l*(l+1)) ≤ (n+k-b)*W k a l + 3*k*(b*(b+1)) := by
  have t := Nat.mul_le_mul_left k (W_self a hb le hk)
  have r : k*(2*l-b) ≤ l*(n+k-b) := by
    have cl : 2*l-b+b=2*l := by omega
    have cn : n+k-b+b=n+k := by omega
    nlinarith [congrArg (k * ·) cl,congrArg (l * ·) cn]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < l by omega)
  nlinarith only [t,Nat.mul_le_mul_right (W k a l) r]

/-- Summation against decreasing multiplicities preserves prefix inequalities. -/
lemma sum_dec (k : ℕ) (y : ℕ → ℕ) (hy : ∀ i < k, y (i+1) ≤ y i)
    (f g : ℕ → ℕ)
    (pre : ∀ l ≤ k, (∑ i ∈ range (l+1), f i) ≤ ∑ i ∈ range (l+1), g i) :
    (∑ i ∈ range (k+1), f i*y i) ≤ ∑ i ∈ range (k+1), g i*y i := by
  induction k generalizing y with
  | zero =>
    have h := pre 0 (by omega)
    simp only [zero_add, sum_range_one] at h ⊢
    exact Nat.mul_le_mul_right _ h
  | succ k ih =>
    let t := y (k+1)
    have low (i) (hi : i < k+1+1) : t ≤ y i := dec_on hy _ _ (by omega) le_rfl
    have split (p : ℕ → ℕ) :
        (∑ i ∈ range (k+1+1), p i*y i) =
         (∑ i ∈ range (k+1), p i*(y i-t)) + (∑ i ∈ range (k+1+1), p i)*t := by
      have ex : (∑ i ∈ range (k+1), p i*(y i-t)) =
          ∑ i ∈ range (k+1+1), p i*(y i-t) := by
        rw [sum_range_succ _ (k+1)]
        simp [t]
      rw [ex,sum_mul, ←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [←mul_add,Nat.sub_add_cancel (low i (mem_range.mp hi))]
    rw [split f,split g]
    exact Nat.add_le_add (ih (fun i => y i-t)
      (fun i h => Nat.sub_le_sub_right (hy i (by omega)) t)
      (fun i h => pre i (by omega))) (Nat.mul_le_mul_right _ (pre _ le_rfl))

def aboveCut (b v : ℕ) : ℕ := if b < v then v else 0
def oddBig (v : ℕ) : ℕ := if 1 < v then v%2 else 0

lemma sum_over {b l : ℕ} (h : b ≤ l) :
    2*(∑ i ∈ range (l+1), aboveCut b i) + b*(b+1) = l*(l+1) := by
  induction l,h using Nat.le_induction with
  | base =>
    have z : (∑ i ∈ range (b+1), aboveCut b i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      exact if_neg (by omega)
    rw [z];omega
  | succ l hl ih =>
    rw [sum_range_succ _ (l+1), aboveCut,if_pos (by omega)]
    nlinarith

lemma sum_odd {l : ℕ} (h : 1 ≤ l) :
    (∑ i ∈ range (l+1), oddBig i) = (l-1)/2 := by
  induction l,h using Nat.le_induction with
  | base => decide +kernel
  | succ l hl ih =>
    rw [sum_range_succ _ (l+1),oddBig,if_pos (by omega),ih]
    omega

lemma odd_cost {k : ℕ} (a : Bool) (y : ℕ → ℕ) (hy : ∀ i < k, y (i+1) ≤ y i) :
    3*((∑ i ∈ range (k+1), aboveCut 1 i*y i) +
       (∑ i ∈ range (k+1), oddBig i*y i)) ≤
      ∑ i ∈ range (k+1), rowCost k a i*y i := by
  have bil : ∀ l ≤ k, (∑ i ∈ range (l+1), 3*(aboveCut 1 i+oddBig i)) ≤
      ∑ i ∈ range (l+1), rowCost k a i := by
    intro l hl
    by_cases z : l=0
    · simp [z,aboveCut,oddBig,rowCost]
    have lp : 1 ≤ l := by omega
    rw [←mul_sum,sum_add_distrib,sum_odd lp]
    have w := W_parity a lp hl
    have e := sum_over lp
    unfold W at w
    omega
  have h := sum_dec k y hy _ _ bil
  simp only [mul_assoc, add_mul, sum_add_distrib, ← mul_sum] at h
  exact h

lemma large_cost {n k b : ℕ} (a : Bool) (kn : k ≤ n) (hb : 2 ≤ b)
    (y : ℕ → ℕ) (hy : ∀ i < k, y (i+1) ≤ y i) :
    6*k*(∑ i ∈ range (k+1), aboveCut b i*y i) ≤
      (n+k-b)*(∑ i ∈ range (k+1), rowCost k a i*y i) := by
  have bil : ∀ l ≤ k, (∑ i ∈ range (l+1), 6*k*aboveCut b i) ≤
        ∑ i ∈ range (l+1), (n+k-b)*rowCost k a i := by
    intro l hl
    rw [←mul_sum,←mul_sum]
    by_cases e : b ≤ l
    · have h := W_prefix a hb e hl kn
      unfold W at h
      nlinarith only [h,congrArg (3*k * ·) (sum_over e)]
    have z : (∑ i ∈ range (l+1), aboveCut b i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      exact if_neg (by omega)
    rw [z,mul_zero]
    omega
  have h := sum_dec k y hy _ _ bil
  simp only [mul_assoc, ←mul_sum] at h ⊢
  exact h

abbrev aim (w : ℕ → ℕ) (s : Multiset ℕ) := (s.map w).sum
abbrev stock (k : ℕ) (y : ℕ → ℕ) := ∑ i ∈ range k, many (y (i+1)) (i+1)
abbrev lowStock (k : ℕ) (y : ℕ → ℕ) :=
  ∑ i ∈ range (k-1), many (y (i+2)) (i+2)
abbrev outside (k : ℕ) (s : Multiset ℕ) := s.filter (fun v => k < v)
abbrev inside (k : ℕ) (s : Multiset ℕ) := s.filter (fun v => 2 ≤ v ∧ v ≤ k)
abbrev nonunits (s : Multiset ℕ) := s.filter (fun v => 2 ≤ v)

lemma aim_add (w : ℕ → ℕ) (s t : Multiset ℕ) : aim w (s+t) = aim w s + aim w t := by
  rw [aim,Multiset.map_add,Multiset.sum_add]

lemma aim_many (w : ℕ → ℕ) (m x : ℕ) : aim w (many m x) = w x * m := by
  rw [aim,many,Multiset.map_replicate,many_mass,mul_comm]

lemma aim_total {ι : Type} (s : Finset ι) (f : ι → Multiset ℕ) (w : ℕ → ℕ) :
    aim w (∑ i ∈ s, f i) = ∑ i ∈ s, aim w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aim]
  | @insert x s hn ih => rw [sum_insert hn,aim_add,ih,sum_insert hn]

lemma stock_pos (k : ℕ) (y : ℕ → ℕ) : 0 ∉ stock k y := by
  intro hi
  obtain ⟨i,_,h⟩ := Multiset.mem_sum.mp hi
  have := (Multiset.mem_replicate.mp h).2
  omega

lemma stock_split {k : ℕ} (kp : 0 < k) (y : ℕ → ℕ) :
    stock k y = lowStock k y + many (y 1) 1 := by
  unfold stock lowStock
  have e : k=k-1+1 := by omega
  conv => lhs;rw [e,sum_range_succ']

lemma keep_low {k : ℕ} (kp : 0 < k) (y : ℕ → ℕ) :
    inside k (stock k y) = lowStock k y := by
  rw [stock_split kp,inside,Multiset.filter_add]
  have ok : ∀ v ∈ lowStock k y, 2 ≤ v ∧ v ≤ k := by
    intro v hv
    obtain ⟨i,hi,h⟩ := Multiset.mem_sum.mp hv
    have := (Multiset.mem_replicate.mp h).2
    have ii := mem_range.mp hi
    omega
  have unit : ∀ v ∈ many (y 1) 1, ¬(2 ≤ v ∧ v ≤ k) := by
    intro v hv
    have := (Multiset.mem_replicate.mp hv).2
    omega
  rw [Multiset.filter_eq_self.mpr ok,Multiset.filter_eq_nil.mpr unit,add_zero]

lemma stock_parts {k : ℕ} (kp : 0 < k) (n : ℕ) (y : ℕ → ℕ) :
    inside k (stock (n+k) y) = lowStock k y ∧
    (outside k (stock (n+k) y)).card = ∑ i ∈ range n, y (k+i+1) := by
  let z := ∑ i ∈ range n, many (y (k+i+1)) (k+i+1)
  have he : stock (n+k) y = stock k y + z := by
    unfold stock z
    rw [add_comm n k,sum_range_add]
  have high : ∀ v ∈ z, k < v := by
    intro v hv
    obtain ⟨i,_,h⟩ := Multiset.mem_sum.mp hv
    have := (Multiset.mem_replicate.mp h).2
    omega
  have low : ∀ v ∈ stock k y, ¬ k < v := by
    intro v hv
    obtain ⟨i,hi,h⟩ := Multiset.mem_sum.mp hv
    have := (Multiset.mem_replicate.mp h).2
    have ii := mem_range.mp hi
    omega
  rw [he]
  constructor
  · have g : ∀ v ∈ z, ¬(2 ≤ v ∧ v ≤ k) :=
      fun v hv h => (Nat.not_le.mpr (high v hv)) h.2
    rw [inside,Multiset.filter_add,Multiset.filter_eq_nil.mpr g,add_zero]
    exact keep_low kp y
  rw [outside, Multiset.filter_add,Multiset.filter_eq_nil.mpr low,zero_add,
    Multiset.filter_eq_self.mpr high]
  unfold z
  clear he high z
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (fun i => y (k+i+1)),Multiset.card_add]
    simp only [many, Multiset.card_replicate] at *
    exact congrArg (· + _) ih

lemma nonunit_aim {w : ℕ → ℕ} (a : w 0 = 0) (b : w 1 = 0) (s : Multiset ℕ) :
    aim w s = aim w (nonunits s) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | @cons v s ih =>
    by_cases h : 2 ≤ v
    · simp only [nonunits,Multiset.filter_cons_of_pos _ h,
        aim,Multiset.map_cons, Multiset.sum_cons] at *
      exact congrArg (w v + ·) ih
    have e : w v = 0 := by rcases (show v=0 ∨ v=1 by omega) with rfl|rfl <;> assumption
    simp only [nonunits,Multiset.filter_cons_of_neg _ h,aim,
      Multiset.map_cons,Multiset.sum_cons,e,zero_add] at *
    exact ih

lemma aim_stock {k : ℕ} (kp : 0 < k) {s : Multiset ℕ}
    (y : ℕ → ℕ) (h : nonunits s = lowStock k y)
    (w : ℕ → ℕ) (w0 : w 0 = 0) (w1 : w 1 = 0) :
    aim w s = ∑ v ∈ range (k+1), w v * y v := by
  rw [nonunit_aim w0 w1,h]
  have st : aim w (stock k y) = aim w (lowStock k y) := by
    rw [stock_split kp,aim_add,aim_many,w1,zero_mul,add_zero]
  rw [←st,stock,aim_total,sum_range_succ' (fun v => w v*y v),w0,zero_mul,add_zero]
  apply sum_congr rfl
  intro v _
  rw [aim_many]

abbrev Fits (s : Multiset ℕ) (m n c : ℕ) : Prop :=
  ∃ f : Fin m → Multiset ℕ, (∑ i, f i) = s ∧
    ∀ i, (f i).sum = c ∧ (f i).card ≤ n

lemma fits_add {s t : Multiset ℕ} {l m n c : ℕ}
    (a : Fits s l n c) (b : Fits t m n c) : Fits (s+t) (l+m) n c := by
  obtain ⟨f,rfl,hf⟩ := a
  obtain ⟨g,rfl,hg⟩ := b
  refine ⟨Fin.append f g, ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j;rw [Fin.append_left];exact hf _
    · intro j;rw [Fin.append_right];exact hg _

lemma fits_one (s : Multiset ℕ) {n c : ℕ} (h : s.sum = c) (card : s.card ≤ n) :
    Fits s 1 n c := ⟨fun _ => s, by simp, fun _ => ⟨h,card⟩⟩

lemma high_unit {k : ℕ} (kp : 0 < k) (t : ℕ) :
    outside k (many t 1) = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro v hv
  have := (Multiset.mem_replicate.mp hv).2
  omega

lemma no_unit (k t : ℕ) : inside k (many t 1) = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro v hv
  have := (Multiset.mem_replicate.mp hv).2
  omega

/-- All the long labels are already alone with ones. Save those
packets and collect the other labels for a fresh packing. -/
lemma separate_rows {n k m : ℕ} (kp : 0 < k) (a : Bool)
    (s : Multiset ℕ) (hs : 0 ∉ s) (f : Fin m → Multiset ℕ) (he : (∑ i, f i) = s)
    (mass : ∀ i, (f i).sum = n+k)
    (stable : ∀ i v, v ∈ f i → 2 ≤ v → n+2 ≤ (f i).card + v)
    (pay : ∀ i, (∀ v ∈ f i, v ≤ k) → aim (rowCost k a) (f i) ≤ 6*k) :
    ∃ (H : Multiset ℕ) (u M : ℕ), s = H + (many u 1 + inside k s) ∧
      m = (outside k s).card + M ∧ Fits H (outside k s).card n (n+k) ∧
      (inside k s).sum + u = M*(n+k) ∧ aim (rowCost k a) (inside k s) ≤ 6*k*M := by
  induction m generalizing s with
  | zero =>
    simp at he
    subst s
    refine ⟨0,0,0,?_⟩
    simp [many,inside,outside,aim,Fits]
  | succ m ih =>
    rw [Fin.sum_univ_succ] at he
    let T := ∑ i : Fin m, f i.succ
    change f 0 + T = s at he
    have ns : 0 ∉ f 0 := fun h => hs (he ▸ Multiset.mem_add.mpr (Or.inl h))
    have nt : 0 ∉ T := fun h => hs (he ▸ Multiset.mem_add.mpr (Or.inr h))
    obtain ⟨H,u,M,h,e,p,t,w⟩ := ih T nt (fun i => f i.succ) rfl
      (fun i => mass i.succ) (fun i => stable i.succ) (fun i => pay i.succ)
    have sm := mass 0
    have ia (u v : Multiset ℕ) : inside k (u+v) = inside k u + inside k v :=
      Multiset.filter_add _ _ _
    have oa (u v : Multiset ℕ) : outside k (u+v) = outside k u + outside k v :=
      Multiset.filter_add _ _ _
    rw [←he,ia,oa]
    by_cases low : ∀ v ∈ f 0, v ≤ k
    · obtain ⟨v,X,hv,xb⟩ := remove_units _ ns
      have empty : outside k (f 0) = 0 := Multiset.filter_eq_nil.mpr
        (fun i hi => Nat.not_lt.mpr (low i hi))
      have ix : inside k (f 0) = X := by
        have chi : ∀ x ∈ X, 2 ≤ x ∧ x ≤ k := fun x hx =>
          ⟨xb _ hx,low _ (hv ▸ Multiset.mem_add.mpr (Or.inr hx))⟩
        rw [hv,ia,no_unit,zero_add]
        exact Multiset.filter_eq_self.mpr chi
      rw [ix,empty,zero_add]
      refine ⟨H,v+u,M+1,?_,by omega,p,?_,?_⟩
      · rw [←many_add,hv]
        conv => lhs;rw [h]
        ac_rfl
      · rw [hv,Multiset.sum_add,many_mass,Nat.mul_one] at sm
        rw [Multiset.sum_add,Nat.succ_mul]
        omega
      · have cst := pay 0 low
        rw [hv,aim_add,aim_many,show rowCost k a 1 = 0 by simp [rowCost],
          zero_mul,zero_add] at cst
        rw [aim_add,Nat.mul_succ]
        omega
    push Not at low
    obtain ⟨v,hv,kv⟩ := low
    have sing := isolate_large _ ns sm (stable 0) hv kv (by omega)
    have ix : inside k (f 0) = 0 := by
      rw [sing,inside,Multiset.filter_cons_of_neg _ (by omega)]
      exact no_unit _ _
    have ox : (outside k (f 0)).card = 1 := by
      rw [sing,outside,Multiset.filter_cons_of_pos _ kv]
      change (v ::ₘ outside k (many (n+k-v) 1)).card = 1
      rw [high_unit kp,Multiset.card_cons,Multiset.card_zero]
    have card : (f 0).card ≤ n := by
      rw [sing,Multiset.card_cons,many,Multiset.card_replicate]
      rw [sing,Multiset.sum_cons,many_mass,Nat.mul_one] at sm
      omega
    rw [ix,zero_add,Multiset.card_add,ox]
    refine ⟨f 0+H,u,M,?_,by omega,
      fits_add (fits_one _ sm card) p,t,w⟩
    rw [add_assoc]
    exact congrArg (f 0 + ·) h

lemma aim_over (b : ℕ) (s : Multiset ℕ) :
    aim (aboveCut b) s = (s.filter (fun v => b < v)).sum := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | @cons v s ih =>
    rw [aim,Multiset.map_cons, Multiset.sum_cons]
    by_cases h : b < v
    · rw [Multiset.filter_cons_of_pos _ h,Multiset.sum_cons, aboveCut,if_pos h]
      exact congrArg (v + ·) ih
    rw [Multiset.filter_cons_of_neg _ h,aboveCut,if_neg h,zero_add]
    exact ih

lemma tiny_labels {k : ℕ} (y : ℕ → ℕ) :
    ∀ v ∈ lowStock k y, 2 ≤ v ∧ v ≤ k := by
  intro v hv
  obtain ⟨i,hi,h⟩ := Multiset.mem_sum.mp hv
  have := (Multiset.mem_replicate.mp h).2
  have ii := mem_range.mp hi
  omega

lemma charges_pay {n k m : ℕ} (kp : 0 < k) (kn : k ≤ n) (a : Bool)
    (y : ℕ → ℕ) (hy : ∀ i < k, y (i+1) ≤ y i)
    (X : Multiset ℕ) (hx : X = lowStock k y)
    (price : aim (rowCost k a) X ≤ 6*k*m) :
    (∀ b, 2 ≤ b → b ≤ k → (X.filter (fun v => b < v)).sum ≤ (n+k-b)*m) ∧
    (X.sum+m ≤ m*(n+k) ∨ (n=k ∧ X.sum+(X.map (fun v => v%2)).sum ≤ m*(n+k))) := by
  have minv : ∀ v ∈ X, 2 ≤ v := by
    intro v hv
    exact (tiny_labels y _ (hx ▸ hv)).1
  have low : nonunits X = lowStock k y := (Multiset.filter_eq_self.mpr minv).trans hx
  have price_eq := aim_stock kp y low (rowCost k a) (by simp [rowCost]) (by simp [rowCost])
  constructor
  · intro b bl _
    have h := large_cost a kn bl y hy
    rw [←price_eq, ←aim_stock kp y low (aboveCut b) (by simp [aboveCut]) (by simp [aboveCut];omega),
      aim_over] at h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*k by omega)
    nlinarith only [h,Nat.mul_le_mul_left (n+k-b) price]
  have h := odd_cost a y hy
  rw [←price_eq,←aim_stock kp y low (aboveCut 1) (by simp [aboveCut]) (by simp [aboveCut]),
    ←aim_stock kp y low oddBig (by simp [oddBig]) (by simp [oddBig]),
    aim_over,Multiset.filter_eq_self.mpr (show ∀ v ∈ X, 1 < v from minv)] at h
  have ex : X.map oddBig = X.map (fun v => v%2) := by
    apply Multiset.map_congr rfl
    intro v hv
    exact if_pos (minv _ hv)
  unfold aim at h price
  rw [ex] at h
  rcases Nat.eq_or_lt_of_le kn with rfl|lt
  · exact Or.inr ⟨rfl,by nlinarith⟩
  have q : X.sum ≤ 2*k*m := by
    rw [mul_assoc 6] at price
    rw [mul_assoc 2];omega
  exact Or.inl (by nlinarith [Nat.mul_le_mul_left m (show k+1 ≤ n by omega)])

/-! ## Covering and restoring the low labels -/

lemma plus_one (s : Multiset ℕ) : (s.map Nat.succ).sum = s.card + s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons v s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons,ih]
    omega

lemma sum_maps {ι : Type} (s : Finset ι) (f : ι → Multiset ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hn ih => rw [sum_insert hn,Multiset.map_add,ih,sum_insert hn]

lemma initial_cover (a : H1) (b : H2) {k M : ℕ} (kp : 0 < k)
    (y : ℕ → ℕ) (hy : ∀ i < k, y (i+1) ≤ y i)
    (wt : M*k ≤ ∑ i ∈ range k, i*y (i+1)) :
    ∃ (R : Multiset ℕ) (f : Fin M → Multiset ℕ),
      R + (∑ i, f i) = lowStock k y ∧ ∀ i, (f i).card + k = (f i).sum := by
  have wt' : M*k ≤ ∑ i ∈ range (k-1), (i+1)*y (i+2) := by
    have e : k=k-1+1 := by omega
    conv_rhs at wt => rw [e,sum_range_succ',zero_mul,add_zero]
    exact wt
  obtain ⟨R,f,h,sm⟩ := packets_from_prefix a b (k-1) k kp (by omega)
    (fun i => y (i+1)) (fun i hi => hy (i+1) (by omega)) M wt'
  refine ⟨R.map Nat.succ,fun i => (f i).map Nat.succ,?_,?_⟩
  · rw [←sum_maps,←Multiset.map_add,h,sum_maps]
    apply sum_congr rfl
    intro i _
    rw [many, Multiset.map_replicate]
  intro i
  rw [Multiset.card_map,plus_one,sm]

lemma sum_units {ι : Type} (s : Finset ι) (f : ι → ℕ) (v : ℕ) :
    (∑ i ∈ s, many (f i) v) = many (∑ i ∈ s, f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [many]
  | @insert i s h ih => rw [sum_insert h,sum_insert h,ih,many_add]

lemma fill_units {m n k u : ℕ} {X : Multiset ℕ} (sm : X.sum + u = m*(n+k))
    (f : Fin m → Multiset ℕ) (hf : (∑ i, f i) = X)
    (bd : ∀ i, (f i).card + k ≤ (f i).sum ∧ (f i).sum ≤ n+k) :
    Fits (many u 1 + X) m n (n+k) := by
  let d := fun i => n+k-(f i).sum
  have pay : (∑ i, d i) = u := by
    have z : (∑ i, (d i + (f i).sum)) = ∑ _ : Fin m, (n+k) :=
      sum_congr rfl (fun i _ => Nat.sub_add_cancel (bd i).2)
    rw [sum_add_distrib,← weight_add,hf] at z
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at z
    omega
  refine ⟨fun i => many (d i) 1 + f i,?_,?_⟩
  · rw [sum_add_distrib,sum_units,pay,hf]
  intro i
  rw [Multiset.sum_add,many_mass,Nat.mul_one,Multiset.card_add,many,Multiset.card_replicate]
  have hi := bd i
  unfold d
  omega

private def CoverRows (m k : ℕ) (X : Multiset ℕ) : Prop :=
  ∃ f : Fin m → Multiset ℕ, (∑ i, f i)=X ∧ ∀ i, (f i).card + k ≤ (f i).sum

private def FitRows (m n k : ℕ) (X : Multiset ℕ) : Prop :=
  ∃ f : Fin m → Multiset ℕ, (∑ i, f i)=X ∧
    ∀ i, (f i).card + k ≤ (f i).sum ∧ (f i).sum ≤ n+k

private def Room (m n k : ℕ) (X : Multiset ℕ) : Prop :=
  (∀ b, 2 ≤ b → b ≤ k → (X.filter (fun v => b < v)).sum ≤ (n+k-b)*m) ∧
  (X.sum+m ≤ m*(n+k) ∨ (n=k ∧ X.sum+(X.map (fun v => v%2)).sum ≤ m*(n+k)))

private lemma room_remove {m n k v : ℕ} {X : Multiset ℕ}
    (h : Room m n k (v ::ₘ X)) : Room m n k X := by
  obtain ⟨pref,odd⟩ := h
  constructor
  · intro b h2 hk
    have := pref b h2 hk
    rw [Multiset.filter_cons,Multiset.sum_add] at this
    omega
  · simp only [Multiset.sum_cons, Multiset.map_cons] at odd
    omega

private lemma par_mass (B : Multiset ℕ) :
    B.sum % 2 ≤ (B.map (fun v => v%2)).sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    rw [Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    omega

private lemma row_masses {m : ℕ} (f : Fin m → Multiset ℕ) (U : Finset (Fin m)) :
    (∑ i ∈ U, f i).sum = ∑ i ∈ U, (f i).sum ∧
    ((∑ i ∈ U, f i).map (fun v => v%2)).sum =
      ∑ i ∈ U, ((f i).map (fun v => v%2)).sum := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    simp only [sum_insert ha,Multiset.sum_add,Multiset.map_add,ih.1,ih.2,and_self]

private lemma spare_slot {m n k v : ℕ} {X : Multiset ℕ}
    (h : Room m n k (v ::ₘ X)) (hv : 2 ≤ v) (vk : v ≤ k) (lo : ∀ t ∈ X, v ≤ t)
    (f : Fin m → Multiset ℕ) (cov : (∑ i, f i) = X)
    (size : ∀ i, (f i).sum ≤ n+k) :
    ∃ i, (f i).sum + v ≤ n+k := by
  obtain ⟨pref,odd⟩ := h
  have sm := row_masses f univ
  rw [cov] at sm
  by_contra! hbad
  have hmass : (n+k-(v-1))*m ≤ X.sum := by
    rw [Nat.mul_comm,← smul_eq_mul,← Fintype.card_fin m, ←card_univ, ←sum_const, sm.1]
    exact sum_le_sum (fun i _ => by have := hbad i; omega)
  by_cases large : 3 ≤ v
  · have := pref (v-1) (by omega) (by omega)
    rw [Multiset.filter_eq_self.mpr,Multiset.sum_cons] at this
    · omega
    intro b hb
    rcases Multiset.mem_cons.mp hb with rfl|hb
    · omega
    have := lo b hb
    omega
  have v2 : v=2 := by omega
  subst v
  change (n+k-1)*m ≤ X.sum at hmass
  rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons] at odd
  rcases odd with h1|⟨rfl,h2⟩
  · have eq : (n+k-1)*m + m = m*(n+k) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ n+k),Nat.mul_comm]
    omega
  have bound : m*(n+n) ≤ X.sum + (X.map (fun v => v%2)).sum := by
    have eq : m*(n+n) = ∑ _ : Fin m, (n+n) := by simp
    rw [eq, sm.1, sm.2, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := par_mass (f i)
    have h1 := hbad i
    have h2 := size i
    omega
  omega


private lemma add_item {m n k v : ℕ} {X : Multiset ℕ}
    (h : Room m n k (v ::ₘ X)) (hv : 2 ≤ v) (vk : v ≤ k) (lo : ∀ t ∈ X, v ≤ t)
    (fit : FitRows m n k X) : FitRows m n k (v ::ₘ X) := by
  obtain ⟨f,cov,size⟩ := fit
  obtain ⟨j,hj⟩ := spare_slot h hv vk lo f cov (fun i => (size i).2)
  let g := fun i => (if i=j then ({v} : Multiset ℕ) else 0)+f i
  refine ⟨g,?_,?_⟩
  · simp [g,sum_add_distrib,cov,Multiset.singleton_add]
  intro i
  by_cases ij : i=j
  · subst i
    have := (size j).1
    simp only [g,if_true,Multiset.singleton_add,Multiset.card_cons,Multiset.sum_cons]
    omega
  simpa [g,ij] using size i

private lemma drop_minimum {m k x y : ℕ} {X : Multiset ℕ}
    {f : Fin m → Multiset ℕ} (cov : (∑ i, f i)=x ::ₘ X)
    (ok : ∀ i, (f i).card + k ≤ (f i).sum)
    (j : Fin m) (B : Multiset ℕ) (hj : f j = y ::ₘ B) (xy : x ≤ y)
    (spare : B.card + k ≤ B.sum) : CoverRows m k X := by
  have hx : x ∈ ∑ i, f i := by rw [cov]; exact Multiset.mem_cons_self _ _
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hx
  obtain ⟨A,ha⟩ := Multiset.exists_cons_of_mem hi
  by_cases ij : i=j
  · subst i
    have hs : A.card+k ≤ A.sum := by
      rw [hj] at ha
      have count := congrArg Multiset.card ha
      have sm := congrArg Multiset.sum ha
      rw [Multiset.card_cons,Multiset.card_cons] at count
      rw [Multiset.sum_cons, Multiset.sum_cons] at sm
      omega
    let g := fun t => if t=j then A else f t
    refine ⟨g,?_,?_⟩
    · have eq : ∀ t, f t = (if t=j then ({x} : Multiset ℕ) else 0) + g t := by
        intro t
        by_cases tj : t=j
        · subst t; simp [ha,g,Multiset.singleton_add]
        simp [tj,g]
      have h := sum_congr (s₁:=univ) rfl (fun t _ => eq t)
      simpa only [cov,sum_add_distrib,sum_ite_eq',mem_univ,if_true,Multiset.singleton_add,
        Multiset.cons_inj_right] using h.symm
    intro t
    by_cases tj : t=j
    · subst t; simpa [g] using hs
    simpa [g,tj] using ok t
  let g := fun t => if t=i then y ::ₘ A else if t=j then B else f t
  refine ⟨g,?_,?_⟩
  · have eq : ∀ t, (if t=i then ({x} : Multiset ℕ) else 0) +
        (if t=j then ({y} : Multiset ℕ) else 0) + g t =
        (if t=i then ({y} : Multiset ℕ) else 0) + f t := by
      intro t
      by_cases ti : t=i
      · subst t
        simp [g,ha,ij,Multiset.singleton_add,Multiset.cons_swap]
      by_cases tj : t=j
      · subst t
        simp [g,hj,Ne.symm ij,Multiset.singleton_add]
      simp [g,ti,tj]
    have h := sum_congr (s₁:=univ) rfl (fun t _ => eq t)
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,cov] at h
    rw [add_comm ({x} : Multiset ℕ), add_assoc, Multiset.singleton_add x] at h
    exact (Multiset.cons_inj_right _).mp (add_left_cancel h)
  intro t
  by_cases ti : t=i
  · subst t
    have ok' := ok i
    rw [ha,Multiset.card_cons,Multiset.sum_cons] at ok'
    simp only [g,if_true,Multiset.card_cons,Multiset.sum_cons]
    omega
  by_cases tj : t=j
  · subst t; simpa [g,Ne.symm ij] using spare
  simpa [g,ti,tj] using ok t


private lemma overfull_core {n k : ℕ} (kn : k ≤ n) (B : Multiset ℕ)
    (bounds : ∀ t ∈ B, 2 ≤ t ∧ t ≤ k) (mass : n+k < B.sum) :
    ∃ (y : ℕ) (C : Multiset ℕ), B = y ::ₘ C ∧ C.card + k ≤ C.sum := by
  have ne : B ≠ 0 := by rintro rfl; simp at mass
  obtain ⟨y,hy,lo⟩ := Multiset.exists_min_image id ne
  obtain ⟨y2,yk⟩ := bounds y hy
  obtain ⟨C,hC⟩ := Multiset.exists_cons_of_mem hy
  refine ⟨y,C,hC,?_⟩
  rw [hC,Multiset.sum_cons] at mass
  have cp : 1 ≤ C.card := by
    by_contra hn
    have hz := Multiset.card_eq_zero.mp (show C.card=0 by omega)
    rw [hz,Multiset.sum_zero] at mass
    omega
  have lower : C.card * y ≤ C.sum := Multiset.card_nsmul_le_sum (fun t ht =>
    lo t (by rw [hC]; exact Multiset.mem_cons_of_mem ht))
  have : 2*C.card+y ≤ C.sum+2 := by nlinarith
  omega

private lemma trim_cover {m n k : ℕ} (kn : k ≤ n) (a : ℕ) (X : Multiset ℕ)
    (size : X.card = a) (bound : ∀ v ∈ X, 2 ≤ v ∧ v ≤ k) (room : Room m n k X)
    (cov : CoverRows m k X) : FitRows m n k X := by
  induction a using Nat.strong_induction_on generalizing X with
  | h a ih =>
    obtain ⟨f,eq,ok⟩ := cov
    by_cases small : ∀ j, (f j).sum ≤ n+k
    · exact ⟨f,eq,fun j => ⟨ok j,small j⟩⟩
    push Not at small
    obtain ⟨j,hj⟩ := small
    have inc : ∀ y ∈ f j, y ∈ X := fun y hy => by
      rw [←eq]; exact Multiset.mem_sum.mpr ⟨j,mem_univ _,hy⟩
    obtain ⟨y,B,hB,hsp⟩ := overfull_core kn (f j) (fun v hv => bound v (inc _ hv)) hj
    have hy : y ∈ X := inc y (by rw [hB]; exact Multiset.mem_cons_self _ _)
    have hne : X ≠ 0 := by rintro rfl; simp at hy
    obtain ⟨v,hv,lo⟩ := Multiset.exists_min_image id hne
    obtain ⟨vl,vu⟩ := bound v hv
    obtain ⟨Y,e⟩ := Multiset.exists_cons_of_mem hv
    have sub : ∀ t ∈ Y, t ∈ X :=
      fun t ht => by rw [e]; exact Multiset.mem_cons_of_mem ht
    have covY : CoverRows m k Y :=
      drop_minimum (eq.trans e) ok j B hB (lo y hy) hsp
    rw [e] at room ⊢
    rw [e,Multiset.card_cons] at size
    apply add_item room vl vu (fun t ht => lo _ (sub t ht))
    exact ih Y.card (by omega) Y rfl (fun t ht => bound t (sub _ ht))
      (room_remove room) covY

lemma restore_cover {m n k : ℕ} (_hk : 0 < k) (kn : k ≤ n) (X : Multiset ℕ)
    (bound : ∀ v ∈ X, 2 ≤ v ∧ v ≤ k)
    (pref : ∀ b, 2 ≤ b → b ≤ k → (X.filter (fun v => b < v)).sum ≤ (n+k-b)*m)
    (parity : X.sum+m ≤ m*(n+k) ∨ (n=k ∧ X.sum+(X.map (fun v => v%2)).sum ≤ m*(n+k)))
    (cover : ∃ (R : Multiset ℕ) (f : Fin m → Multiset ℕ), R + (∑ i, f i) = X ∧
      ∀ i, (f i).card + k = (f i).sum) :
    ∃ f : Fin m → Multiset ℕ, (∑ i, f i)=X ∧
      ∀ i, (f i).card + k ≤ (f i).sum ∧ (f i).sum ≤ n+k := by
  by_cases zero : m=0
  · subst m
    have xx : X.card * 2 ≤ X.sum := Multiset.card_nsmul_le_sum (fun v hv => (bound v hv).1)
    have emp := Multiset.card_eq_zero.mp (show X.card=0 by simp at parity; omega)
    exact ⟨fun _ => 0,by simp [emp],fun i => Fin.elim0 i⟩
  apply trim_cover kn X.card X rfl bound ⟨pref, parity⟩
  obtain ⟨R,f,eq,hf⟩ := cover
  let j : Fin m := ⟨0,by omega⟩
  let g := fun i => (if i=j then R else 0)+f i
  have extra : R.card * 2 ≤ R.sum := Multiset.card_nsmul_le_sum (fun t ht =>
    (bound t (by rw [←eq]; exact Multiset.mem_add.mpr (Or.inl ht))).1)
  refine ⟨g,by simp [g,sum_add_distrib,eq],?_⟩
  intro i
  have := hf i
  by_cases h : i=j
  · simp only [g,if_pos h,Multiset.sum_add,Multiset.card_add]
    omega
  simp [g,h,this]

lemma pad_stock {K c : ℕ} (le : K ≤ c) (y : ℕ → ℕ)
    (hy : ∀ i < K, y (i+1) ≤ y i) :
    ∃ z : ℕ → ℕ, (∀ i < c, z (i+1) ≤ z i) ∧
      stock c z = stock K y ∧
      (∑ i ∈ range (c+1), z i) = ∑ i ∈ range (K+1), y i ∧
      (∑ i ∈ range (c+1), i*z i) = ∑ i ∈ range (K+1), i*y i := by
  let z := fun i => if i ≤ K then y i else 0
  have pm : ∀ i < c, z (i+1) ≤ z i := by
    intro i _
    unfold z
    split_ifs with h1 h2
    · exact hy _ h1
    all_goals omega
  have sub : range (K+1) ⊆ range (c+1) := range_mono (by omega)
  refine ⟨z,pm,?_,?_,?_⟩
  · have eq : stock K z = stock K y := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      simp only [z,if_pos (show i+1 ≤ K by omega)]
    rw [←eq]
    symm
    apply sum_subset (range_mono le)
    intro i _ hi
    have := mt mem_range.mpr hi
    simp [z,show ¬ i+1 ≤ K by omega,many]
  · have eq : (∑ i ∈ range (K+1), z i) = ∑ i ∈ range (K+1), y i := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      exact if_pos (by omega)
    rw [←eq]
    symm
    apply sum_subset sub
    intro i _ hi
    have := mt mem_range.mpr hi
    exact if_neg (by omega)
  · have eq : (∑ i ∈ range (K+1), i*z i) = ∑ i ∈ range (K+1), i*y i := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show z i = y i from if_pos (by omega)]
    rw [←eq]
    symm
    apply sum_subset sub
    intro i _ hi
    have := mt mem_range.mpr hi
    rw [show z i = 0 from if_neg (by omega),mul_zero]

lemma card_total {ι : Type} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hn ih => rw [sum_insert hn,Multiset.card_add,ih,sum_insert hn]

lemma zeros_total {m n K : ℕ} (f : Fin m → Multiset ℕ) (y : ℕ → ℕ)
    (num : ∑ i ∈ range (K+1), y i = n*m) (rows : (∑ i, f i) = stock K y)
    (bd : ∀ i, (f i).card ≤ n) : (∑ i, (n-(f i).card)) = y 0 := by
  have ct : (∑ i,(f i).card) + y 0 = n*m := by
    rw [←card_total,rows,stock,card_total]
    rw [sum_range_succ'] at num
    simpa only [many,Multiset.card_replicate] using num
  have e : (∑ i, (n-(f i).card + (f i).card)) = ∑ _ : Fin m, n :=
    sum_congr rfl (fun i _ => Nat.sub_add_cancel (bd i))
  rw [sum_add_distrib] at e
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm m n] at e
  omega

lemma lost_weight (s : Multiset ℕ) (pos : 0 ∉ s) :
    (s.filter (fun v => 3 ≤ v)).sum + s.card ≤ s.sum + (s.filter (fun v => 3 ≤ v)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons v s ih =>
    have ns : 0 ∉ s := fun h => pos (Multiset.mem_cons_of_mem h)
    have nv : v ≠ 0 := by intro e;subst v;exact pos (Multiset.mem_cons_self _ _)
    have h := ih ns
    rw [Multiset.card_cons, Multiset.sum_cons]
    by_cases ok : 3 ≤ v
    · rw [Multiset.filter_cons_of_pos (p := fun v => 3 ≤ v) _ ok,Multiset.sum_cons,Multiset.card_cons]
      omega
    rw [Multiset.filter_cons_of_neg (p := fun v => 3 ≤ v) _ ok]
    omega

/-! ## The length bound -/

/-- The nonbinding packing theorem, strengthened for the range n < c ≤ 2n.
The number of rows is arbitrary. -/
theorem middle_rows {n k m : ℕ} (kp : 0 < k) (kn : k ≤ n)
    (y : ℕ → ℕ) (hy : ∀ i < n+k, y (i+1) ≤ y i)
    (num : ∑ i ∈ range (n+k+1), y i = n*m)
    (wt : ∑ i ∈ range (n+k+1), i*y i = (n+k)*m) :
    Fits (stock (n+k) y) m n (n+k) := by
  have pos := stock_pos (n+k) y
  have start := free_rows (n+k) m (n+k) (by omega) le_rfl y hy wt
  rcases trim_rows kn _ pos start with ok | ⟨f,mode,he,mass,stable,pay⟩
  · exact ok
  obtain ⟨H,u,M,eq,sz,fit,sm,price⟩ := separate_rows kp mode _ pos f he mass stable pay
  obtain ⟨low,high⟩ := stock_parts kp n y
  rw [low] at eq sm price
  have hshort : ∀ i < k, y (i+1) ≤ y i := fun i hi => hy i (by omega)
  have ex := enough_extras kp kn y hy num wt
  have e : M*k ≤ ∑ i ∈ range k, i*y (i+1) := by
    rw [sz,add_mul,high] at ex
    omega
  have init := initial_cover layer_regular layer_split kp y hshort e
  obtain ⟨pref,odd⟩ := charges_pay kp kn mode y hshort _ rfl price
  obtain ⟨g,hg,bd⟩ := restore_cover kp kn (lowStock k y) (tiny_labels y) pref odd init
  have done := fill_units sm g hg bd
  rw [eq,sz]
  exact fits_add fit done

theorem middle_all {n c K m : ℕ} (lo : n < c)
    (hi : c ≤ 2*n) (le : K ≤ c) (y : ℕ → ℕ) (hy : ∀ i < K, y (i+1) ≤ y i)
    (num : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m) :
    Fits (stock K y) m n c := by
  obtain ⟨k,rfl⟩ : ∃ k, c=n+k := ⟨c-n,by omega⟩
  obtain ⟨z,hz,rows,ct,w⟩ := pad_stock le y hy
  rw [←rows]
  exact middle_rows (by omega) (by omega) z hz (ct.trans num) (w.trans wt)

end PerLayer

open PerLayer

theorem OMA.solution : OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1.H2 := by
  intro n j m c _ _ kc lo hi y hy num wt _
  obtain ⟨f,ef,hf⟩ := middle_all lo hi kc y hy num wt
  refine ⟨fun i => (f i).filter (fun v => 3 ≤ v), ?_, ?_, ?_, ?_⟩
  · rw [← keep_sum,ef,stock,keep_pool]
  · intro i
    exact (packet_budget (f i)).1.trans (hf i).1.le
  · calc
      _ ≤ ∑ i, (f i).count 1 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← (hf i).1]
        exact (packet_budget (f i)).2
      _ = y 1 := by rw [← ones_sum,ef,stock,ones_pool]
  · rw [← zeros_total f y num ef (fun i => (hf i).2)]
    apply sum_le_sum
    intro i _
    have pos : 0 ∉ f i := by
      intro h
      apply stock_pos (j+2) y
      rw [←ef]
      exact Multiset.mem_sum.mpr ⟨i,mem_univ _,h⟩
    have e := lost_weight (f i) pos
    have p := hf i
    change n - ((f i).filter (fun v => 3 ≤ v)).card -
      (c-((f i).filter (fun v => 3 ≤ v)).sum) ≤ n - (f i).card
    omega
