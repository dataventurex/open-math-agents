import OMAReductions.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R1
import Mathlib

/-!
# Matching tokens on diagonals to prescribed capacities

A token has two possible bins. We prove Hall's condition for these
choices with capacities. Fixing the set of bins on one side, the number
of tokens available at coordinate i can drop by at most d + 1 in d
steps, by the form of the diagonal lengths. The capacities drop by at
least d until reaching zero. It follows that if there is a positive
excess at i it is nonnegative at every later coordinate. Thus a suffix
maximises the excess. Apply this to both sides.

For two suffixes starting at a and b, the number of tokens meeting both
is the sum of the positive parts of z - a - b. The prefix hypothesis
and equal totals bound this by the sum of the positive parts of x - a
and y - b, which is exactly the capacity of the suffixes.
-/

open Finset

namespace DiagonalMatching

/-- A token in a diagonal of length `z h`. Its two coordinates add to `z h - 1`. -/
private abbrev Cell {m : ℕ} (z : Fin m → ℕ) := Σ h, Fin (z h)

/-- The number of selected tokens at first coordinate `i`. -/
private def leftHits {m : ℕ} {z : Fin m → ℕ} (B : Cell z → Bool) (i : ℕ) : ℕ :=
  ∑ p : Cell z, if B p = true ∧ p.2.val = i then 1 else 0

/-- The number of unselected tokens at reflected coordinate `j`. -/
private def rightHits {m : ℕ} {z : Fin m → ℕ} (B : Cell z → Bool) (j : ℕ) : ℕ :=
  ∑ p : Cell z, if B p = false ∧ p.2.val + j + 1 = z p.1 then 1 else 0
noncomputable section
open scoped Classical

private def tally {m : ℕ} (x : Fin m → ℕ) (u : ℕ) : ℕ :=
  ∑ i, if u < x i then 1 else 0

private def slots {m : ℕ} (x : Fin m → ℕ) (I : Set ℕ) : ℕ :=
  ∑ p : Cell x, if p.2.val ∈ I then 1 else 0

private def other {m : ℕ} {z : Fin m → ℕ} (p : Cell z) : ℕ :=
  z p.1 - (p.2.val + 1)

private def links {m : ℕ} (z : Fin m → ℕ) (I J : Set ℕ) : ℕ :=
  ∑ p : Cell z, if p.2.val ∈ I ∧ other p ∈ J then 1 else 0

private def degree {m : ℕ} (z : Fin m → ℕ) (J : Set ℕ) (u : ℕ) : ℕ :=
  ∑ i, if u < z i ∧ z i - (u + 1) ∈ J then 1 else 0

private theorem slot_count {m : ℕ} (x : Fin m → ℕ) (u : ℕ) :
    (∑ p : Cell x, if p.2.val = u then 1 else 0) = tally x u := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = u then 1 else 0)]
  simp

private theorem slot_sum {m M : ℕ} (x : Fin m → ℕ) (I : Set ℕ) (hM : ∀ i, x i ≤ M) :
    slots x I = ∑ u ∈ range M, if u ∈ I then tally x u else 0 := by
  have hm : ∀ p ∈ (univ : Finset (Cell x)), p.2.val ∈ range M :=
    fun p _ => mem_range.mpr (lt_of_lt_of_le p.2.isLt (hM p.1))
  unfold slots
  rw [← sum_fiberwise_of_maps_to (g := fun p : Cell x => p.2.val) hm]
  refine sum_congr rfl fun u _ => ?_
  rw [← slot_count, sum_filter, ite_sum_zero]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.2.val = u <;> simp [h]

private theorem link_sum {m M : ℕ} (z : Fin m → ℕ) (I J : Set ℕ) (hM : ∀ i, z i ≤ M) :
    links z I J = ∑ u ∈ range M, if u ∈ I then degree z J u else 0 := by
  have hm : ∀ p ∈ (univ : Finset (Cell z)), p.2.val ∈ range M :=
    fun p _ => mem_range.mpr (lt_of_lt_of_le p.2.isLt (hM p.1))
  unfold links
  rw [← sum_fiberwise_of_maps_to (g := fun p : Cell z => p.2.val) hm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_filter, Fintype.sum_sigma]
  unfold degree
  rw [ite_sum_zero]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : Fin (z i), if j.val = u then
      (if j.val ∈ I ∧ z i - (j.val + 1) ∈ J then 1 else 0) else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = u then
      (if j ∈ I ∧ z i - (j+1) ∈ J then 1 else 0) else 0)]
  rw [sum_ite_eq']
  simp only [mem_range]
  split_ifs <;> grind

private theorem links_symm {m : ℕ} (z : Fin m → ℕ) (I J : Set ℕ) :
    links z I J = links z J I := by
  unfold links
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Fin.revPerm (n := z i))]
  refine sum_congr rfl fun j _ => ?_
  change (if (Fin.rev j).val ∈ I ∧ z i - ((Fin.rev j).val + 1) ∈ J then 1 else 0) =
    (if j.val ∈ J ∧ z i - (j.val + 1) ∈ I then 1 else 0)
  rw [Fin.val_rev]
  have h : z i - (z i - (j.val + 1) + 1) = j.val := by omega
  simp [h, and_comm]

/-- The extra diagonal has length t+k, including k=0. -/
private theorem one_extra {m t k : ℕ} (hm : 1 ≤ m) (hk : k < m)
    (z : Fin m → ℕ) (hz : ∀ i, z i = t + i.val + if i.val < k then 1 else 0)
    (F : ℕ → ℕ) :
    (∑ i, F (z i)) = (∑ j ∈ range (m-1), F (t+1+j)) + F (t+k) := by
  simp_rw [hz]
  rw [Fin.sum_univ_eq_sum_range (fun j => F (t+j+if j<k then 1 else 0))]
  have extra : ∀ n : ℕ, k ≤ n →
      (∑ j ∈ range n, F (t+j+if j<k then 1 else 0)) + F t =
        (∑ j ∈ range n, F (t+j)) + F (t+k) := by
    intro n hkn
    induction n, hkn using Nat.le_induction with
    | base =>
      have h : (∑ j ∈ range k, F (t+j+if j<k then 1 else 0)) =
          ∑ j ∈ range k, F (t+(j+1)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [if_pos (mem_range.mp hj), add_assoc]
      rw [h]
      have h1 := sum_range_succ' (fun j => F (t+j)) k
      rw [sum_range_succ] at h1
      simpa using h1.symm
    | succ n hkn ih =>
      rw [sum_range_succ, sum_range_succ, if_neg (by omega : ¬n<k), add_zero]
      omega
  have he := extra m (by omega)
  have hc : (∑ j ∈ range m, F (t+j)) = (∑ j ∈ range (m-1), F (t+1+j)) + F t := by
    have h := sum_range_succ' (fun j => F (t+j)) (m-1)
    rw [Nat.sub_add_cancel hm] at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  omega

private def window (t n : ℕ) (J : Set ℕ) (u : ℕ) : ℕ :=
  ∑ j ∈ range n, if u < t+1+j ∧ t+1+j-(u+1) ∈ J then 1 else 0

private theorem window_step (t n : ℕ) (J : Set ℕ) (u : ℕ) :
    window t n J u ≤ window t n J (u+1) + 1 := by
  cases n with
  | zero => simp [window]
  | succ n =>
    unfold window
    rw [sum_range_succ, sum_range_succ']
    have h : (∑ j ∈ range n, if u < t+1+j ∧ t+1+j-(u+1) ∈ J then 1 else 0) =
        ∑ j ∈ range n, if u+1 < t+1+(j+1) ∧ t+1+(j+1)-(u+1+1) ∈ J then 1 else 0 := by
      refine sum_congr rfl fun j _ => ?_
      simp only [← add_assoc, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    rw [h]
    split_ifs <;> omega

private theorem degree_drop {m t k : ℕ} (hm : 1 ≤ m) (hk : k < m)
    (z : Fin m → ℕ) (hz : ∀ i, z i = t + i.val + if i.val < k then 1 else 0)
    (J : Set ℕ) {u v : ℕ} (huv : u ≤ v) :
    degree z J u ≤ degree z J v + (v-u) + 1 := by
  have bounds (a : ℕ) : window t (m-1) J a ≤ degree z J a ∧
      degree z J a ≤ window t (m-1) J a + 1 := by
    have e := one_extra hm hk z hz (fun d => if a < d ∧ d - (a+1) ∈ J then 1 else 0)
    unfold degree window
    rw [e]
    split_ifs <;> omega
  have h : window t (m-1) J u ≤ window t (m-1) J v + (v-u) := by
    induction v, huv using Nat.le_induction with
    | base => simp
    | succ v h ih =>
      have he := window_step t (m-1) J v
      omega
  exact le_trans (bounds u).2 (by have := (bounds v).1; omega)

private theorem tally_bound {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℕ)
    (hx0 : x ⟨0,hm⟩ = 0) : tally x 0 < m := by
  unfold tally
  rw [← card_filter]
  have h : (univ.filter fun i => 0 < x i) ⊂ (univ : Finset (Fin m)) := by
    refine ⟨filter_subset _ _, ?_⟩
    intro hs
    have := (mem_filter.mp (hs (mem_univ (⟨0,hm⟩ : Fin m)))).2
    omega
  simpa using card_lt_card h

private theorem tally_strict {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℕ)
    (hx0 : x ⟨0,hm⟩ = 0)
    (hx : ∀ i j, i ≤ j → x i ≤ x j ∧ x j + i.val ≤ x i + j.val) :
    ∀ u, 0 < tally x (u+1) → tally x (u+1) < tally x u := by
  intro u hs
  unfold tally at *
  rw [← card_filter] at hs
  obtain ⟨j,hj⟩ := card_pos.mp hs
  have hex : ∃ n : ℕ, ∃ hn : n < m, u < x ⟨n,hn⟩ :=
    ⟨j.val,j.isLt,lt_trans (Nat.lt_succ_self u) (mem_filter.mp hj).2⟩
  let n := Nat.find hex
  obtain ⟨hn,hun⟩ := Nat.find_spec hex
  have hpos : 0 < n := by
    by_contra! h
    have eq : (⟨Nat.find hex,hn⟩ : Fin m) = ⟨0,hm⟩ := Fin.ext (by exact Nat.eq_zero_of_le_zero h)
    rw [eq, hx0] at hun
    omega
  let j' : Fin m := ⟨n-1, by change Nat.find hex - 1 < m; omega⟩
  have hlow : x j' ≤ u := by
    by_contra! hb
    exact Nat.find_min hex (show n-1 < n from by omega) ⟨j'.isLt,hb⟩
  have hb := (hx j' ⟨n,hn⟩ (by simp [j'])).2
  change x ⟨n,hn⟩ + (n-1) ≤ x j' + n at hb
  change u < x ⟨n,hn⟩ at hun
  rw [← card_filter, ← card_filter]
  apply card_lt_card
  constructor
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (Nat.lt_succ_self u) (mem_filter.mp hi).2⟩
  · intro hh
    have he := (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ _,hun⟩))).2
    omega

private theorem tally_falls {m : ℕ} (x : Fin m → ℕ)
    (hx : ∀ u, 0 < tally x (u+1) → tally x (u+1) < tally x u)
    {u v : ℕ} (huv : u ≤ v) (hv : 0 < tally x v) :
    tally x v + (v-u) ≤ tally x u := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    have hlt := hx v hv
    have hi := ih (by omega)
    omega

private theorem suffix_cut {m t k : ℕ} (hm : 1 ≤ m) (hk : k < m)
    (z : Fin m → ℕ) (hz : ∀ i, z i = t + i.val + if i.val < k then 1 else 0)
    (x : Fin m → ℕ) (hx : ∀ u, 0 < tally x (u+1) → tally x (u+1) < tally x u)
    (I J : Set ℕ) :
    ∃ a : ℕ, links z I J + slots x (Set.Ici a) ≤ links z (Set.Ici a) J + slots x I := by
  let M := (∑ i, x i) + ∑ i, z i
  have hb (i : Fin m) : x i ≤ M := by
    have := single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold M
    omega
  have hc (i : Fin m) : z i ≤ M := by
    have := single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold M
    omega
  have hM : tally x M = 0 := by
    exact sum_eq_zero fun i _ => if_neg (not_lt.mpr (hb i))
  have hex : ∃ a, tally x a = 0 ∨ tally x a < degree z J a := ⟨M,Or.inl hM⟩
  let a := Nat.find hex
  refine ⟨a, ?_⟩
  rw [link_sum z I J hc, link_sum z (Set.Ici a) J hc, slot_sum x I hb,
    slot_sum x (Set.Ici a) hb, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  by_cases hu : a ≤ u
  · have h : tally x u ≤ degree z J u := by
      by_cases hp : tally x u = 0
      · omega
      have hd := degree_drop hm hk z hz J hu
      have hf := tally_falls x hx hu (Nat.pos_of_ne_zero hp)
      have ha : tally x a = 0 ∨ tally x a < degree z J a := Nat.find_spec hex
      omega
    by_cases hI : u ∈ I <;> simp [hI, Set.mem_Ici, hu, h]
  · have h : degree z J u ≤ tally x u := by
      have hno := Nat.find_min hex (show u < a from lt_of_not_ge hu)
      exact le_of_not_gt fun h => hno (Or.inr h)
    by_cases hI : u ∈ I <;> simp [hI, Set.mem_Ici, hu, h]

private theorem slot_suffix {m : ℕ} (x : Fin m → ℕ) (a : ℕ) :
    slots x (Set.Ici a) = ∑ i, (x i - a) := by
  unfold slots
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp only [Set.mem_Ici]
  rw [Fin.sum_univ_eq_sum_range (fun j => if a ≤ j then 1 else 0), ← card_filter]
  have h : (range (x i)).filter (fun j => a ≤ j) = Ico a (x i) := by
    ext j
    simp [and_comm]
  rw [h, Nat.card_Ico]

private theorem link_suffix {m : ℕ} (z : Fin m → ℕ) (a b : ℕ) :
    links z (Set.Ici a) (Set.Ici b) = ∑ i, (z i - (a+b)) := by
  unfold links
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp only [Set.mem_Ici, other]
  rw [Fin.sum_univ_eq_sum_range (fun j => if a ≤ j ∧ b ≤ z i - (j+1) then 1 else 0),
    ← card_filter]
  have h : (range (z i)).filter (fun j => a ≤ j ∧ b ≤ z i - (j+1)) =
      Ico a (z i - b) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h, Nat.card_Ico]
  omega

private theorem suffix_bound {m : ℕ} (x y z : Fin m → ℕ) (hz : Monotone z)
    (hs : (∑ i, (x i + y i)) = ∑ i, z i)
    (hp : ∀ l : ℕ, (∑ i : Fin m with i.val < l, (x i + y i)) ≤
      ∑ i : Fin m with i.val < l, z i) (a b : ℕ) :
    links z (Set.Ici a) (Set.Ici b) ≤ slots x (Set.Ici a) + slots y (Set.Ici b) := by
  rw [link_suffix, slot_suffix, slot_suffix]
  have hex : ∃ l : ℕ, ∀ i : Fin m, l ≤ i.val → a+b < z i :=
    ⟨m,fun i hi => by omega⟩
  let l := Nat.find hex
  have hh (i : Fin m) (hi : i.val < l) : z i ≤ a+b := by
    by_contra! h
    exact Nat.find_min hex hi (fun j hj => lt_of_lt_of_le h (hz (by exact hj)))
  let S := univ.filter (fun i : Fin m => ¬ i.val < l)
  have he : (∑ i ∈ S, z i) ≤ ∑ i ∈ S, (x i + y i) := by
    have h1 := sum_filter_add_sum_filter_not univ (fun i : Fin m => i.val < l) z
    have h2 := sum_filter_add_sum_filter_not univ (fun i : Fin m => i.val < l)
      (fun i => x i + y i)
    have h3 := hp l
    unfold S
    omega
  have hzero : (∑ i : Fin m with i.val < l, (z i - (a+b))) = 0 := by
    exact sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (hh i (mem_filter.mp hi).2)
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin m => i.val < l), hzero, zero_add]
  have hd : (∑ i ∈ S, (z i - (a+b))) + (∑ _i ∈ S, (a+b)) = ∑ i ∈ S, z i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => Nat.sub_add_cancel ?_
    have hpos : a+b < z i := Nat.find_spec hex i (le_of_not_gt (mem_filter.mp hi).2)
    omega
  have hc : (∑ i ∈ S, (x i + y i)) ≤
      (∑ i ∈ S, (x i - a + (y i - b))) + (∑ _i ∈ S, (a+b)) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by omega
  rw [← sum_add_distrib]
  exact le_trans (show (∑ i ∈ S, (z i - (a+b))) ≤
      ∑ i ∈ S, (x i - a + (y i - b)) by omega)
    (sum_le_sum_of_subset (subset_univ S))

private theorem hall_cut {m t k : ℕ} (hm : 1 ≤ m) (hk : k < m)
    (x y z : Fin m → ℕ)
    (hx : ∀ u, 0 < tally x (u+1) → tally x (u+1) < tally x u)
    (hy : ∀ u, 0 < tally y (u+1) → tally y (u+1) < tally y u)
    (hz : ∀ i, z i = t + i.val + if i.val < k then 1 else 0)
    (hs : (∑ i, (x i + y i)) = ∑ i, z i)
    (hp : ∀ l : ℕ, (∑ i : Fin m with i.val < l, (x i + y i)) ≤
      ∑ i : Fin m with i.val < l, z i) (I J : Set ℕ) :
    links z I J ≤ slots x I + slots y J := by
  have hmono : Monotone z := by
    intro i j hij
    rw [hz, hz]
    split_ifs <;> omega
  obtain ⟨a,ha⟩ := suffix_cut hm hk z hz x hx I J
  obtain ⟨b,hb⟩ := suffix_cut hm hk z hz y hy J (Set.Ici a)
  rw [links_symm z J, links_symm z (Set.Ici b)] at hb
  have hc := suffix_bound x y z hmono hs hp a b
  omega

private def nextTo {m : ℕ} {x y z : Fin m → ℕ} (p : Cell z) :
    Cell x ⊕ Cell y → Prop
  | .inl a => p.2.val = a.2.val
  | .inr b => other p = b.2.val

private def located {m : ℕ} {x y : Fin m → ℕ} (I J : Set ℕ) :
    Cell x ⊕ Cell y → Prop
  | .inl a => a.2.val ∈ I
  | .inr b => b.2.val ∈ J

private theorem matching {m : ℕ} (x y z : Fin m → ℕ)
    (hs : (∑ i, (x i + y i)) = ∑ i, z i)
    (hc : ∀ I J, links z I J ≤ slots x I + slots y J) :
    ∃ e : Cell z ≃ Cell x ⊕ Cell y, ∀ p, nextTo p (e p) := by
  let A (p : Cell z) : Finset (Cell x ⊕ Cell y) := univ.filter (nextTo p)
  have hall (S : Finset (Cell z)) : S.card ≤ (S.biUnion A).card := by
    let I : Set ℕ := {i | ∃ p ∈ S, p.2.val = i}
    let J : Set ℕ := {j | ∃ p ∈ S, other p = j}
    have h1 : S.card ≤ links z I J := by
      unfold links
      apply le_trans _ (sum_le_sum_of_subset (subset_univ S))
      calc
        S.card = ∑ _p ∈ S, (1 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun p hp => by
          rw [if_pos (show p.2.val ∈ I ∧ other p ∈ J from
            ⟨⟨p,hp,rfl⟩,⟨p,hp,rfl⟩⟩)]
    let T : Finset (Cell x ⊕ Cell y) := univ.filter (located I J)
    have h2 : T.card = slots x I + slots y J := by
      unfold T
      rw [card_filter, Fintype.sum_sum_type]
      rfl
    have h3 : T ⊆ S.biUnion A := by
      intro q hq
      have hh := (mem_filter.mp hq).2
      cases q with
      | inl a =>
        change a.2.val ∈ I at hh
        obtain ⟨p,hp,he⟩ := hh
        exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,he⟩⟩
      | inr b =>
        change b.2.val ∈ J at hh
        obtain ⟨p,hp,he⟩ := hh
        exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    exact h1.trans ((hc I J).trans (h2 ▸ card_le_card h3))
  obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  have he : Fintype.card (Cell z) = Fintype.card (Cell x ⊕ Cell y) := by
    rw [sum_add_distrib] at hs
    simpa [Cell, Fintype.card_sum, Fintype.card_sigma] using hs.symm
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,he⟩)
  exact ⟨e,fun p => (mem_filter.mp (ha p)).2⟩

private theorem fill_cells {m : ℕ} (x y z : Fin m → ℕ)
    (hs : (∑ i, (x i + y i)) = ∑ i, z i)
    (hc : ∀ I J, links z I J ≤ slots x I + slots y J) :
    ∃ B : Cell z → Bool, (∀ i, leftHits B i = tally x i) ∧
      (∀ j, rightHits B j = tally y j) := by
  obtain ⟨e,he⟩ := matching x y z hs hc
  let B : Cell z → Bool := fun p => (e p).isLeft
  refine ⟨B, ?_, ?_⟩
  · intro i
    let F : Cell x ⊕ Cell y → ℕ := Sum.elim (fun a => if a.2.val = i then 1 else 0)
      (fun _ => 0)
    have h : leftHits B i = ∑ p, F (e p) := by
      refine sum_congr rfl fun p _ => ?_
      have hn := he p
      unfold B
      cases eq : e p with
      | inl a =>
        rw [eq] at hn
        change p.2.val = a.2.val at hn
        simp [F,hn]
      | inr b => simp [F]
    rw [h, e.sum_comp F, Fintype.sum_sum_type]
    change (∑ p : Cell x, if p.2.val = i then 1 else 0) +
      (∑ _p : Cell y, 0) = _
    rw [slot_count, sum_const_zero, add_zero]
  · intro j
    let F : Cell x ⊕ Cell y → ℕ := Sum.elim (fun _ => 0)
      (fun b => if b.2.val = j then 1 else 0)
    have h : rightHits B j = ∑ p, F (e p) := by
      refine sum_congr rfl fun p _ => ?_
      have hn := he p
      unfold B
      cases eq : e p with
      | inl a => simp [F]
      | inr b =>
        rw [eq] at hn
        change z p.1 - (p.2.val+1) = b.2.val at hn
        have hiff : p.2.val + j + 1 = z p.1 ↔ b.2.val = j := by
          have := p.2.isLt
          omega
        simp [F,hiff]
    rw [h, e.sum_comp F, Fintype.sum_sum_type]
    change (∑ _p : Cell x, 0) +
      (∑ p : Cell y, if p.2.val = j then 1 else 0) = _
    rw [slot_count, sum_const_zero, zero_add]

end

end DiagonalMatching

open DiagonalMatching

theorem OMA.solution : OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R1.H2 := by
  intro m t k hm hk x y hx0 hy0 hx hy hs hp
  let z (i : Fin m) := t + i.val + if i.val < k then 1 else 0
  have hxt := tally_strict hm x hx0 hx
  have hyt := tally_strict hm y hy0 hy
  have hc := hall_cut hm hk x y z hxt hyt (t := t) (fun _ => rfl) hs hp
  exact fill_cells x y z hs hc
