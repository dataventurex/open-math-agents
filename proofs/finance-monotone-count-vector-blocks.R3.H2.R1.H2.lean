import OMAReductions.R_finance_monotone_count_vector_blocks_R3_H2_R1
import Mathlib

/-!
# Laying out a decreasing inventory

Take the longest n horizontal layers as the supports of the columns.
Extra copies occur only at labels in every such layer. Distribute them
in increasing order, cyclically until the longest column is full.
Assign the rest to the remaining slots in order of column index.

The construction uses cumulative counts. Up to the cut where cyclic
distribution finishes they differ by at most one for each threshold.
If a later row has a smaller entry than an earlier one, this cut
must already have been passed. Column zero then has slope one from
the earlier row onwards. No hypothesis about the total weight is used.

Parent reduction: https://github.com/lefttosolve2/open-math-agents/pull/395298
-/

open Finset
open OMA.S_finance_monotone_count_vector_blocks

namespace ColumnLayout

/- The first n horizontal layers form the supports of the columns.
The excess copies go into equal rounds until the longest column is
full, then into the remaining slots in order. -/

private def initial (y : ℕ → ℕ) (j v : ℕ) : ℕ :=
  ∑ w ∈ range v, if j < y w then 1 else 0

private def extra (y : ℕ → ℕ) (n v : ℕ) : ℕ :=
  ∑ w ∈ range v, (y w - n)

private def rounds (n r j : ℕ) : ℕ :=
  r / n + if j < r % n then 1 else 0

private def bins (d : ℕ → ℕ) (r j : ℕ) : ℕ :=
  min (d j) (r - ∑ k ∈ range j, d k)

private def give (n p : ℕ) (d : ℕ → ℕ) (r j : ℕ) : ℕ :=
  rounds n (min r (n*p)) j + bins d (r - n*p) j

private theorem units (r n : ℕ) :
    (∑ j ∈ range n, if j < r then 1 else 0) = min r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    split <;> omega

private theorem rounds_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (∑ j ∈ range n, rounds n r j) = r := by
  simp only [rounds, sum_add_distrib, units, sum_const, card_range, smul_eq_mul]
  rw [min_eq_left (Nat.mod_lt r hn).le]
  exact Nat.div_add_mod r n

private theorem bins_sum (n r : ℕ) (d : ℕ → ℕ) :
    (∑ j ∈ range n, bins d r j) = min r (∑ j ∈ range n, d j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    unfold bins
    omega

private theorem give_sum {n p r : ℕ} (hn : 1 ≤ n) (d : ℕ → ℕ)
    (hr : r ≤ n*p + ∑ j ∈ range n, d j) :
    (∑ j ∈ range n, give n p d r j) = r := by
  simp only [give, sum_add_distrib, rounds_sum hn, bins_sum]
  omega

private theorem rounds_mono (n j : ℕ) {r s : ℕ} (hrs : r ≤ s) :
    rounds n r j ≤ rounds n s j := by
  have hd : r / n ≤ s / n := Nat.div_le_div_right hrs
  by_cases he : r / n = s / n
  · have h₁ := Nat.div_add_mod r n
    have h₂ := Nat.div_add_mod s n
    rw [he] at h₁
    unfold rounds
    split_ifs <;> omega
  · unfold rounds
    split_ifs <;> omega

private theorem give_mono (n p : ℕ) (d : ℕ → ℕ) (j : ℕ) {r s : ℕ} (hrs : r ≤ s) :
    give n p d r j ≤ give n p d s j := by
  unfold give
  exact Nat.add_le_add (rounds_mono n j (min_le_min_right _ hrs))
    (min_le_min_left _ (Nat.sub_le_sub_right (Nat.sub_le_sub_right hrs _) _))

private theorem give_full {n p : ℕ} (hn : 1 ≤ n) (d : ℕ → ℕ) {j : ℕ} (hj : j < n) :
    give n p d (n*p + ∑ i ∈ range n, d i) j = p + d j := by
  have hs : ∑ i ∈ range (j+1), d i ≤ ∑ i ∈ range n, d i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun _ _ _ => Nat.zero_le _)
  rw [sum_range_succ] at hs
  unfold give
  rw [min_eq_right (by omega : n*p ≤ n*p + ∑ i ∈ range n, d i)]
  have he : rounds n (n*p) j = p := by simp [rounds, Nat.mul_div_cancel_left _ hn]
  rw [he]
  unfold bins
  omega

private theorem layer_size (y : ℕ → ℕ) (n v : ℕ) :
    (∑ j ∈ range n, initial y j v) + extra y n v = ∑ i ∈ range v, y i := by
  unfold initial extra
  rw [sum_comm, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [units]; omega

private theorem layer_bound (y : ℕ → ℕ) (j v : ℕ) :
    initial y j v ≤ v := by
  unfold initial
  refine le_trans (sum_le_sum (g := fun _ => 1) (fun i _ => ?_)) ?_
  · split <;> omega
  · simp

private theorem layer_longest (y : ℕ → ℕ) (j v : ℕ) :
    initial y j v ≤ initial y 0 v := by
  unfold initial
  refine sum_le_sum fun i _ => ?_
  split_ifs <;> omega

private theorem capacity {n m B : ℕ} (y : ℕ → ℕ) (hB : B ≤ m)
    (ht : ∑ i ∈ range B, y i = n*m) :
    extra y n B = n * (m-initial y 0 B) +
      ∑ j ∈ range n, (initial y 0 B - initial y j B) := by
  have ha := layer_size y n B
  rw [ht] at ha
  have hb : (∑ j ∈ range n, (initial y 0 B - initial y j B)) +
      (∑ j ∈ range n, initial y j B) = n*initial y 0 B := by
    rw [← sum_add_distrib]
    simp [fun j => Nat.sub_add_cancel (layer_longest y j B)]
  have he := (layer_bound y 0 B).trans hB
  have hs : n * (m-initial y 0 B) + n*initial y 0 B = n*m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel he]
  omega

private def height (y : ℕ → ℕ) (n m B j v : ℕ) : ℕ :=
  initial y j v + give n (m-initial y 0 B) (fun l => initial y 0 B - initial y l B)
    (extra y n v) j

private theorem extra_mono (y : ℕ → ℕ) (n : ℕ) {u v : ℕ} (h : u ≤ v) :
    extra y n u ≤ extra y n v :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

private theorem height_mono (y : ℕ → ℕ) (n m B j : ℕ) :
    Monotone (height y n m B j) := by
  intro u v huv
  exact Nat.add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono huv)
    (fun _ _ _ => Nat.zero_le _)) (give_mono _ _ _ _ (extra_mono y n huv))

private theorem height_sum {n m B : ℕ} (y : ℕ → ℕ) (hn : 1 ≤ n) (hB : B ≤ m)
    (ht : ∑ i ∈ range B, y i = n*m) {v : ℕ} (hv : v ≤ B) :
    (∑ j ∈ range n, height y n m B j v) = ∑ i ∈ range v, y i := by
  have he := extra_mono y n hv
  rw [capacity y hB ht] at he
  unfold height
  rw [sum_add_distrib, give_sum hn _ he, layer_size]

private theorem height_full {n m B : ℕ} (y : ℕ → ℕ) (hn : 1 ≤ n) (hB : B ≤ m)
    (ht : ∑ i ∈ range B, y i = n*m) {j : ℕ} (hj : j < n) :
    height y n m B j B = m := by
  unfold height
  rw [capacity y hB ht, give_full hn _ hj]
  have := layer_longest y j B
  have := layer_bound y 0 B
  omega

private theorem layer_flat {K j n v : ℕ} (y : ℕ → ℕ)
    (hy : ∀ i < K, y (i+1) ≤ y i) (hj : j < n) (hv : v ≤ K) (h : y v ≤ j) :
    initial y j v = initial y j (K+1) ∧ extra y n v = extra y n (K+1) := by
  have ha : ∀ w, v ≤ w → w ≤ K → y w ≤ j := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => exact fun _ => h
    | succ w _ ih =>
      intro hw
      exact (hy w hw).trans (ih (by omega))
  constructor
  · refine sum_subset (range_mono (by omega)) fun w hw he => ?_
    have := ha w (by simpa using he) (by have := mem_range.mp hw; omega)
    simp [not_lt.mpr this]
  · refine sum_subset (range_mono (by omega)) fun w hw he => ?_
    have := ha w (by simpa using he) (by have := mem_range.mp hw; omega)
    omega

private theorem layer_before {K m n j v : ℕ} (y : ℕ → ℕ)
    (hn : 1 ≤ n) (hB : K+1 ≤ m)
    (ht : ∑ i ∈ range (K+1), y i = n*m) (hy : ∀ i < K, y (i+1) ≤ y i)
    (hj : j < n) (hv : v ≤ K) (h : height y n m (K+1) j v < m) :
    initial y j v = v ∧ initial y j (v+1) = v+1 := by
  have h0 : j < y v := by
    by_contra! hlow
    obtain ⟨h₁,h₂⟩ := layer_flat y hy hj hv hlow
    have hu := height_full y hn hB ht hj
    unfold height at h hu
    rw [h₁, h₂] at h
    omega
  have hq : ∀ w ≤ v, j < y w := by
    intro w hw
    have hvw : ∀ z, w ≤ z → z ≤ K → y z ≤ y w := by
      intro z hwz
      induction z, hwz using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ z _ ih =>
        intro hz
        exact (hy z hz).trans (ih (by omega))
    exact h0.trans_le (hvw v hw hv)
  have he : initial y j v = v := by
    unfold initial
    calc
      _ = ∑ _ ∈ range v, (1 : ℕ) := by
        exact sum_congr rfl fun w hw => if_pos (hq w (mem_range.mp hw).le)
      _ = _ := by simp
  refine ⟨he, ?_⟩
  unfold initial at he ⊢
  rw [sum_range_succ, he, if_pos h0]

private theorem pick_cells {K n m : ℕ} (y : ℕ → ℕ) (hn : 1 ≤ n) (hB : K+1 ≤ m)
    (ht : ∑ i ∈ range (K+1), y i = n*m) :
    ∃ a : Fin n → Fin m → ℕ, ∀ j i,
      a j i ≤ K ∧ (∀ v, a j i < v ↔ i.val < height y n m (K+1) j.val v) := by
  have hex : ∀ j : Fin n, ∀ i : Fin m,
      ∃ v, i.val < height y n m (K+1) j.val (v+1) := by
    intro j i
    exact ⟨K, by rw [height_full y hn hB ht j.isLt]; exact i.isLt⟩
  let a := fun j i => Nat.find (hex j i)
  refine ⟨a, fun j i => ?_⟩
  have hi : i.val < height y n m (K+1) j.val (a j i+1) := Nat.find_spec (hex j i)
  have hlo : height y n m (K+1) j.val 0 = 0 := by
    simp [height, initial, extra, give, rounds, bins]
  have hk : a j i ≤ K := Nat.find_min' (hex j i)
    (by rw [height_full y hn hB ht j.isLt]; exact i.isLt)
  refine ⟨hk, fun v => ⟨fun h => hi.trans_le (height_mono y n m _ _ h), fun h => ?_⟩⟩
  cases v with
  | zero => omega
  | succ v => exact Nat.lt_succ_of_le (Nat.find_min' (hex j i) h)

private theorem cell_steps {K n m : ℕ} (y : ℕ → ℕ) (hn : 1 ≤ n) (hB : K+1 ≤ m)
    (ht : ∑ i ∈ range (K+1), y i = n*m) (hy : ∀ i < K, y (i+1) ≤ y i)
    (a : Fin n → Fin m → ℕ)
    (ha : ∀ j i, a j i ≤ K ∧ (∀ v, a j i < v ↔ i.val < height y n m (K+1) j.val v)) :
    ∀ j i k, i ≤ k → a j i ≤ a j k ∧ a j k + i.val ≤ a j i + k.val := by
  intro j i k hik
  have hm : a j i ≤ a j k := by
    by_contra! h
    have hu := ((ha j k).2 _).mp h
    exact (lt_irrefl _) (((ha j i).2 _).mpr (lt_of_le_of_lt hik hu))
  refine ⟨hm, ?_⟩
  rcases hm.eq_or_lt with he|he
  · have hh : i.val ≤ k.val := hik
    omega
  have hp := ((ha j i).2 (a j i + 1)).mp (by omega)
  have hq : height y n m (K+1) j.val (a j k) ≤ k.val :=
    le_of_not_gt fun h => lt_irrefl _ (((ha j k).2 _).mpr h)
  have hd := (layer_before y hn hB ht hy j.isLt (ha j k).1 (hq.trans_lt k.isLt)).1
  have hl := layer_bound y j.val (a j i + 1)
  have hu := give_mono n (m-initial y 0 (K+1))
    (fun l => initial y 0 (K+1) - initial y l (K+1)) j.val
    (extra_mono y n (show a j i + 1 ≤ a j k from he))
  unfold height at hp hq
  omega

private theorem give_small {n p r : ℕ} (d : ℕ → ℕ) (j k : ℕ) (hr : r ≤ n*p) :
    give n p d r k ≤ give n p d r j + 1 := by
  simp only [give, bins, rounds, Nat.sub_eq_zero_of_le hr, Nat.zero_sub, _root_.min_zero]
  split_ifs <;> omega

private theorem give_large {n p r : ℕ} (hn : 1 ≤ n) (d : ℕ → ℕ) (j : ℕ)
    (hr : n*p ≤ r) : p ≤ give n p d r j := by
  have he : rounds n (n*p) j = p := by simp [rounds, Nat.mul_div_cancel_left _ hn]
  rw [give, min_eq_right hr, he]
  exact Nat.le_add_right _ _

private theorem give_first {n : ℕ} (hn : 1 ≤ n) (p r : ℕ)
    (d : ℕ → ℕ) (hd : d 0 = 0) : give n p d r 0 ≤ p := by
  have he : rounds n (n*p) 0 = p := by simp [rounds, Nat.mul_div_cancel_left _ hn]
  have h := rounds_mono n 0 (min_le_right r (n*p))
  simpa only [give, bins, hd, zero_min, add_zero, he] using h

private theorem height_first_le {n : ℕ} (y : ℕ → ℕ) (hn : 1 ≤ n)
    (m B v : ℕ) : height y n m B 0 v ≤ v + (m-initial y 0 B) := by
  unfold height
  exact Nat.add_le_add (layer_bound y 0 v) (give_first hn _ _ _ (by simp))

private theorem must_fill {K n m : ℕ} (y : ℕ → ℕ) (hn : 1 ≤ n) (hB : K+1 ≤ m)
    (ht : ∑ i ∈ range (K+1), y i = n*m) (hy : ∀ i < K, y (i+1) ≤ y i)
    (a : Fin n → Fin m → ℕ)
    (ha : ∀ j i, a j i ≤ K ∧ (∀ v, a j i < v ↔ i.val < height y n m (K+1) j.val v))
    (j l : Fin n) (k i : Fin m) (hki : k < i) (h : a l i < a j k) :
    a j k + (m - initial y 0 (K+1)) ≤ k.val ∧
    n * (m-initial y 0 (K+1)) ≤ extra y n (a j k) := by
  let p := m-initial y 0 (K+1)
  let d := fun v => initial y 0 (K+1) - initial y v (K+1)
  have he : height y n m (K+1) j.val (a j k) ≤ k.val :=
    le_of_not_gt fun h => lt_irrefl _ (((ha j k).2 _).mpr h)
  have hg := ((ha l i).2 _).mp h
  have h₁ := (layer_before y hn hB ht hy j.isLt (ha j k).1 (he.trans_lt k.isLt)).1
  have h₂ := layer_bound y l.val (a j k)
  have hi : k.val < i.val := hki
  unfold height at he hg
  have hz : n*p ≤ extra y n (a j k) := by
    by_contra! hne
    have hu := give_small d j.val l.val hne.le
    dsimp [d,p] at hu
    omega
  have he₁ := give_large hn d j.val hz
  dsimp [p,d] at he₁
  exact ⟨by omega, hz⟩

private theorem fixed_slope {K n m : ℕ} (y : ℕ → ℕ) (hn : 1 ≤ n) (hB : K+1 ≤ m)
    (ht : ∑ i ∈ range (K+1), y i = n*m) (hy : ∀ i < K, y (i+1) ≤ y i)
    (a : Fin n → Fin m → ℕ)
    (ha : ∀ j i, a j i ≤ K ∧ (∀ v, a j i < v ↔ i.val < height y n m (K+1) j.val v))
    {v : ℕ} (i : Fin m) (hv : v + (m-initial y 0 (K+1)) ≤ i.val)
    (he : n * (m-initial y 0 (K+1)) ≤ extra y n v) :
    a ⟨0, hn⟩ i + (m-initial y 0 (K+1)) = i.val := by
  let z : Fin n := ⟨0, hn⟩
  let w := a z i
  have hw : v ≤ w := by
    by_contra! h
    exact (not_lt_of_ge ((height_first_le y hn m (K+1) v).trans hv)) (((ha z i).2 _).mp h)
  have hl : height y n m (K+1) 0 w ≤ i.val :=
    le_of_not_gt fun h => lt_irrefl _ (((ha z i).2 _).mpr h)
  have hu : i.val < w+1+(m-initial y 0 (K+1)) :=
    (((ha z i).2 (w+1)).mp (Nat.lt_succ_self w)).trans_le
      (height_first_le y hn m (K+1) (w+1))
  have hi := (layer_before y hn hB ht hy hn (ha z i).1 (hl.trans_lt i.isLt)).1
  have hg := give_large hn (fun j => initial y 0 (K+1)-initial y j (K+1)) 0
    (he.trans (extra_mono y n hw))
  change w + (m-initial y 0 (K+1)) = i.val
  change initial y 0 w = w at hi
  unfold height at hl
  omega

private theorem cell_cuts {K n m : ℕ} (y : ℕ → ℕ) (hn : 1 ≤ n) (hB : K+1 ≤ m)
    (ht : ∑ i ∈ range (K+1), y i = n*m) (hy : ∀ i < K, y (i+1) ≤ y i)
    (a : Fin n → Fin m → ℕ)
    (ha : ∀ j i, a j i ≤ K ∧ (∀ v, a j i < v ↔ i.val < height y n m (K+1) j.val v))
    (k : Fin m) :
    (∃ h : ℕ, ∀ i j, (i ≤ k → a j i ≤ h) ∧ (k < i → h ≤ a j i)) ∨
    (∃ j, ∀ i, k ≤ i → a j k + i.val ≤ a j i + k.val) := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j => a j k)
    ⟨(⟨0, hn⟩ : Fin n), mem_univ _⟩
  by_cases h : ∀ i l, k < i → a j k ≤ a l i
  · left
    refine ⟨a j k, fun i l => ⟨fun hk => ?_, h i l⟩⟩
    exact (cell_steps y hn hB ht hy a ha l i k hk).1.trans (hj l (mem_univ _))
  · push Not at h
    obtain ⟨i, l, hi, hl⟩ := h
    obtain ⟨hv, he⟩ := must_fill y hn hB ht hy a ha j l k i hi hl
    right
    refine ⟨⟨0, hn⟩, fun w hw => ?_⟩
    have hu := fixed_slope y hn hB ht hy a ha k hv he
    have hz := fixed_slope y hn hB ht hy a ha w (hv.trans hw) he
    omega

private theorem cell_total {K n m : ℕ} (y : ℕ → ℕ) (hn : 1 ≤ n) (hB : K+1 ≤ m)
    (ht : ∑ i ∈ range (K+1), y i = n*m)
    (a : Fin n → Fin m → ℕ)
    (ha : ∀ j i, a j i ≤ K ∧ (∀ v, a j i < v ↔ i.val < height y n m (K+1) j.val v))
    {v : ℕ} (hv : v ≤ K+1) :
    (∑ i, ∑ j, if a j i < v then 1 else 0) = ∑ w ∈ range v, y w := by
  rw [sum_comm, ← height_sum y hn hB ht hv, ← Fin.sum_univ_eq_sum_range
    (fun j => height y n m (K+1) j v) n]
  refine sum_congr rfl fun j _ => ?_
  have hle : height y n m (K+1) j.val v ≤ m :=
    (height_mono y n m (K+1) j.val hv).trans_eq (height_full y hn hB ht j.isLt)
  calc
    _ = ∑ i : Fin m, if i.val < height y n m (K+1) j.val v then 1 else 0 := by
      exact sum_congr rfl fun i _ => by simp only [(ha j i).2 v]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < height y n m (K+1) j.val v then 1 else 0) m,
        units, min_eq_left hle]

private theorem cell_inventory {K n m : ℕ} (y : ℕ → ℕ) (hn : 1 ≤ n) (hB : K+1 ≤ m)
    (ht : ∑ i ∈ range (K+1), y i = n*m)
    (a : Fin n → Fin m → ℕ)
    (ha : ∀ j i, a j i ≤ K ∧ (∀ v, a j i < v ↔ i.val < height y n m (K+1) j.val v)) :
    (∑ i, ∑ j, ({a j i} : Multiset ℕ)) = countMultiset K y := by
  apply Multiset.ext.mpr
  intro v
  let L : Multiset ℕ →+ ℕ := {
    toFun := Multiset.count v
    map_zero' := by simp
    map_add' := Multiset.count_add v
  }
  have hs : ∀ w, L {w} = if v = w then 1 else 0 := fun w => Multiset.count_singleton v w
  have hr : ∀ w, L (Multiset.replicate (y w) w) = if w = v then y w else 0 :=
    fun w => Multiset.count_replicate v w _
  change L (∑ i, ∑ j, ({a j i} : Multiset ℕ)) = L (countMultiset K y)
  simp only [map_sum, countMultiset, hs, hr, sum_ite_eq', mem_range]
  split
  next hv =>
    have ht₁ := cell_total y hn hB ht a ha hv.le
    have ht₂ := cell_total y hn hB ht a ha (Nat.succ_le_of_lt hv)
    rw [sum_range_succ] at ht₂
    have he : (∑ i, ∑ j, if a j i < v then 1 else 0) +
        (∑ i, ∑ j, if v = a j i then 1 else 0) =
        ∑ i, ∑ j, if a j i < v+1 then 1 else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by split_ifs <;> omega
    rw [ht₁] at he
    exact Nat.add_left_cancel (he.trans ht₂)
  next hv =>
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => if_neg ?_
    have := (ha j i).1
    omega

end ColumnLayout

open ColumnLayout

theorem OMA.solution : OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1.H2 := by
  intro n K m hn hm y hy ht
  obtain ⟨a, ha⟩ := pick_cells y hn hm.le ht
  exact ⟨a, cell_inventory y hn hm.le ht a ha, cell_steps y hn hm.le ht hy a ha,
    cell_cuts y hn hm.le ht hy a ha⟩
