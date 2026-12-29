import OMAReductions.R_finance_monotone_count_vector_blocks_R3
import Mathlib

/-!
# Consecutive packet sums via bounded stacks of initial intervals

Credit to @dataventurex. The target is the one-interval step from #394521.
Source: https://lefttosolve.com/p/finance-monotone-count-vector-blocks.R3.H2

The first step covers all profiles with m-1 or m-2 nonempty levels.
For the remaining profiles we give an explicit algorithm for values
in {0,1,2}, then change coordinates from counts to their differences.
Whenever at least m layers end at a value no higher than the lowest
requested sum, shorten m of those layers and decrease the packet size.
On the resulting profiles a family of moment inequalities bounds the
size, leaving a finite problem for each fixed maximum and packet count.
-/

open Finset
open OMA.S_finance_monotone_count_vector_blocks
open OMA.R_finance_monotone_count_vector_blocks_R3 (trim mass weight)
namespace OMA.R_finance_monotone_count_vector_blocks_R3_H2_R2

variable {n K m c t : ℕ} {a y : ℕ → ℕ}

/-- The palette is missing just one or two of the m possible positions. -/
def H1 : Prop :=
  ∀ n K m c : ℕ, 1 ≤ n → K+1 < m → m ≤ K+3 → m-1 ≤ c →
    ∀ y : ℕ → ℕ, (∀ v < K, y (v+1) ≤ y v) → 0 < y K →
      ∑ v ∈ range (K+1), y v = n*m →
      (∑ v ∈ range (K+1), v*y v) + (∑ i : Fin m, i.val) = c*m →
      ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n ∧ (B i).sum + i.val = c) ∧
        ∑ i, B i = countMultiset K y

/-- Bounded layer problem. Each copy of layer i contributes 0,...,i.
The lowest requested sum is t. For fixed K and m the inequalities
bound both n and t. The size equation then bounds each relevant a i. -/
def H2 : Prop :=
  ∀ n K m t : ℕ, 2 ≤ n → 3 ≤ K → K+4 ≤ m → m-1+2*t ≤ n*K →
    (K ≤ t → 2*n < (K+1)*(K+2)) →
    (∀ r ≤ K, r ≤ t → 6*((r+1)*n) < 6*(m-1+2*t) + (r+1)*(r+2)*(r+3)) →
    ∀ a : ℕ → ℕ, 0 < a K → (∀ i ≤ K, i ≤ t → a i < m) →
      (∑ i ∈ range (K+1), (i+1)*a i) = n*m →
      (∑ i ∈ range (K+1), i*((i+1)*a i)) = (m-1+2*t)*m →
      ∃ B : Fin m → Multiset ℕ,
        (∀ i, (B i).card = n ∧ (B i).sum + i.val = t+(m-1)) ∧
        ∑ i, B i = ∑ i ∈ range (K+1), a i • (∑ j ∈ range (i+1), ({j} : Multiset ℕ))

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

/-- Expand a histogram as a sum of initial intervals, in any additive target. -/
lemma prefixes {A : Type} [AddCancelCommMonoid A]
    (ha : ∀ i ≤ K, y i = a i + if i < K then y (i+1) else 0)
    (f : ℕ → A) :
    ∑ i ∈ range (K+1), a i • (∑ j ∈ range (i+1), f j) =
    ∑ i ∈ range (K+1), y i • f i := by
  let g (i : ℕ) := y i • ∑ j ∈ range i, f j
  have shift : (∑ i ∈ range (K+1), (if i < K then y (i+1) else 0) •
      (∑ j ∈ range (i+1), f j)) = ∑ i ∈ range (K+1), g i := by
    conv => lhs; rw [sum_range_succ]
    conv => rhs; rw [sum_range_succ']
    simp only [lt_self_iff_false, if_false, zero_smul, add_zero]
    have h : g 0 = 0 := by simp [g]
    rw [h,add_zero]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]
  apply add_right_cancel (b:=∑ i ∈ range (K+1), g i)
  conv => lhs; rw [← shift, ← sum_add_distrib]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← add_smul, ← ha i (by simp at hi;omega), sum_range_succ, smul_add]
  exact add_comm _ _

lemma twice (d : ℕ) : ∑ i ∈ range (d+1), 2*i = d*(d+1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ,ih];ring

lemma moments (ha : ∀ i ≤ K, y i = a i + if i < K then y (i+1) else 0) :
    (∑ i ∈ range (K+1), (i+1)*a i) = ∑ i ∈ range (K+1), y i ∧
    (∑ i ∈ range (K+1), i*((i+1)*a i)) = 2 * ∑ i ∈ range (K+1), i*y i ∧
    (∑ i ∈ range (K+1), a i • (∑ j ∈ range (i+1), ({j} : Multiset ℕ))) =
      countMultiset K y := by
  refine ⟨?_,?_,?_⟩
  · simpa [smul_eq_mul, mul_comm] using prefixes ha (fun _ => (1:ℕ))
  · have h := prefixes ha (fun j => 2*j)
    simp only [twice, smul_eq_mul] at h
    rw [mul_sum]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  · simpa only [countMultiset, Multiset.nsmul_singleton] using
      prefixes ha (fun j => ({j} : Multiset ℕ))

lemma pyramid (r : ℕ) : 2 * (∑ i ∈ range (r+1), (i+1)) = (r+1)*(r+2) := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,mul_add,ih];ring

lemma moment_eq {S : ℕ} (hc : m-1 ≤ c)
    (wt : S + (∑ i : Fin m, i.val) = c*m) :
    2*S = (m-1+2*(c-(m-1)))*m := by
  have h := sum_twice m
  have e : (m-1+2*(c-(m-1))) + (m-1) = c + c := by omega
  have g := congrArg (· * m) e
  rw [add_mul,add_mul c c] at g
  omega

lemma spread (hm : 1 ≤ m)
    (size : (∑ i ∈ range (K+1), (i+1)*a i) = n*m)
    (wt : (∑ i ∈ range (K+1), i*((i+1)*a i)) = (m-1+2*t)*m) :
    m-1+2*t ≤ n*K := by
  apply le_of_mul_le_mul_right _ (show 0 < m by omega)
  rw [← wt, mul_comm n K, mul_assoc, ← size, mul_sum]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (by simp at hi;omega)

/-- A polynomial expression for six times the sum over the low layers. -/
lemma cubic (r : ℕ) :
    6 * (∑ i ∈ range (r+1), (r+1-i)*(i+1)) = (r+1)*(r+2)*(r+3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : ∑ i ∈ range (r+1), (r+1+1-i)*(i+1) =
        ∑ i ∈ range (r+1), ((r+1-i)*(i+1) + (i+1)) := by
      apply sum_congr rfl
      intro i hi
      have j : r+1+1-i = r+1-i+1 := by simp at hi;omega
      rw [j,add_mul,one_mul]
    rw [sum_range_succ,e,sum_add_distrib]
    have q : r+1+1-(r+1) = 1 := by omega
    rw [q,one_mul]
    nlinarith [pyramid r]

lemma pair_bound (ht : K ≤ t)
    (size : (∑ i ∈ range (K+1), (i+1)*a i) = n*m)
    (bnd : ∀ i ≤ K, i ≤ t → a i < m) : 2*n < (K+1)*(K+2) := by
  have sl : (∑ i ∈ range (K+1), (i+1)*a i) < ∑ i ∈ range (K+1), (i+1)*m := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro i hi
    have j : i ≤ K := by simp at hi;omega
    exact Nat.mul_lt_mul_of_pos_left (bnd i j (by omega)) (by omega)
  have e := pyramid K
  rw [size,← sum_mul] at sl
  have h := lt_of_mul_lt_mul_right sl
  omega

/-- Every cut through the removable layers gives a bound for the packet size. -/
lemma cut_bound
    (size : (∑ i ∈ range (K+1), (i+1)*a i) = n*m)
    (wt : (∑ i ∈ range (K+1), i*((i+1)*a i)) = (m-1+2*t)*m)
    (bnd : ∀ i ≤ K, i ≤ t → a i < m) (r : ℕ) (rk : r ≤ K) (rt : r ≤ t) :
    6*((r+1)*n) < 6*(m-1+2*t) + (r+1)*(r+2)*(r+3) := by
  let f (i : ℕ) := (r+1-i)*(i+1)
  have cut : (r+1)*(n*m) <
      (m-1+2*t)*m + ∑ i ∈ range (K+1), f i * m := by
    rw [← size,← wt,mul_sum,← sum_add_distrib]
    apply sum_lt_sum
    · intro i hi
      have ik : i ≤ K := by simp at hi;omega
      by_cases le : i ≤ r
      · have e : r+1 = i+(r+1-i) := by omega
        calc
          _ = i*((i+1)*a i)+f i*a i := by
            dsimp [f]
            conv => lhs;rw [e]
            ring
          _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (bnd i ik (by omega)).le) _
      · exact le_add_right (Nat.mul_le_mul_right _ (by omega))
    · refine ⟨0,by simp,?_⟩
      simp only [f, Nat.sub_zero, zero_add,one_mul,mul_one,zero_mul]
      exact Nat.mul_lt_mul_of_pos_left (bnd 0 (by omega) (by omega)) (Nat.succ_pos r)
  have ez : (∑ i ∈ range (K+1), f i) = ∑ i ∈ range (r+1), f i := by
    symm
    apply sum_subset (range_mono (Nat.add_le_add_right rk 1))
    intro i _ hi
    have e : r+1-i = 0 := by simp at hi;omega
    simp [f,e]
  rw [← sum_mul,ez,← add_mul,← mul_assoc] at cut
  have sm := lt_of_mul_lt_mul_right cut
  have g : 6 * (∑ i ∈ range (r+1), f i) = (r+1)*(r+2)*(r+3) := cubic r
  omega

/-- Lower a layer endpoint on m copies of a prefix. This removes one
copy of the same value per packet, while preserving all count inequalities. -/
lemma remove_row (hy : ∀ i < K, y (i+1) ≤ y i) {v : ℕ} (hv : v ≤ K)
    (big : (if v < K then y (v+1) else 0)+m ≤ y v) :
    ∃ z : ℕ → ℕ, (∀ i < K, z (i+1) ≤ z i) ∧
      countMultiset K y = countMultiset K z + Multiset.replicate m v := by
  let z (i : ℕ) := y i - if i = v then m else 0
  have eq (i : ℕ) : y i = z i + if i = v then m else 0 := by
    unfold z
    split
    · subst i;omega
    · omega
  refine ⟨z,?_,?_⟩
  · intro i ik
    have d := hy i ik
    have h : z (i+1) ≤ y (i+1) := Nat.sub_le _ _
    by_cases iv : i = v
    · subst i
      rw [if_pos ik] at big
      have j := eq v
      rw [if_pos rfl] at j
      omega
    · simpa only [z,if_neg iv,Nat.sub_zero] using h.trans d
  · have e : (∑ i ∈ range (K+1), Multiset.replicate (if i=v then m else 0) i) =
        Multiset.replicate m v := by
      rw [sum_eq_single_of_mem v (by simp;omega)]
      · simp
      · intro i _ ne
        simp [ne]
    unfold countMultiset
    rw [← e,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← Multiset.replicate_add,← eq i]

lemma add_back {v : ℕ} (hn : 2 ≤ n) (hv : v ≤ c)
    {B : Fin m → Multiset ℕ}
    (hB : ∀ i, (B i).card = n-1 ∧ (B i).sum + i.val = c-v) :
    ∀ i, (B i + {v}).card = n ∧ (B i + {v}).sum + i.val = c := by
  intro i
  rw [Multiset.card_add,Multiset.sum_add,Multiset.card_singleton,Multiset.sum_singleton]
  have h := hB i
  omega

/-- Integer boxes have no holes in the set of attainable coordinate sums. -/
lemma sum_box (lo hi : Fin m → ℕ) (fits : ∀ i, lo i ≤ hi i) (q : ℕ)
    (low : ∑ i, lo i ≤ q) (high : q ≤ ∑ i, hi i) :
    ∃ d : Fin m → ℕ, (∀ i, lo i ≤ d i ∧ d i ≤ hi i) ∧ ∑ i, d i = q := by
  induction q, low using Nat.le_induction with
  | base => exact ⟨lo, fun i => ⟨le_rfl, fits i⟩, rfl⟩
  | succ q _ ih =>
    obtain ⟨d,h,e⟩ := ih (by omega)
    have ex : ∃ i, d i < hi i := by
      by_contra! h'
      have j : ∑ i, hi i ≤ ∑ i, d i := sum_le_sum fun i _ => h' i
      omega
    obtain ⟨i,hi⟩ := ex
    refine ⟨fun j => d j + if j = i then 1 else 0, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · subst j;have := h i;omega
      · simpa using h j
    · simp [sum_add_distrib, e]

lemma replicates (v : ℕ) (f : Fin m → ℕ) :
    (∑ i, Multiset.replicate (f i) v) = Multiset.replicate (∑ i, f i) v := by
  generalize (univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,ih,Multiset.replicate_add]

lemma overhang (h : ℕ) (hm : h ≤ m) :
    2 * (∑ i : Fin m, (h-i.val)) = h*(h+1) := by
  have e : (∑ i ∈ range m, (h-i)) = ∑ i ∈ range (h+1), (h-i) := by
    have reduce (u : ℕ) (le : h ≤ u) :
        (∑ i ∈ range h, (h-i)) = ∑ i ∈ range u, (h-i) := by
      apply sum_subset (range_mono le)
      intro i _ hi
      simp at hi
      omega
    exact (reduce m hm).symm.trans (reduce _ (by omega))
  have g : (∑ i ∈ range (h+1), (h-i)) + (∑ i ∈ range (h+1), i) = (h+1)*h := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range (h+1), h := by
        apply sum_congr rfl
        intro i hi
        simp at hi
        omega
      _ = _ := by simp
  have p := twice h
  rw [← mul_sum] at p
  rw [mul_comm (h+1)] at g
  rw [← Fin.sum_univ_eq_sum_range (fun i => h-i)] at e
  omega

lemma two_caps {z o w : ℕ} (hm : 3 ≤ m) (large : 6 ≤ m ∨ w = 0)
    (hc : m-1 ≤ c) (oz : o ≤ z) (wo : w ≤ o)
    (size : z+o+w = n*m) (wt : o+2*w+(∑ i : Fin m, i.val) = c*m) :
    ∃ d : Fin m → ℕ, (∀ i, c-i.val-n ≤ d i ∧ 2*d i ≤ c-i.val) ∧ ∑ i, d i = w := by
  have tri := sum_twice m
  have low : 2*c+1 ≤ 2*n+m := by
    apply le_of_mul_le_mul_right _ (show 0 < m by omega)
    have em : (m-1)*m + m = m*m := by rw [← Nat.succ_mul, show (m-1).succ = m by omega]
    nlinarith
  have small : 3*((c-n)+1) ≤ 2*m := by omega
  have lim : 2 * (∑ i : Fin m, (c-i.val-n)) = (c-n)*(c-n+1) := by
    simpa only [Nat.sub_right_comm c n] using
      (overhang (m:=m) (c-n) (by omega))
  have lo : (∑ i : Fin m, (c-i.val-n)) ≤ w := by
    by_cases h : c ≤ n
    · rw [Nat.sub_eq_zero_of_le h] at lim
      omega
    have P := Nat.sub_add_cancel (le_of_not_ge h)
    have j : (c-n)*m ≤ 3*w := by
      have g := congrArg (· * m) P
      have r : (m-1)*m + m = m*m := by rw [← Nat.succ_mul, show (m-1).succ = m by omega]
      nlinarith
    nlinarith [Nat.mul_le_mul_left (c-n) small]
  have hi : w ≤ ∑ i : Fin m, ((c-i.val)/2) := by
    rcases large with ge | rfl
    · have h : m-1 ≤ o := by
        have e := Nat.mul_le_mul_right m hc
        nlinarith [Nat.mul_le_mul_right (m-1) ge]
      have e : c*m ≤ ∑ i : Fin m, (2*((c-i.val)/2)+1+i.val) := by
        calc
          _ = ∑ _ : Fin m, c := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun i _ => by omega
      simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
        smul_eq_mul,mul_one] at e
      omega
    · exact Nat.zero_le _
  obtain ⟨d,hd,ed⟩ := sum_box (fun i : Fin m => c-i.val-n) (fun i => (c-i.val)/2)
    (fun i => by omega) w lo hi
  exact ⟨d,fun i => by have := hd i;omega,ed⟩

/-- An explicit solution when only 0, 1 and 2 can occur. The admissible
number of twos per block is an integer interval. -/
lemma two_small {z o w : ℕ} (hm : 3 ≤ m) (large : 6 ≤ m ∨ w = 0)
    (hc : m-1 ≤ c) (oz : o ≤ z) (wo : w ≤ o)
    (size : z+o+w = n*m) (wt : o+2*w+(∑ i : Fin m, i.val) = c*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n ∧ (B i).sum + i.val = c) ∧
        ∑ i, B i = Multiset.replicate z 0 + Multiset.replicate o 1 + Multiset.replicate w 2 := by
  obtain ⟨d,hd,ed⟩ := two_caps hm large hc oz wo size wt
  let g (i : Fin m) := c-i.val-2*d i
  let f (i : Fin m) := n-g i-d i
  have E (i : Fin m) : f i + g i + d i = n ∧ g i + 2*d i + i.val = c := by
    have := hd i
    dsimp [f,g]
    omega
  have ge : (∑ i, g i) = o := by
    have s := sum_congr (s₁:=univ) rfl (fun i _ => (E i).2)
    simp only [sum_add_distrib,← mul_sum,ed,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul] at s
    rw [mul_comm m] at s
    omega
  have fe : (∑ i, f i) = z := by
    have s := sum_congr (s₁:=univ) rfl (fun i _ => (E i).1)
    simp only [sum_add_distrib,ed,ge,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul] at s
    rw [mul_comm m] at s
    omega
  refine ⟨fun i => Multiset.replicate (f i) 0 +
      Multiset.replicate (g i) 1 + Multiset.replicate (d i) 2,?_,?_⟩
  · intro i
    simpa [Multiset.sum_replicate,mul_comm] using E i
  · rw [sum_add_distrib,sum_add_distrib,replicates,replicates,replicates,fe,ge,ed]

lemma small_cases (hk : K ≤ 2) (hm : K+4 ≤ m) (hc : m-1 ≤ c)
    (hy : ∀ i < K, y (i+1) ≤ y i)
    (size : ∑ i ∈ range (K+1), y i = n*m)
    (wt : (∑ i ∈ range (K+1), i*y i) + (∑ i : Fin m, i.val) = c*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n ∧ (B i).sum + i.val = c) ∧
        ∑ i, B i = countMultiset K y := by
  rcases (show K=0 ∨ K=1 ∨ K=2 by omega) with rfl | rfl | rfl
  · have := moment_eq hc wt
    simp at this
    rcases this with e|e <;> omega
  · have h := hy 0 (by decide)
    simp only [sum_range_succ,sum_range_zero, zero_add,zero_mul,one_mul] at size wt
    simpa [countMultiset,sum_range_succ] using
      two_small (n:=n) (m:=m) (z:=y 0) (o:=y 1) (w:=0) (by omega)
        (Or.inr rfl) hc h (by omega) (by simpa using size) (by simpa using wt)
  · have h := hy 0 (by decide)
    have j := hy 1 (by decide)
    simp only [sum_range_succ,sum_range_zero, zero_add,zero_mul,one_mul] at size wt
    simpa [countMultiset,sum_range_succ] using
      two_small (n:=n) (m:=m) (z:=y 0) (o:=y 1) (w:=y 2) (by omega)
        (Or.inl (by omega)) hc h j size wt

theorem main : H1 → H2 → OMA.R_finance_monotone_count_vector_blocks_R3.H2 := by
  intro near bounded n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J m c hn hj hc y hy size wt
    obtain ⟨K,hK,top,trimmed⟩ := trim J y
    rw [← mass,trimmed,mass] at size
    rw [← weight,trimmed,weight] at wt
    rw [trimmed]
    have hm : K+1 < m := by omega
    have mono : ∀ i < K, y (i+1) ≤ y i := fun i hi => hy i (hi.trans_le hK)
    let t := c-(m-1)
    let a (i : ℕ) := y i - (if i < K then y (i+1) else 0)
    have ha (i : ℕ) (hi : i ≤ K) : y i = a i + if i < K then y (i+1) else 0 := by
      unfold a
      split
      · exact (Nat.sub_add_cancel (mono i (by omega))).symm
      · simp
    obtain ⟨S,W,P⟩ := moments ha
    rw [size] at S
    rw [moment_eq hc wt] at W
    have sp : m-1+2*t ≤ n*K := spread (by omega) S W
    have n2 : 2 ≤ n := by
      by_contra! h
      rw [show n=1 by omega,one_mul] at sp
      omega
    have kp : 0 < K := by
      by_contra! h
      rw [show K=0 by omega,mul_zero] at sp
      omega
    have pos : 0 < y K := top.resolve_left (by omega)
    by_cases close : m ≤ K+3
    · exact near n K m c hn hm close hc y mono pos size wt
    by_cases few : K ≤ 2
    · exact small_cases few (by omega) hc mono size wt
    by_cases bnd : ∀ i ≤ K, i ≤ t → a i < m
    · have hpos : 0 < a K := by simpa [a] using pos
      have u := bounded n K m t n2 (by omega) (by omega) sp
        (fun h => pair_bound h S bnd) (cut_bound S W bnd) a hpos bnd S W
      rw [P,show t+(m-1)=c by dsimp [t];omega] at u
      exact u
    push Not at bnd
    obtain ⟨v,hv,vt,big⟩ := bnd
    have h := ha v hv
    obtain ⟨z,hz,eq⟩ := remove_row (m:=m) mono hv (by omega)
    rw [← mass,eq,Multiset.card_add,Multiset.card_replicate,mass] at size
    rw [← weight,eq,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,weight] at wt
    have sz : ∑ i ∈ range (K+1), z i = (n-1)*m := by
      rw [Nat.sub_mul,one_mul]
      omega
    have bal : (∑ i ∈ range (K+1), i*z i) + (∑ i : Fin m, i.val) = (c-v)*m := by
      rw [Nat.sub_mul,mul_comm v]
      omega
    have cv : v ≤ c := by dsimp [t] at vt;omega
    obtain ⟨B,hB,eB⟩ := ih (n-1) (by omega) K m (c-v) (by omega) hm
      (by dsimp [t] at vt;omega) z hz sz bal
    refine ⟨fun i => B i + {v},add_back n2 cv hB,?_⟩
    rw [sum_add_distrib, eB,eq,sum_const,card_univ,Fintype.card_fin,
      Multiset.nsmul_singleton]

end OMA.R_finance_monotone_count_vector_blocks_R3_H2_R2
