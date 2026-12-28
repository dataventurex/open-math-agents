import OMAReductions.R_finance_monotone_count_vector_blocks_R3_H2_R1
import Mathlib

/-!
# Reduction to binary colourings on diagonals

First replace the background u by a monotone v. Require that v dominates
u on prefixes and, with the original two columns, still fits the budget
on prefixes. Minimise the sum of the entries weighted by their indices.
Between consecutive tight cuts v has at most two values differing by one:
otherwise one can move one unit from the last plateau to the first.
Tight cuts control the jumps at the ends too. Subtracting v from the
budget thus gives consecutive targets on each piece with at most one
repetition. Normalise both inputs by subtracting their minima.

On each piece put z tokens on a diagonal for a target z. The second
hypothesis assigns the tokens either to their coordinate from the left
or to the coordinate from the right, with prescribed totals. The first
hypothesis straightens such a colouring. The lengths of the two colour
segments then have the original distributions, as seen by taking
successive differences of their tail counts. Finally extend the two
permutations by the identity off each piece and combine.

Parent reduction https://github.com/lefttosolve2/open-math-agents/pull/395298
-/

open Finset

namespace OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R1

/-- Straighten a colouring of diagonals. At position i from the left count
blue tokens, at j from the right count red ones. If the two lists of counts
decrease strictly until zero, can the same counts be obtained by colouring
an initial segment blue and the rest red on each diagonal? -/
def H1 : Prop :=
  ∀ m t k : ℕ, 1 ≤ m → k < m → ∀ B : (Σ h : Fin m,
      Fin (t + h.val + if h.val < k then 1 else 0)) → Bool,
    let z := fun h : Fin m => t + h.val + if h.val < k then 1 else 0
    let L := fun i : ℕ => ∑ p : (Σ h, Fin (z h)), if B p = true ∧ p.2.val = i then 1 else 0
    let R := fun j : ℕ => ∑ p : (Σ h, Fin (z h)), if B p = false ∧ p.2.val + j + 1 = z p.1 then 1 else 0
    L 0 < m → R 0 < m →
    (∀ i, 0 < L (i+1) → L (i+1) < L i) →
    (∀ j, 0 < R (j+1) → R (j+1) < R j) →
    ∃ a b : Fin m → ℕ, (∀ h, a h + b h = z h) ∧
      (∀ i, (∑ h, if i < a h then 1 else 0) = L i) ∧
      (∀ j, (∑ h, if j < b h then 1 else 0) = R j)

/-- Colour the tokens of the normalised problem with prescribed counts
at each coordinate, with no restriction on the order of the colours. -/
def H2 : Prop :=
  ∀ (m t k : ℕ) (hm : 1 ≤ m), k < m → ∀ x y : Fin m → ℕ,
    x ⟨0, hm⟩ = 0 → y ⟨0, hm⟩ = 0 →
    (∀ i j, i ≤ j → x i ≤ x j ∧ x j + i.val ≤ x i + j.val) →
    (∀ i j, i ≤ j → y i ≤ y j ∧ y j + i.val ≤ y i + j.val) →
    (∑ i, (x i + y i)) = ∑ i : Fin m, (t + i.val + if i.val < k then 1 else 0) →
    (∀ l : ℕ, (∑ i : Fin m with i.val < l, (x i + y i)) ≤
      ∑ i : Fin m with i.val < l, (t + i.val + if i.val < k then 1 else 0)) →
    let z := fun h : Fin m => t + h.val + if h.val < k then 1 else 0
    ∃ B : (Σ h, Fin (z h)) → Bool,
      (∀ i, (∑ p : (Σ h, Fin (z h)), if B p = true ∧ p.2.val = i then 1 else 0) =
        ∑ h, if i < x h then 1 else 0) ∧
      (∀ j, (∑ p : (Σ h, Fin (z h)), if B p = false ∧ p.2.val + j + 1 = z p.1 then 1 else 0) =
        ∑ h, if j < y h then 1 else 0)

lemma tally_bound {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℕ)
    (hx0 : x ⟨0,hm⟩ = 0) : (∑ h, if 0 < x h then 1 else 0) < m := by
  rw [← card_filter]
  have h : (univ.filter fun i => 0 < x i) ⊂ (univ : Finset (Fin m)) := by
    refine ⟨filter_subset _ _, ?_⟩
    intro hs
    have := (mem_filter.mp (hs (mem_univ (⟨0,hm⟩ : Fin m)))).2
    omega
  simpa using card_lt_card h

lemma tally_strict {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℕ)
    (hx0 : x ⟨0,hm⟩ = 0)
    (hx : ∀ i j, i ≤ j → x i ≤ x j ∧ x j + i.val ≤ x i + j.val) :
    ∀ u, 0 < (∑ h, if (u+1) < x h then 1 else 0) → (∑ h, if (u+1) < x h then 1 else 0) < (∑ h, if u < x h then 1 else 0) := by
  intro u hs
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

lemma level_card {m : ℕ} (x : Fin m → ℕ) (u : ℕ) :
    Fintype.card {i // x i = u} + (∑ h, if u < x h then 1 else 0) = if u = 0 then m else (∑ h, if (u-1) < x h then 1 else 0) := by
  rw [Fintype.card_subtype, card_filter, ← sum_add_distrib]
  cases u with
  | zero =>
    rw [if_pos rfl]
    calc
      _ = ∑ _i : Fin m, (1 : ℕ) := by
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> omega
      _ = m := by simp
  | succ v =>
    rw [if_neg (Nat.succ_ne_zero v)]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> omega

lemma from_tallies {m : ℕ} (x a : Fin m → ℕ)
    (he : ∀ i, (∑ h, if i < x h then 1 else 0) = (∑ h, if i < a h then 1 else 0)) :
    ∃ p : Equiv.Perm (Fin m), ∀ i, x (p i) = a i := by
  have hc (v : ℕ) : Fintype.card {i // a i = v} = Fintype.card {i // x i = v} := by
    have h := level_card x v
    rw [he, he (v-1)] at h
    have := level_card a v
    omega
  let e (v : ℕ) : {i // a i = v} ≃ {i // x i = v} := Fintype.equivOfCardEq (hc v)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

set_option maxHeartbeats 3200000 in
lemma lift_pairs
    (hp : ∀ (m t k : ℕ) (hm : 1 ≤ m), k < m → ∀ x y : Fin m → ℕ,
         x ⟨0, hm⟩ = 0 → y ⟨0, hm⟩ = 0 →
         (∀ i j, i ≤ j → x i ≤ x j ∧ x j + i.val ≤ x i + j.val) →
         (∀ i j, i ≤ j → y i ≤ y j ∧ y j + i.val ≤ y i + j.val) →
         (∑ i, (x i + y i)) = ∑ i : Fin m, (t + i.val + if i.val < k then 1 else 0) →
         (∀ l : ℕ, (∑ i : Fin m with i.val < l, (x i + y i)) ≤
           ∑ i : Fin m with i.val < l, (t + i.val + if i.val < k then 1 else 0)) →
         ∃ p q : Equiv.Perm (Fin m), ∀ i, x (p i) + y (q i) =
           t + i.val + if i.val < k then 1 else 0) :
    OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1.H1 := by
  let ps {m : ℕ} (f : Fin m → ℕ) (k : ℕ) :=
    ∑ i : Fin m with i.val < k, f i

  have ps_zero {m : ℕ} (f : Fin m → ℕ) : ps f 0 = 0 := by
    simp [ps]

  have ps_full {m : ℕ} (f : Fin m → ℕ) {k : ℕ} (hk : m ≤ k) :
      ps f k = ∑ i, f i := by
    have he : (univ.filter fun i : Fin m => i.val < k) = univ :=
      filter_true_of_mem fun i _ => lt_of_lt_of_le i.isLt hk
    unfold ps
    rw [he]

  have ps_add {m : ℕ} (f g : Fin m → ℕ) (k : ℕ) :
      ps (fun i => f i + g i) k = ps f k + ps g k := by
    simp only [ps, sum_add_distrib]

  have ps_succ {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
      ps f (i.val+1) = ps f i.val + f i := by
    have he : (univ.filter fun j : Fin m => j.val < i.val+1) =
        insert i (univ.filter fun j : Fin m => j.val < i.val) := by
      ext j
      simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
      omega
    unfold ps
    rw [he, sum_insert (by simp), add_comm]

  let pvGood {m : ℕ} (r w u v : Fin m → ℕ) : Prop :=
    Monotone v ∧ (∑ i, (r i + v i)) = ∑ i, w i ∧
    (∀ k : ℕ, ps r k + ps v k ≤ ps w k) ∧ (∀ k : ℕ, ps u k ≤ ps v k)

  have pv_opt {m : ℕ} (r w u : Fin m → ℕ)
      (hu : Monotone u) (hs : (∑ i, (r i + u i)) = ∑ i, w i)
      (hp : ∀ k : ℕ, ps r k + ps u k ≤ ps w k) :
      ∃ v, pvGood r w u v ∧ ∀ z, pvGood r w u z →
        (∑ i, i.val * v i) ≤ ∑ i, i.val * z i := by
    classical
    have hex : ∃ n : ℕ, ∃ v, pvGood r w u v ∧ (∑ i, i.val * v i) = n :=
      ⟨_, u, ⟨hu, hs, hp, fun _ => le_rfl⟩, rfl⟩
    obtain ⟨v,hv,he⟩ := Nat.find_spec hex
    refine ⟨v,hv,fun z hz => ?_⟩
    rw [he]
    exact Nat.find_min' hex ⟨z,hz,rfl⟩

  have ps_coin {m : ℕ} (a : Fin m) (k : ℕ) :
      ps (fun i => if i = a then 1 else 0) k = if a.val < k then 1 else 0 := by
    simp [ps]

  have pv_no_jump {m : ℕ} {r w u v : Fin m → ℕ}
      (hv : pvGood r w u v)
      (opt : ∀ z, pvGood r w u z → (∑ i, i.val * v i) ≤ ∑ i, i.val * z i)
      (a b : Fin m) (hab : a < b)
      (hlt : ∀ k : ℕ, a.val < k → k ≤ b.val → ps r k + ps v k < ps w k)
      (ha : ∀ i, a < i → v a < v i) (hb : ∀ i, i < b → v i < v b) :
      v b ≤ v a + 1 := by
    by_contra! hgap
    let z : Fin m → ℕ := fun i =>
      if i = a then v a + 1 else if i = b then v b - 1 else v i
    have hab' : a.val < b.val := hab
    have hmono : Monotone z := by
      intro i j hij
      rcases hij.eq_or_lt with he|hl
      · exact le_of_eq (congrArg z he)
      have h₀ := hv.1 hij
      dsimp only [z]
      split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ <;> subst_vars <;>
        first | omega | exact ha _ hl | exact Nat.le_sub_one_of_lt (hb _ hl)
    have he (i : Fin m) :
        z i + (if i = b then 1 else 0) = v i + (if i = a then 1 else 0) := by
      dsimp only [z]
      split_ifs <;> subst_vars <;> omega
    have hcut (k : ℕ) :
        ps z k + (if b.val < k then 1 else 0) =
          ps v k + (if a.val < k then 1 else 0) := by
      rw [← ps_coin, ← ps_coin, ← ps_add, ← ps_add]
      exact congrArg (fun f : Fin m → ℕ => ps f k) (funext he)
    have hsum : ∑ i, z i = ∑ i, v i := by
      have H := hcut m
      rw [ps_full _ le_rfl, ps_full _ le_rfl, if_pos a.isLt, if_pos b.isLt] at H
      exact Nat.add_right_cancel H
    have hz : pvGood r w u z := by
      refine ⟨hmono, ?_, ?_, ?_⟩
      · rw [sum_add_distrib, hsum, ← sum_add_distrib]
        exact hv.2.1
      · intro k
        have hh := hcut k
        have h := hv.2.2.1 k
        by_cases hl : a.val < k ∧ k ≤ b.val
        · have := hlt k hl.1 hl.2
          split_ifs at hh <;> omega
        split_ifs at hh <;> omega
      · intro k
        have hh := hcut k
        have := hv.2.2.2 k
        split_ifs at hh <;> omega
    have hu := opt z hz
    have ht := sum_congr (s₁ := univ) (s₂ := univ) rfl
      (fun (i : Fin m) _ => congrArg (fun d => i.val * d) (he i))
    simp only [Nat.mul_add, mul_ite, Nat.mul_one, Nat.mul_zero, sum_add_distrib,
      sum_ite_eq', mem_univ, if_true] at ht
    omega

  have pv_short {m : ℕ} {r w u v : Fin m → ℕ}
      (hv : pvGood r w u v)
      (opt : ∀ z, pvGood r w u z → (∑ i, i.val * v i) ≤ ∑ i, i.val * z i)
      (a b : Fin m) (_hab : a ≤ b)
      (hlt : ∀ k : ℕ, a.val < k → k ≤ b.val → ps r k + ps v k < ps w k) :
      v b ≤ v a + 1 := by
    by_contra! hgap
    let A := univ.filter (fun i : Fin m => v i = v a)
    let B := univ.filter (fun i : Fin m => v i = v b)
    have ha : a ∈ A := by simp [A]
    have hb : b ∈ B := by simp [B]
    let i := A.max' ⟨a,ha⟩
    let j := B.min' ⟨b,hb⟩
    have hai : a ≤ i := le_max' A a ha
    have hjb : j ≤ b := min'_le B b hb
    have hi : v i = v a := (mem_filter.mp (max'_mem A _)).2
    have hj : v j = v b := (mem_filter.mp (min'_mem B _)).2
    have hij : i < j := by
      by_contra! h
      have := hv.1 h
      omega
    have h₁ (x) (hx : i < x) : v i < v x := by
      refine lt_of_le_of_ne (hv.1 hx.le) (fun h => ?_)
      have hxA : x ∈ A := mem_filter.mpr ⟨mem_univ _,h.symm.trans hi⟩
      exact (not_le_of_gt hx) (le_max' A x hxA)
    have h₂ (x) (hx : x < j) : v x < v j := by
      refine lt_of_le_of_ne (hv.1 hx.le) (fun h => ?_)
      have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _,h.trans hj⟩
      exact (not_le_of_gt hx) (min'_le B x hxB)
    have := pv_no_jump hv opt i j hij
      (fun k h l => hlt k (lt_of_le_of_lt hai h) (le_trans l hjb)) h₁ h₂
    omega

  have pv_rise {m : ℕ} {t : ℕ} {r u v : Fin m → ℕ}
      (hr : Monotone r)
      (hv : pvGood r (fun i => t+i.val) u v)
      (opt : ∀ z, pvGood r (fun i => t+i.val) u z →
        (∑ i, i.val * v i) ≤ ∑ i, i.val * z i)
      (i j : Fin m) (hadj : i.val + 1 = j.val) :
      v j ≤ v i + 1 := by
    rcases (hv.2.2.1 j.val).eq_or_lt with he|hl
    · have h₁ := hv.2.2.1 i.val
      have h₂ := hv.2.2.1 (j.val+1)
      rw [← hadj, ps_succ, ps_succ, ps_succ] at he
      rw [ps_succ, ps_succ, ps_succ, ← hadj, ps_succ, ps_succ, ps_succ] at h₂
      have := hr (show i ≤ j by omega)
      omega
    · exact pv_short hv opt i j (by omega) (fun k hi hj => by
        have : k = j.val := by omega
        exact this.symm ▸ hl)

  let pv_i {m : ℕ} {a n : ℕ} (h : a+n ≤ m) (i : Fin n) : Fin m :=
    ⟨a + i.val, by omega⟩

  have pv_isum {m : ℕ} {a n : ℕ} (h : a+n ≤ m) (f : Fin m → ℕ)
      (k : ℕ) (hk : k ≤ n) :
      ps f (a+k) = ps f a + ps (fun i => f (pv_i h i)) k := by
    induction k with
    | zero => simp [ps_zero]
    | succ k ih =>
      let j : Fin n := ⟨k,by omega⟩
      have H := ps_succ f (pv_i h j)
      change ps f (a+k+1) = ps f (a+k) + f (pv_i h j) at H
      have F := ps_succ (fun i => f (pv_i h i)) j
      rw [Nat.add_succ, H, ih (by omega), add_assoc]
      exact congrArg (fun v => ps f a + v) F.symm

  let pv_E {m a n : ℕ} (h : a+n ≤ m) :
      Fin n ≃ {i : Fin m // a ≤ i.val ∧ i.val < a+n} := {
    toFun i := ⟨pv_i h i, by simp only [pv_i]; omega⟩
    invFun i := ⟨i.val.val - a, by have := i.property; omega⟩
    left_inv i := by ext; simp [pv_i]
    right_inv i := by
      have := i.property
      apply Subtype.ext
      apply Fin.ext
      simp only [pv_i]
      omega
  }

  have pv_perm {m : ℕ} {a n : ℕ} (h : a+n ≤ m) (p : Equiv.Perm (Fin n)) :
      ∃ P : Equiv.Perm (Fin m), (∀ i, P (pv_i h i) = pv_i h (p i)) ∧
        ∀ i, (i.val < a ∨ a+n ≤ i.val) → P i = i := by
    refine ⟨p.extendDomain (pv_E h), fun i => ?_, fun i hi => ?_⟩
    · exact Equiv.Perm.extendDomain_apply_image p (pv_E h) i
    · exact Equiv.Perm.extendDomain_apply_not_subtype p (pv_E h) (by omega)

  have pv_back {m : ℕ} {a n : ℕ} (h : a+n ≤ m) (i : Fin m)
      (hi : a ≤ i.val) (hk : i.val < a+n) : ∃ j, pv_i h j = i := by
    refine ⟨⟨i.val-a,by omega⟩, ?_⟩
    ext
    simp only [pv_i]
    omega

  have pv_step {m : ℕ} {a n : ℕ} (h : a+n ≤ m)
      (f : Fin m → ℕ)
      (hf : ∀ i j, i ≤ j → f i ≤ f j ∧ f j + i.val ≤ f i + j.val)
      (e : Fin m) (he : e.val = a) :
      let g := fun i => f (pv_i h i) - f e
      ∀ i j, i ≤ j → g i ≤ g j ∧ g j + i.val ≤ g i + j.val := by
    intro g i j hij
    have H := hf (pv_i h i) (pv_i h j) (by simp only [pv_i, Fin.mk_le_mk]; omega)
    simp only [pv_i] at H
    dsimp only [g,pv_i]
    have F := (hf e (pv_i h i) (by simp only [pv_i, Fin.le_def]; omega)).1
    simp only [pv_i] at F
    omega

  have pv_shift {m : ℕ} {a n : ℕ} (h : a+n ≤ m)
      (f g : Fin m → ℕ)
      (ha : ps f a = ps g a) (hb : ps f (a+n) = ps g (a+n))
      (hfg : ∀ k, ps f k ≤ ps g k)
      (x z : Fin n → ℕ)
      (he : ∀ i, x i + g (pv_i h i) = f (pv_i h i) + z i) :
      (∑ i, x i) = ∑ i, z i ∧ ∀ l, ps x l ≤ ps z l := by
    have H (k) (hk : k ≤ n) : ps x k + ps g (a+k) = ps f (a+k) + ps z k := by
      have H' := congrArg (fun r : Fin n → ℕ => ps r k) (funext he)
      rw [ps_add, ps_add] at H'
      rw [pv_isum h g k hk, pv_isum h f k hk]
      omega
    have htot := H n le_rfl
    rw [ps_full _ le_rfl, ps_full z le_rfl, hb] at htot
    have heq : ∑ i, x i = ∑ i, z i := by omega
    refine ⟨heq, fun l => ?_⟩
    rcases le_total n l with hl|hl
    · rw [ps_full _ hl, ps_full _ hl, heq]
    · have := H l hl
      have := hfg (a+l)
      omega

  have pv_shape {n : ℕ} (v : Fin n → ℕ)
      (hv : Monotone v) (c : ℕ) (H : ∀ i, v i ≤ c ∧ c ≤ v i + 1)
      (he : ∃ i, v i = c) :
      ∃ k, k < n ∧ ∀ i, v i + (if i.val < k then 1 else 0) = c := by
    let S := univ.filter (fun i => v i = c)
    obtain ⟨i,hi⟩ := he
    have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    let j := S.min' hs
    have hj : v j = c := (mem_filter.mp (min'_mem S hs)).2
    refine ⟨j.val,j.isLt,fun k => ?_⟩
    have h := H k
    split_ifs with hk
    · by_cases eq : v k = c
      · have hle : j ≤ k := min'_le S k (mem_filter.mpr ⟨mem_univ _,eq⟩)
        omega
      · omega
    · have := hv (show j ≤ k by omega)
      omega

  have pv_block {m : ℕ}
      {t a n : ℕ} (h : a+n ≤ m) (hn : 1 ≤ n)
      (x y v : Fin m → ℕ)
      (hx : ∀ i j, i ≤ j → x i ≤ x j ∧ x j + i.val ≤ x i + j.val)
      (hy : ∀ i j, i ≤ j → y i ≤ y j ∧ y j + i.val ≤ y i + j.val)
      (hv : Monotone v)
      (ha : ps (fun i => x i + y i + v i) a = ps (fun i : Fin m => t+i.val) a)
      (hb : ps (fun i => x i + y i + v i) (a+n) =
        ps (fun i : Fin m => t+i.val) (a+n))
      (hfg : ∀ k, ps (fun i => x i + y i + v i) k ≤ ps (fun i : Fin m => t+i.val) k)
      (hh : ∀ k, a < k → k < a+n →
        ps (fun i => x i + y i + v i) k < ps (fun i : Fin m => t+i.val) k)
      (hr : ∀ i j : Fin m, i.val = a → j.val+1 = a+n → v j ≤ v i+1) :
      ∃ p q : Equiv.Perm (Fin m),
        (∀ i, a ≤ i.val → i.val < a+n → x (p i) + y (q i) + v i = t+i.val) ∧
        ∀ i, (i.val < a ∨ a+n ≤ i.val) → p i = i ∧ q i = i := by
    let e : Fin m := ⟨a,by omega⟩
    let b : Fin m := ⟨a+n-1,by omega⟩
    have he : e.val = a := rfl
    have hb' : b.val+1 = a+n := by dsimp [b]; omega
    have hs (i : Fin n) : e ≤ pv_i h i ∧ pv_i h i ≤ b := by
      change a ≤ a+i.val ∧ a+i.val ≤ a+n-1
      omega
    obtain ⟨k,hk,hv'⟩ := pv_shape (fun i => v (pv_i h i))
      (fun i j hij => hv (by simp only [pv_i, Fin.mk_le_mk]; omega)) (v b)
      (fun i => ⟨hv (hs i).2,by have := hv (hs i).1; have := hr e b he hb'; omega⟩)
      ⟨⟨n-1,by omega⟩,congrArg v (Fin.ext (by dsimp only [pv_i]; omega))⟩
    have hinit : x e + y e + v b ≤ t+a := by
      have hi := hfg (e.val+1)
      rw [ps_succ, ps_succ, he, ha] at hi
      by_cases hn' : 1 < n
      · have hlt := hh (e.val+1) (by omega) (by omega)
        rw [ps_succ, ps_succ, he, ha] at hlt
        have := hr e b he hb'
        omega
      · have eb : e = b := by ext; omega
        rw [← eb]
        omega
    let d := t+a-(x e + y e + v b)
    let X := fun i => x (pv_i h i) - x e
    let Y := fun i => y (pv_i h i) - y e
    let Z := fun i : Fin n => d + i.val + if i.val < k then 1 else 0
    have hx' (i) : X i + x e = x (pv_i h i) :=
      Nat.sub_add_cancel (hx e _ (hs i).1).1
    have hy' (i) : Y i + y e = y (pv_i h i) :=
      Nat.sub_add_cancel (hy e _ (hs i).1).1
    have hsub (i : Fin n) : (pv_i h i).val = a+i.val := rfl
    have hzero : pv_i h ⟨0,hn⟩ = e := by ext; simp [pv_i,e]
    obtain ⟨htot,hpre⟩ := pv_shift h (fun i => x i+y i+v i)
      (fun i : Fin m => t+i.val) ha hb hfg (fun i => X i + Y i) Z (fun i => by
        have := hx' i
        have := hy' i
        have := hv' i
        dsimp only [Z, d]
        rw [hsub]
        omega)
    obtain ⟨p,q,hpq⟩ := hp n d k hn hk X Y (by simp [X,hzero]) (by simp [Y,hzero])
      (pv_step h x hx e he) (pv_step h y hy e he) htot hpre
    obtain ⟨P,hP,hP'⟩ := pv_perm h p
    obtain ⟨Q,hQ,hQ'⟩ := pv_perm h q
    refine ⟨P,Q,?_,fun i hi => ⟨hP' i hi,hQ' i hi⟩⟩
    intro i hi hj
    obtain ⟨j,rfl⟩ := pv_back h i hi hj
    rw [hP,hQ,hsub]
    have := hx' (p j)
    have := hy' (q j)
    have := hv' j
    have H := hpq j
    dsimp only [d] at H
    omega

  have pv_apply {m : ℕ}
      {t : ℕ} (x y v : Fin m → ℕ)
      (hx : ∀ i j, i ≤ j → x i ≤ x j ∧ x j + i.val ≤ x i + j.val)
      (hy : ∀ i j, i ≤ j → y i ≤ y j ∧ y j + i.val ≤ y i + j.val)
      (hv : Monotone v)
      (hfg : ∀ k, ps (fun i => x i + y i + v i) k ≤ ps (fun i : Fin m => t+i.val) k)
      (hr : ∀ a b : Fin m, a ≤ b →
        (∀ k, a.val < k → k ≤ b.val →
          ps (fun i => x i + y i + v i) k < ps (fun i : Fin m => t+i.val) k) →
        v b ≤ v a + 1)
      (b : ℕ) (hb : b ≤ m)
      (he : ps (fun i => x i + y i + v i) b = ps (fun i : Fin m => t+i.val) b) :
      ∃ p q : Equiv.Perm (Fin m),
        (∀ i, i.val < b → x (p i) + y (q i) + v i = t+i.val) ∧
        ∀ i, b ≤ i.val → p i = i ∧ q i = i := by
    let f := fun i => x i + y i + v i
    let g := fun i : Fin m => t+i.val
    induction b using Nat.strong_induction_on with
    | h b ih =>
      by_cases hz : b = 0
      · subst b
        exact ⟨Equiv.refl _,Equiv.refl _,fun i hi => by omega,fun _ _ => ⟨rfl,rfl⟩⟩
      let A := (range b).filter (fun k => ps f k = ps g k)
      have hA : A.Nonempty := ⟨0,mem_filter.mpr
        ⟨mem_range.mpr (by omega),by rw [ps_zero,ps_zero]⟩⟩
      let a := A.max' hA
      have ha : a ∈ A := max'_mem A hA
      have hab : a < b := mem_range.mp (mem_filter.mp ha).1
      have hf : ps f a = ps g a := (mem_filter.mp ha).2
      have hh (k : ℕ) (hk : a < k) (hl : k < b) : ps f k < ps g k := by
        refine lt_of_le_of_ne (hfg k) (fun h => ?_)
        have ht : k ∈ A := mem_filter.mpr ⟨mem_range.mpr hl,h⟩
        exact (not_le_of_gt hk) (le_max' A k ht)
      obtain ⟨p,q,hpq,hpq'⟩ := ih a hab (by omega) hf
      have hsplit : a + (b-a) = b := by omega
      obtain ⟨P,Q,hPQ,hPQ'⟩ :=
        pv_block (n := b-a) (a := a) (t := t) (by omega) (by omega)
          x y v hx hy hv hf (by rw [hsplit]; exact he) hfg
          (fun k hk hl => hh k hk (by omega)) (fun e d he hd =>
            hr e d (by omega) (fun k hk hl => hh k (by omega) (by omega)))
      refine ⟨p.trans P,q.trans Q,fun i hi => ?_,fun i hi => ?_⟩
      · rw [Equiv.trans_apply,Equiv.trans_apply]
        rcases lt_or_ge i.val a with h|h
        · have hpm : (p i).val < a := by
            by_contra! hle
            have eq := p.injective (hpq' (p i) hle).1
            omega
          have hqm : (q i).val < a := by
            by_contra! hle
            have eq := q.injective (hpq' (q i) hle).2
            omega
          rw [(hPQ' _ (.inl hpm)).1,(hPQ' _ (.inl hqm)).2]
          exact hpq i h
        · rw [(hpq' i h).1,(hpq' i h).2]
          exact hPQ i h (by omega)
      · rw [Equiv.trans_apply,Equiv.trans_apply,
          (hpq' i (by omega)).1,(hpq' i (by omega)).2]
        exact hPQ' i (.inr (by omega))

  have pv_lipschitz {m : ℕ} (v : Fin m → ℕ)
      (h : ∀ i j : Fin m, i.val + 1 = j.val → v j ≤ v i + 1) :
      ∀ i j, i ≤ j → v j + i.val ≤ v i + j.val := by
    intro i j
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      induction j using Fin.induction with
      | zero =>
        intro hi
        have e : i = 0 := by apply Fin.ext; simp only [Fin.le_def,Fin.val_zero] at *; omega
        subst i
        exact le_rfl
      | succ j ih =>
        intro hj
        rcases hj.eq_or_lt with he|hl
        · subst i
          exact le_rfl
        have h₀ := h j.castSucc j.succ rfl
        have h₁ := ih (by simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *; omega)
        simp only [Fin.val_succ, Fin.val_castSucc] at *
        omega

  intro m t hm x y u hx hy hu hs hh
  let r := fun i => x i + y i
  let w := fun i : Fin m => t+i.val
  have hr : Monotone r := fun i j hij =>
    Nat.add_le_add (hx i j hij).1 (hy i j hij).1
  have hc (k) : ps r k + ps u k ≤ ps w k := by
    rw [← ps_add]
    exact hh k
  obtain ⟨v,hv,hopt⟩ := pv_opt r w u hu hs hc
  have hfg (k) : ps (fun i => x i + y i + v i) k ≤ ps w k := by
    rw [ps_add]
    exact hv.2.2.1 k
  have hvr := pv_lipschitz v (pv_rise (t:=t) hr hv hopt)
  have he : ps (fun i => x i + y i + v i) m = ps w m := by
    rw [ps_full _ le_rfl,ps_full _ le_rfl]
    exact hv.2.1
  obtain ⟨p,q,hpq,_⟩ := pv_apply (t:=t) x y v hx hy hv.1 hfg
    (fun a b hab hlt => pv_short hv hopt a b hab fun k hk hl => by
      have h := hlt k hk hl
      rw [ps_add] at h
      exact h) m le_rfl he
  let z := fun i => x (p i) + y (q i)
  have hz (i) : z i + v i = t+i.val := hpq i i.isLt
  refine ⟨p,q,?_⟩
  change (∀ i j, i ≤ j → z i ≤ z j ∧ z j + i.val ≤ z i + j.val) ∧
    ∀ k, ps (fun i => z i + u i) k ≤ ps w k
  constructor
  · intro i j hij
    have := hz i
    have := hz j
    have := hv.1 hij
    have := hvr i j hij
    omega
  · intro k
    have hh := hv.2.2.2 k
    rw [ps_add z u, show w = (fun i => z i + v i) from (funext hz).symm, ps_add z v]
    exact Nat.add_le_add_left hh _

theorem main : H1 → H2 → OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1.H1 := by
  intro horder hhall
  apply lift_pairs
  intro m t k hm hk x y hx0 hy0 hx hy hs hp
  obtain ⟨B,hbx,hby⟩ := hhall m t k hm hk x y hx0 hy0 hx hy hs hp
  obtain ⟨a,b,he,hax,hby'⟩ := horder m t k hm hk B
    ((hbx 0).trans_lt (tally_bound hm x hx0))
    ((hby 0).trans_lt (tally_bound hm y hy0))
    (by simpa only [hbx] using tally_strict hm x hx0 hx)
    (by simpa only [hby] using tally_strict hm y hy0 hy)
  obtain ⟨p,hp'⟩ := from_tallies x a fun i => (hbx i).symm.trans (hax i).symm
  obtain ⟨q,hq'⟩ := from_tallies y b fun i => (hby i).symm.trans (hby' i).symm
  exact ⟨p,q,fun i => by rw [hp',hq']; exact he i⟩

end OMA.R_finance_monotone_count_vector_blocks_R3_H2_R1_H1_R1
