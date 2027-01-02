import OMAReductions.R_finance_monotone_count_vector_blocks_R3

open Finset

namespace OMA.R_finance_monotone_count_vector_blocks_R3_H1_R2

/-- Three cells per row: if a stock that is non-increasing on positive values, plus `b` and `1`,
splits into rows of sum `c`, then so does the stock with `b + 1` and `0` instead. -/
def H1 : Prop :=
  ∀ m c b : ℕ, 0 < m → 0 < b → b + 1 ≤ c → ∀ X : Multiset ℕ,
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → X.count j ≤ X.count i) →
    (∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = 3 ∧ (B i).sum = c) ∧
      ∑ i, B i = X + {b} + {1}) →
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = 3 ∧ (B i).sum = c) ∧
      ∑ i, B i = X + {b + 1} + {0}

/-- The same exchange for at least four cells per row. -/
def H2 : Prop :=
  ∀ n m c b : ℕ, 4 ≤ n → 0 < m → 0 < b → b + 1 ≤ c → ∀ X : Multiset ℕ,
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → X.count j ≤ X.count i) →
    (∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n ∧ (B i).sum = c) ∧
      ∑ i, B i = X + {b} + {1}) →
    ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card = n ∧ (B i).sum = c) ∧
      ∑ i, B i = X + {b + 1} + {0}

namespace Budget
end Budget
namespace Bypass
end Bypass
namespace Data
end Data
namespace EqualRows
end EqualRows
namespace EqualRows.PivotRows.CenterRun
end EqualRows.PivotRows.CenterRun
namespace Front
end Front
namespace HigherCut
end HigherCut
namespace HigherCut.Basic
end HigherCut.Basic
namespace HigherCut.Layers
end HigherCut.Layers
namespace HigherCut.Punctured
end HigherCut.Punctured
namespace HigherCut.Punctured.Maximal
end HigherCut.Punctured.Maximal
namespace HigherCut.Punctured.Peak
end HigherCut.Punctured.Peak
namespace HigherCut.Punctured.Shift
end HigherCut.Punctured.Shift
namespace HigherCut.Punctured.Shift.JumpProof
end HigherCut.Punctured.Shift.JumpProof
namespace HigherCut.Punctured.Sq
end HigherCut.Punctured.Sq
namespace HigherCut.Quad
end HigherCut.Quad
namespace HigherCut.Surplus
end HigherCut.Surplus
namespace HigherCut.Switch
end HigherCut.Switch
namespace HigherCut.Three
end HigherCut.Three
namespace HigherCut.Tri
end HigherCut.Tri
namespace HigherCut.Tri.Entry
end HigherCut.Tri.Entry
namespace HigherCut.Tri.Layers
end HigherCut.Tri.Layers
namespace HigherCut.Tri.Minimum
end HigherCut.Tri.Minimum
namespace HigherCut.Twin
end HigherCut.Twin
namespace HigherCut.Twin.Active
end HigherCut.Twin.Active
namespace HigherCut.Twin.Limit
end HigherCut.Twin.Limit
namespace HigherPressure
end HigherPressure
namespace Instance
end Instance
namespace Jump
end Jump
namespace Layers
end Layers
namespace Limit
end Limit
namespace LowPayments
end LowPayments
namespace Miss
end Miss
namespace Next
end Next
namespace PartialMove
end PartialMove
namespace Passage
end Passage
namespace Pattern
end Pattern
namespace Pivot
end Pivot
namespace PivotRows
end PivotRows
namespace Pressure
end Pressure
namespace Rail
end Rail
namespace Scale
end Scale
namespace Scene
end Scene
namespace Shaded
end Shaded
namespace Shift
end Shift
namespace Stage
end Stage
namespace Stock
end Stock
namespace Stripe
end Stripe
namespace Tie
end Tie
namespace Trail
end Trail
namespace Twin
end Twin
namespace TwoLeft
end TwoLeft
namespace TwoRuns
end TwoRuns
section

open Finset

open Finset

open Finset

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

end Rail

open Finset Rail TwoRuns

open Finset Rail TwoRuns
namespace Stripe
variable {m n h a b K c : ℕ}

private def bag (x : Fin m → ℕ) := ∑ i, ({x i} : Multiset ℕ)

lemma bag_size (x : Fin m → ℕ) : (bag x).card = m := by
  change Multiset.cardHom (∑ i, ({x i} : Multiset ℕ)) = _
  rw [map_sum]
  simp

lemma bag_sum (x : Fin m → ℕ) : (bag x).sum = ∑ i, x i := by
  rw [bag,total]
  simp

end Stripe

open Finset Rail TwoRuns Stripe

open Finset

open Finset

open Finset

open Finset Rail
section

open Finset Stripe
namespace PartialMove
variable {a b c t m n h k s u v l r : ℕ}

lemma arrange {S : Multiset ℕ} (size : S.card = m) : ∃ f : Fin m → ℕ, bag f = S := by
  obtain ⟨B,hB,eB⟩ := Rail.deal m 1 S (by rwa [one_mul])
  let f (i : Fin m) := (B i).sum
  have E (i) : ({f i} : Multiset ℕ) = B i := by
    obtain ⟨u,hu⟩ := Multiset.card_eq_one.mp (hB i)
    simp [f,hu]
  exact ⟨f,by simpa only [bag,E] using eB⟩

end PartialMove

end

section

open Finset Stripe
namespace PartialMove
variable {a b c t m n h k s u v l r p z : ℕ}

lemma binary {X : Multiset ℕ} (xb : ∀ i ∈ X, l ≤ i ∧ i ≤ l+1) :
    ∃ z p, X = Multiset.replicate z l + Multiset.replicate p (l+1) := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @cons i X ih =>
    obtain ⟨z,p,e⟩ := ih (fun j hj => xb j (Multiset.mem_cons_of_mem hj))
    have L := xb i (by simp)
    rcases (by omega : i=l ∨ i=l+1) with rfl|rfl
    · exact ⟨z+1,p,by rw [e,Multiset.replicate_succ,Multiset.cons_add]⟩
    · exact ⟨z,p+1,by rw [e,Multiset.replicate_succ,Multiset.add_cons]⟩

end PartialMove

end

section

open Finset PartialMove

namespace Passage
open Stripe
variable {r m t a b u h j v l s k z p : ℕ} {A B C D E F I : Multiset ℕ}

private def up (l : ℕ) (A : Multiset ℕ) := A.map (l+·)

lemma up_bag (l : ℕ) (f : Fin m → ℕ) :
    up l (bag f) = bag (fun i => l+f i) := by
  change (Multiset.mapAddMonoidHom (l+·)) (bag f) = _
  unfold bag
  rw [map_sum]
  exact sum_congr rfl fun _ _ => by simp

lemma up_sum (l : ℕ) (A : Multiset ℕ) : (up l A).sum = l*A.card+A.sum := by
  obtain ⟨f,ef⟩ := arrange (S:=A) rfl
  rw [← ef, up_bag,bag_sum,bag_sum,bag_size,sum_add_distrib]
  simp [mul_comm]

end Passage

end

section

open Finset PartialMove

namespace Passage
open Stripe
variable {r m t a b u h j v l s k z p c d n w : ℕ} {A B C D E F I : Multiset ℕ}

private def Falls (A : Multiset ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ j → Multiset.count j A ≤ Multiset.count i A

end Passage

end

section

open Finset PartialMove

namespace Passage
open Stripe
variable {q r m t a b u h j v l s k z p c d n w : ℕ} {A B C D E F H I : Multiset ℕ}

variable {i : ℕ} {L J X : Multiset ℕ}

open OMA.S_finance_monotone_count_vector_blocks

lemma input_count (K : ℕ) (y : ℕ → ℕ) (v : ℕ) :
    (countMultiset K y).count v = if v ≤ K then y v else 0 := by
  change Multiset.countAddMonoidHom v (countMultiset K y) = _
  unfold countMultiset
  rw [map_sum]
  change (∑ j ∈ range (K+1), Multiset.count v (Multiset.replicate (y j) j)) = _
  simp only [Multiset.count_replicate]
  rw [sum_ite_eq' (range (K+1)) v]
  simp

lemma input_falls {K : ℕ} {y : ℕ → ℕ} (hy : ∀ v < K, y (v+1) ≤ y v) :
    Falls (countMultiset K y) := by
  intro i j ij
  rw [input_count,input_count]
  by_cases e : j ≤ K
  · rw [if_pos e,if_pos (ij.trans e)]
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hy j e).trans (ih (by omega))
  · rw [if_neg e]
    exact Nat.zero_le _

end Passage

end

open Finset
open OMA.S_finance_monotone_count_vector_blocks

namespace HigherCut
open Finset

private abbrev D (a : ℕ) := (range a).val
private def C (a : ℕ) := (D a).sum

variable {a b k n d q L G t T j v m : ℕ} {S A B : Multiset ℕ}

theorem count_val (U : Finset ℕ) (x : ℕ) :
    U.val.count x = if x ∈ U then 1 else 0 := by
  split
  next h =>
    have le := Multiset.nodup_iff_count_le_one.mp U.nodup x
    have := Multiset.count_pos.mpr (show x ∈ U.val from by simpa using h)
    omega
  next h => exact Multiset.count_eq_zero.mpr (by simpa using h)

@[simp] theorem count_D (k x : ℕ) : (D k).count x = if x < k then 1 else 0 := by
  simp only [D,count_val,mem_range]

theorem D_step (k : ℕ) : D (k+1) = D k + {k} := by
  apply Multiset.ext.mpr
  intro x
  rw [count_D,Multiset.count_add,count_D,Multiset.count_singleton]
  split_ifs <;> omega

theorem C_step (k : ℕ) : C (k+1) = C k + k := by
  rw [C,C,D_step,Multiset.sum_add,Multiset.sum_singleton]

theorem C_twice (k : ℕ) : 2*C k+k=k*k := by
  induction k with
  | zero => simp [C,D]
  | succ k ih => rw [C_step]; nlinarith only [ih]

private def Ordered (A B : Multiset ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ B, x ≤ y

theorem bound_point (h : Ordered A B) (pos : 0 < A.card) :
    ∃ v, v ∈ A ∧ (∀ x ∈ A, x ≤ v) ∧ (∀ x ∈ B, v ≤ x) := by
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero
    (show A ≠ 0 by rintro rfl; simp at pos)
  have non : A.toFinset.Nonempty := ⟨x,Multiset.mem_toFinset.mpr hx⟩
  have top := Multiset.mem_toFinset.mp (max'_mem A.toFinset non)
  exact ⟨_,top,fun _ hy => le_max' _ _ (Multiset.mem_toFinset.mpr hy),h _ top⟩

end HigherCut

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset
namespace HigherCut.Punctured
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A D' E J : Multiset ℕ}

private def Mono (S : Multiset ℕ) : Prop := ∀ i j : ℕ, i ≤ j → S.count j ≤ S.count i

private def Below (S : Multiset ℕ) (q : ℕ) : Prop := ∀ x ∈ S, x < q

private def Full (S : Multiset ℕ) (q : ℕ) : Prop := ∀ x, x ∈ S ↔ x < q

theorem Mono.low (hs : Mono S) (hx : x ∈ S) (le : y ≤ x) : y ∈ S :=
  Multiset.count_pos.mp ((Multiset.count_pos.mpr hx).trans_le (hs _ _ le))

theorem Full.below (hs : Full S q) : Below S q := fun x => (hs x).mp

theorem Below.sub (hs : Below S a) (h : X ≤ S) : Below X a :=
  fun x hx => hs x (Multiset.mem_of_le h hx)

theorem Below.count (hs : Below S a) (le : a ≤ i) : S.count i = 0 :=
  Multiset.count_eq_zero.mpr fun hi => (hs i hi).not_ge le

theorem Mono.full (hs : Mono S) : ∃ q, Full S q := by
  by_cases z : S = 0
  · exact ⟨0,fun x => by simp [z]⟩
  have pos : 0 < S.card := Nat.pos_of_ne_zero (z ∘ Multiset.card_eq_zero.mp)
  obtain ⟨v,hv,mx,_⟩ := bound_point (B := 0) (A := S) (by simp [Ordered]) pos
  exact ⟨v+1, fun x => ⟨fun hx => Nat.lt_succ_of_le (mx x hx),
    fun hx => hs.low hv (Nat.le_of_lt_succ hx)⟩⟩

theorem Full.le (hs : Full S q) : D q ≤ S := by
  apply Multiset.le_iff_count.mpr
  intro x
  rw [count_D]
  split
  · exact Multiset.count_pos.mpr ((hs x).mpr ‹_›)
  · omega

theorem Mono.remove (hs : Mono (D q + S)) (hb : Below S q) : Mono S := by
  intro i j ij
  by_cases h : j < q
  · have old := hs i j ij
    rw [Multiset.count_add,Multiset.count_add,count_D,count_D,if_pos h,
      if_pos (ij.trans_lt h)] at old
    omega
  rw [hb.count (by omega : q ≤ j)]
  omega

theorem Mono.peel (hs : Mono S) (hf : Full S q) :
    ∃ Z, S = D q + Z ∧ Mono Z ∧ Below Z q := by
  obtain ⟨Z,eq⟩ := exists_add_of_le hf.le
  subst S
  have hz := hf.below.sub (Multiset.le_add_left Z (D q))
  exact ⟨Z,rfl,hs.remove hz,hz⟩

theorem dcard (q : ℕ) : (D q).card = q := by simp [D]
theorem dsum (q : ℕ) : (D q).sum = C q := rfl

end HigherCut.Punctured

open Finset

open Finset

open Finset
namespace HigherCut.Punctured
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A D' E J : Multiset ℕ}

private def Flat (X : Multiset ℕ) (b : ℕ) : Prop := ∀ i < b, X.count i = X.count 0

theorem flatD (ab : a ≤ b) : Flat (D b) a := by
  intro i ia
  rw [count_D,count_D,if_pos (ia.trans_le ab),if_pos (by omega : 0 < b)]

theorem Full.pos (hs : Full S b) (hc : 0 < S.card) : 1 ≤ b := by
  by_contra! h
  have e : S=0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
    have := (hs x).mp hx; omega
  simp [e] at hc

theorem Flat.layer (fx : Flat X b) (hx : Mono X) (pos : 0 < X.card) :
    ∃ k Y, b ≤ k ∧ X=D k+Y ∧ Mono Y ∧ Flat Y b ∧ Below Y k ∧ 0 < k := by
  obtain ⟨k,ak⟩ := hx.full
  have kp := ak.pos pos
  have bk : b ≤ k := by
    by_contra! z
    have xx := fx k z
    have := Multiset.count_pos.mpr ((ak 0).mpr kp)
    rw [ak.below.count le_rfl] at xx
    omega
  obtain ⟨Y,eq,hy,by'⟩ := hx.peel ak
  refine ⟨k,Y,bk,eq,hy,?_,by',kp⟩
  intro i ib
  have ei := fx i ib
  rw [eq,Multiset.count_add,Multiset.count_add,flatD bk i ib] at ei
  omega

theorem Flat.induct {pred : Multiset ℕ → Prop} (fx : Flat X b) (hx : Mono X)
    (base : pred 0) (step : ∀ k Y, b ≤ k → Mono Y → Flat Y b → Below Y k →
      0 < k → pred Y → pred (D k + Y)) : pred X := by
  induction X using Multiset.strongInductionOn with
  | _ X ih =>
    by_cases x0 : X=0
    · rwa [x0]
    obtain ⟨k,Y,bk,rfl,hy,fy,by',kp⟩ := fx.layer hx
      (Nat.pos_of_ne_zero (x0 ∘ Multiset.card_eq_zero.mp))
    have lt : Y < D k+Y := by
      refine lt_of_le_of_ne (Multiset.le_add_left _ _) fun eq => ?_
      have := congrArg Multiset.card eq
      rw [Multiset.card_add,dcard] at this
      omega
    exact step k Y bk hy fy by' kp (ih Y lt fy hy)

end HigherCut.Punctured

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset
namespace HigherCut.Punctured
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A D' E J : Multiset ℕ}

private def down (j : ℕ) (S : Multiset ℕ) : Multiset ℕ :=
  (S.filter (fun x => j ≤ x)).map (fun x => x-j)

private def up (j : ℕ) (S : Multiset ℕ) : Multiset ℕ := S.map (fun x => x+j)

theorem down_add (j : ℕ) (X Y : Multiset ℕ) : down j (X+Y) = down j X+down j Y := by
  simp [down]

theorem down_count (j : ℕ) (S : Multiset ℕ) (i : ℕ) :
    (down j S).count i=S.count (i+j) := by
  induction S using Multiset.induction_on with
  | empty => simp [down]
  | @cons x S ih =>
    rw [← Multiset.singleton_add,down_add,Multiset.count_add,Multiset.count_add,ih]
    by_cases h : j ≤ x
    · have eq : down j {x}={x-j} := by
        have e : ({x} : Multiset ℕ) = x ::ₘ 0 := rfl
        rw [down,e,Multiset.filter_cons_of_pos _ h]; simp
      rw [eq,Multiset.count_singleton,Multiset.count_singleton]
      split_ifs <;> omega
    · have eq : down j {x}=0 := by simp [down]; omega
      rw [eq,Multiset.count_zero,Multiset.count_singleton,if_neg (by omega : i+j ≠ x)]

theorem up_add (j : ℕ) (X Y : Multiset ℕ) : up j (X+Y)=up j X+up j Y := by simp [up]

theorem up_count (j : ℕ) (S : Multiset ℕ) (i : ℕ) :
    (up j S).count i=if j ≤ i then S.count (i-j) else 0 := by
  induction S using Multiset.induction_on with
  | empty => simp [up]
  | @cons x S ih =>
    rw [← Multiset.singleton_add,up_add,Multiset.count_add,
      Multiset.count_add,ih]
    have eq : up j {x}={x+j} := by simp [up]
    rw [eq,Multiset.count_singleton,Multiset.count_singleton]
    split_ifs <;> omega

end HigherCut.Punctured

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset
open OMA.S_finance_monotone_count_vector_blocks

open HigherCut.Punctured
open HigherCut.Punctured.Shift

end
section
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

private def Eqm (n m c : ℕ) (S : Multiset ℕ) : Prop :=
  ∃ B : Fin m → Multiset ℕ, (∀ i, (B i).card=n ∧ (B i).sum=c) ∧ ∑ i, B i = S

theorem Eqm.glue (h : Eqm n a c X) (g : Eqm n b c Y) :
    Eqm n (a+b) c (X+Y) := by
  obtain ⟨P,hP,rfl⟩ := h
  obtain ⟨Q,hQ,rfl⟩ := g
  refine ⟨Fin.append P Q,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact hP j
    · intro j
      rw [Fin.append_right]
      exact hQ j
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem Eqm.raise (a : ℕ) (h : Eqm n m c X) :
    Eqm n m (a*n+c) (up a X) := by
  obtain ⟨P,hP,rfl⟩ := h
  refine ⟨fun i => up a (P i),fun i => ?_,?_⟩
  · rw [up_sum]
    simp only [up,Multiset.card_map,(hP i).1,(hP i).2,and_self]
  · exact (map_sum (Multiset.mapAddMonoidHom (a+·)) P univ).symm

theorem Eqm.single (sz : S.card=n) (wt : S.sum=c) : Eqm n 1 c S :=
  ⟨fun _ => S, fun _ => ⟨sz,wt⟩,by simp⟩

theorem Eqm.empty (sz : S.card=0) : Eqm n 0 c S :=
  ⟨Fin.elim0,fun i => Fin.elim0 i, by simp [Multiset.card_eq_zero.mp sz]⟩

end EqualRows

end
section

-- File JadeRank
open Finset HigherCut Passage Stripe


-- File JadeRim
open Finset HigherCut Passage Stripe


-- File JadeSlice
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

open HigherCut.Punctured (down down_count)

theorem cleanTail (lo : ∀ i∈Y, a ≤ i) :
    Punctured.up a (down a Y)=Y := by
  apply Multiset.ext.mpr
  intro i
  rw [Punctured.up_count,down_count]
  split
  · rw [Nat.sub_add_cancel ‹_›]
  exact (Multiset.count_eq_zero.mpr (fun h => ‹¬a ≤ i› (lo i h))).symm

end EqualRows

-- File JadeFront
open Finset HigherCut Passage Stripe


-- File JadeCash
open Finset HigherCut Passage Stripe


-- File JadeSafe
open Finset HigherCut Passage Stripe


-- File JadeShrink
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

private def Decr (S : Multiset ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → S.count j ≤ S.count i

theorem allSmall (sz : S.card=n*m) (wt : S.sum=c*m) (mp : 0 < m)
    (low : ∀ i∈S, i ≤ 1) : Eqm n m c S := by
  obtain ⟨z,p,rfl⟩ := PartialMove.binary (l:=0) (X:=S)
    (fun i h => ⟨Nat.zero_le _,low i h⟩)
  simp only [Multiset.card_add,Multiset.card_replicate] at sz
  simp only [Multiset.sum_add,Multiset.sum_replicate,zero_add,smul_eq_mul,
    mul_zero,mul_one] at wt
  have cn := Nat.le_of_mul_le_mul_right (show c*m ≤ n*m by omega) mp
  have e : z=(n-c)*m := by rw [Nat.sub_mul];omega
  refine ⟨fun _ => Multiset.replicate (n-c) 0 + Multiset.replicate c 1,?_,?_⟩
  · intro i
    simp [Multiset.sum_replicate,Nat.sub_add_cancel cn]
  rw [sum_const,card_univ,Fintype.card_fin,smul_add,e,wt]
  simp only [← Multiset.nsmul_singleton,smul_smul,mul_comm m]

end PivotRows
end EqualRows

-- File JadeMeter
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

private def score (t u x : ℕ) : ℤ := ((t-x : ℕ):ℤ) - (x-u : ℕ)

private def meter (t u : ℕ) : Multiset ℕ →+ ℤ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (score t u))

@[simp] theorem meter_one (t u x : ℕ) : meter t u {x} = score t u x := by
  change (({x} : Multiset ℕ).map (score t u)).sum = _
  simp

private def Fits (n c : ℕ) (S : Multiset ℕ) : Prop :=
  ∀ t u : ℕ, t ≤ u → n*t+u=c+t → 0 ≤ meter t u S

theorem chipCost (i : ℕ) : C (i+1)=C i+i := by
  nlinarith only [C_twice (i+1),C_twice i]

theorem meter_run (t u k : ℕ) :
    meter t u (D k) = (C (t+1) : ℤ) - C (t+1-k) - C (k-u) := by
  induction k with
  | zero =>
    rw [show D 0=0 by simp [D],map_zero]
    have z : C 0=0 := by simp [C]
    simp [z]
  | succ k ih =>
    have sd : D (k+1)=D k+{k} := by
      exact Multiset.ext.mpr fun i => by
        rw [Multiset.count_add,count_D,count_D,Multiset.count_singleton]
        split_ifs <;> omega
    rw [sd,map_add,ih,meter_one,score]
    have d1 : C (t+1-k)=C (t+1-(k+1))+(t-k) := by
      by_cases kt : k ≤ t
      · rw [show t+1-k=t+1-(k+1)+1 by omega,show t+1-(k+1)=t-k by omega]
        exact chipCost _
      rw [show t+1-k=0 by omega,show t+1-(k+1)=0 by omega,show t-k=0 by omega,add_zero]
    have d2 : C (k+1-u)=C (k-u)+(k-u) := by
      by_cases uk : u ≤ k
      · rw [show k+1-u=k-u+1 by omega]
        exact chipCost _
      rw [show k+1-u=0 by omega,show k-u=0 by omega,add_zero]
    omega

theorem meter_up (a t u : ℕ) (S : Multiset ℕ) :
    meter (t+a) (u+a) (up a S) = meter t u S := by
  induction S using Multiset.induction_on with
  | empty => simp [up]
  | @cons x S ih =>
    rw [←Multiset.singleton_add,up,Multiset.map_add,Multiset.map_singleton,map_add,
      map_add,meter_one,meter_one,←show up a S=S.map (a+·) from rfl,ih]
    simp only [score]
    omega

end PivotRows
end EqualRows

-- File JadeQuadratic
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

private def fee (n c t k : ℤ) := t*(n*t+1)*(2*c*k-n*k*(k-1))

theorem twins (a : ℤ) : 0 ≤ a*(a-1) := by
  by_cases ha : a ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos ha (by omega)
  exact mul_nonneg (by omega) (by omega)

theorem lowFee {n c t k : ℤ} (nt : 0 ≤ n*t) (tc : n*t ≤ c)
    (ht : 0 ≤ t) (hk : 0 ≤ k) (kt : k ≤ t+1) :
    fee n c t k ≤ c*(c+1)*(t*(t+1)-(t+1-k)*(t-k)) := by
  unfold fee
  rcases tc.eq_or_lt with rfl|tc
  · exact le_of_eq (by ring)
  have f : 0 ≤ 2*t*c-(c+n*t+1)*(k-1) := by
    linarith only [mul_le_mul_of_nonneg_left (show k-1 ≤ t by omega)
      (show 0 ≤ c+n*t+1 by omega),mul_le_mul_of_nonneg_right
      (show c+n*t+1 ≤ 2*c by omega) ht]
  linarith only [mul_nonneg (mul_nonneg (show 0 ≤ c-n*t by omega) hk) f]

theorem midFee {n c t k : ℤ} (hn : 1 ≤ n) (ht : 0 ≤ t) (kt : t+1 ≤ k) :
    fee n c t k ≤ c*(c+1)*(t*(t+1)) := by
  let e := c-n*t
  let j := k-t-1
  have jz : 0 ≤ j := by unfold j;omega
  have g : 0 ≤ (n-1)*(e*(e-1))+(n*t+1)*((e-n*j)*(e-n*j-1)+n*(n-1)*j) := by
    have a : 0 ≤ n-1 := by omega
    exact add_nonneg (mul_nonneg a (twins _))
      (mul_nonneg (by positivity) (add_nonneg (twins _) (by positivity)))
  have f := mul_nonneg ht g
  apply le_of_mul_le_mul_left _ (by omega : 0 < n)
  unfold fee
  unfold e j at f
  linarith only [f]

theorem highFee {n c t k : ℤ} (nt : 0 ≤ n*t) (tc : n*t ≤ c)
    (tn : t ≤ n*t) (kc : k ≤ c+1) (ku : c+1 ≤ k+(n*t-t)) :
    fee n c t k ≤ c*(c+1)*(t*(t+1)-(k-(c-n*t+t))*(k-(c-n*t+t)-1)) := by
  let l := c+1-k
  have lz : 0 ≤ l := by unfold l;omega
  have ll : l ≤ n*t-t := by unfold l;omega
  unfold fee
  rcases tc.eq_or_lt with rfl|tc
  · exact le_of_eq (by ring)
  have f : 0 ≤ c*(2*(n*t-t)+1)+n*t+1-l*(c+n*t+1) := by
    linarith only [mul_le_mul_of_nonneg_right ll (show 0 ≤ c+n*t+1 by omega),
      mul_nonneg (show 0 ≤ n*t-t by omega) (show 0 ≤ c-n*t-1 by omega),nt,tc]
  have p := mul_nonneg (mul_nonneg lz (show 0 ≤ c-n*t by omega)) f
  unfold l at p
  linarith only [p]

end PivotRows
end EqualRows

-- File JadeLayer
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

theorem twiceC (x : ℕ) : 2*(C x:ℤ)=(x:ℤ)*(x-1) := by
  have g := C_twice x
  zify at g
  linarith only [g]

theorem layerRate (hn : 1 ≤ n) (tu : t ≤ u) (w : n*t+u=c+t) (kc : k ≤ c+1) :
    fee n c t k ≤ (c:ℤ)*(c+1)*(2*meter t u (D k)) := by
  rw [meter_run,mul_sub 2,mul_sub 2,twiceC,twiceC,twiceC]
  have tc : (n:ℤ)*t ≤ c := by zify at w;omega
  have tn : (t:ℤ) ≤ n*t := by exact_mod_cast Nat.le_mul_of_pos_left t hn
  by_cases kt : k ≤ t+1
  · have eq : ((t+1-k:ℕ):ℤ)=(t:ℤ)+1-k := by omega
    rw [eq,Nat.cast_add,Nat.cast_one]
    have p : ((k-u:ℕ):ℤ)*((k-u:ℕ)-1:ℤ)=0 := by
      have kr : ((k-u:ℕ):ℤ)=0 ∨ ((k-u:ℕ):ℤ)=1 := by omega
      rcases kr with e|e <;> rw [e] <;> norm_num
    rw [p,sub_zero]
    have h := lowFee (n:=(n:ℤ)) (t:=(t:ℤ)) (k:=(k:ℤ)) (by positivity) tc
      (by omega) (by omega) (by omega)
    convert h using 1
    ring
  rw [Nat.sub_eq_zero_of_le (by omega : t+1 ≤ k),Nat.cast_zero,zero_mul,sub_zero,
    Nat.cast_add,Nat.cast_one]
  by_cases ku : k ≤ u
  · rw [Nat.sub_eq_zero_of_le ku,Nat.cast_zero,zero_mul,sub_zero]
    have h := midFee (c:=(c:ℤ)) (k:=(k:ℤ)) (n:=(n:ℤ)) (t:=(t:ℤ))
      (by omega) (by omega) (by omega)
    convert h using 1
    ring
  zify at w
  have e : ((k-u:ℕ):ℤ)=(k:ℤ)-(c-n*t+t:ℤ) := by omega
  rw [e]
  have h := highFee (n:=(n:ℤ)) (t:=(t:ℤ)) (k:=(k:ℤ))
    (by positivity) tc tn (by omega) (by omega)
  convert h using 1
  ring

end PivotRows
end EqualRows

-- File JadeRates
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

theorem layerBound (hn : 1 ≤ n) (tu : t ≤ u) (w : n*t+u=c+t) (ms : Mono S)
    (cs : ∀ i∈S, i ≤ c) :
    (t:ℤ)*(n*t+1)*(c*S.card-n*S.sum) ≤ (c:ℤ)*(c+1)*meter t u S := by
  refine Punctured.Flat.induct (b:=0) (X:=S)
    (pred:=fun A => (∀ i∈A, i ≤ c) →
      (t:ℤ)*(n*t+1)*(c*A.card-n*A.sum) ≤ (c:ℤ)*(c+1)*meter t u A)
    (by intro i hi;omega) ms (by simp) ?_ cs
  intro k Y _ _ _ _ pk ih hi
  have ck := hi (k-1) (Multiset.mem_add.mpr (Or.inl (Multiset.count_pos.mp
    (by rw [count_D,if_pos (show k-1 < k by omega)];omega))))
  specialize ih (fun i h => hi i (Multiset.mem_add.mpr (.inr h)))
  have eq := layerRate hn tu w (k:=k) (by omega)
  unfold fee at eq
  rw [map_add,Multiset.sum_add,Multiset.card_add,Punctured.dsum,Punctured.dcard,
    Nat.cast_add,Nat.cast_add]
  have Ck := congrArg (fun x : ℤ => (t:ℤ)*(n*t+1)*n*x) (twiceC k)
  linarith only [eq,ih,Ck]

theorem monoFits (hn : 1 ≤ n) (ms : Mono S)
    (cs : ∀ i∈S, i ≤ c) (sz : S.card=n*m) (wt : S.sum=c*m) : Fits n c S := by
  intro t u tu w
  by_cases cz : c=0
  · have tn := Nat.le_mul_of_pos_left t hn
    have le : t=0 := by omega
    subst t c
    have e : u=0 := by omega
    subst u
    clear ms sz wt tu w tn
    induction S using Multiset.induction_on with
    | empty => simp
    | @cons i V ih =>
      have hi := cs i (by simp)
      rw [←Multiset.singleton_add,map_add,meter_one]
      have rest := ih (fun x hx => cs x (Multiset.mem_cons_of_mem hx))
      unfold score
      omega
  have e := layerBound hn tu w ms cs
  rw [sz,wt,Nat.cast_mul,Nat.cast_mul,show (c:ℤ)*(n*m)=(n:ℤ)*(c*m) by ring,sub_self,mul_zero] at e
  have cp : 0 < (c:ℤ) := by omega
  exact nonneg_of_mul_nonneg_right e (by positivity)

end PivotRows
end EqualRows

-- File JadeGap
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

theorem onePrice (k a : ℕ) : (down a {k}).sum=k-a := by
  by_cases ak : a ≤ k
  · have e : ({k} : Multiset ℕ) = k ::ₘ 0 := rfl
    rw [down,e,Multiset.filter_cons_of_pos _ ak]
    simp
  have e : ({k} : Multiset ℕ) = k ::ₘ 0 := rfl
  rw [down,e,Multiset.filter_cons_of_neg _ ak]
  simp [Nat.sub_eq_zero_of_le (by omega : k ≤ a)]

theorem meter_zero (S : Multiset ℕ) (a : ℕ) :
    meter 0 a S = -((down a S).sum : ℤ) := by
  induction S using Multiset.induction_on with
  | empty => simp [down]
  | @cons i V ih =>
    rw [←Multiset.singleton_add,map_add,meter_one,ih,down_add,Multiset.sum_add,onePrice]
    unfold score
    omega

theorem Fits.bound (fi : Fits n c S) : ∀ i∈S, i ≤ c := by
  intro i hi
  have v := fi 0 c (Nat.zero_le _) (by simp)
  rw [meter_zero] at v
  by_contra! h
  have v1 : i-c ∈ down c S := by
    apply Multiset.count_pos.mp
    rw [down_count,Nat.sub_add_cancel (by omega)]
    exact Multiset.count_pos.mpr hi
  have := Multiset.le_sum_of_mem v1
  omega

theorem Fits.descend (fi : Fits n c (up a S)) (eq : a*n+b=c) : Fits n b S := by
  intro t u tu w
  rw [← meter_up a]
  exact fi _ _ (by omega) (by rw [Nat.mul_add,mul_comm n a];omega)

theorem Fits.small (ne : b < n) (bd : ∀ i∈S, i ≤ b) : Fits n b S := by
  intro t u tu w
  have z : t=0 := by
    by_contra! h
    have := Nat.le_mul_of_pos_right n (by omega : 0 < t)
    omega
  subst t
  have e : u=b := by omega
  subst u
  clear ne tu w
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons i S ih =>
    rw [←Multiset.singleton_add,map_add,meter_one]
    have le := bd i (by simp)
    specialize ih fun x hx => bd x (Multiset.mem_cons_of_mem hx)
    unfold score
    omega

theorem Fits.decrease (fi : Fits n c (X+{b+1}+{0}))
    (ok : ∀ t u : ℕ, 1 ≤ t → t ≤ b → b < u → n*t+u=c+t →
      0 < meter t u (X+{b+1}+{0})) : Fits n c (X+{b}+{1}) := by
  intro t u tu w
  have e := fi _ _ tu w
  by_cases h : 1 ≤ t ∧ t ≤ b ∧ b < u
  · have r := ok t u h.1 h.2.1 h.2.2 w
    simp only [map_add,meter_one,score] at r ⊢
    omega
  simp only [map_add,meter_one,score] at e ⊢
  omega

end PivotRows
end EqualRows

-- File JadeMark
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

theorem Decr.plusOne (mX : Decr X) : Decr (X+{1}) := by
  intro i j hi ij
  have := mX i j hi ij
  simp only [Multiset.count_add,Multiset.count_singleton]
  split_ifs <;> omega

theorem Decr.trim (dec : Decr A) (eq : ∀ i, 1 ≤ i →
    V.count i = if i+a ≤ k then A.count (i+a) else 0) : Decr V := by
  intro i j hi ij
  rw [eq i hi,eq j (by omega)]
  have g := dec (i+a) (j+a) (by omega) (by omega)
  split_ifs <;> omega

end PivotRows
end EqualRows

-- File JadeBand
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

open Multiset (replicate)

theorem upMany (a i k : ℕ) : up a (replicate k i) = replicate k (a+i) := by
  simp [up]

theorem upCount (a : ℕ) (S : Multiset ℕ) (i : ℕ) :
    (up a S).count i = if a ≤ i then S.count (i-a) else 0 := by
  rw [show up a S=Punctured.up a S by simp only [up,Punctured.up,add_comm a],
    Punctured.up_count]

private def smalls (t : ℕ) (S : Multiset ℕ) := S.filter (· < t)

private def core (t u : ℕ) (S : Multiset ℕ) :=
  down t (S.filter (fun x => t < x ∧ x ≤ u))

private def bigs (u : ℕ) (S : Multiset ℕ) := down u (S.filter (u < ·))

theorem smallsCount (t : ℕ) (S : Multiset ℕ) (i : ℕ) :
    (smalls t S).count i = if i < t then S.count i else 0 :=
  Multiset.count_filter

theorem coreCount (t u : ℕ) (S : Multiset ℕ) (i : ℕ) :
    (core t u S).count i = if 0 < i ∧ i+t ≤ u then S.count (i+t) else 0 := by
  rw [core,down_count,Multiset.count_filter]
  split_ifs <;> omega

theorem bigsCount (u : ℕ) (S : Multiset ℕ) (i : ℕ) :
    (bigs u S).count i = if 0 < i then S.count (i+u) else 0 := by
  rw [bigs,down_count,Multiset.count_filter]
  split_ifs <;> omega

theorem memSmalls {x : ℕ} (h : x∈smalls t S) : x∈S ∧ x < t := Multiset.mem_filter.mp h

theorem memCore {x : ℕ} (h : x∈core t u S) : 0 < x ∧ x+t ≤ u ∧ x+t∈S := by
  have hc := Multiset.count_pos.mpr h
  rw [coreCount] at hc
  split at hc
  · exact ⟨by omega,by omega,Multiset.count_pos.mp hc⟩
  omega

theorem memBigs {x : ℕ} (h : x∈bigs u S) : 0 < x ∧ x+u∈S := by
  have hc := Multiset.count_pos.mpr h
  rw [bigsCount] at hc
  split at hc
  · exact ⟨by omega,Multiset.count_pos.mp hc⟩
  omega

theorem parts (tu : t ≤ u) (S : Multiset ℕ) :
    S=smalls t S+replicate (S.count t) t+up t (core t u S)+up u (bigs u S) := by
  apply Multiset.ext.mpr
  intro i
  simp only [Multiset.count_add,Multiset.count_replicate,upCount,smallsCount,coreCount,bigsCount]
  by_cases ti : t ≤ i
  · rw [Nat.sub_add_cancel ti]
    by_cases ui : u ≤ i
    · rw [Nat.sub_add_cancel ui]
      by_cases it : t=i
      · subst i
        split_ifs <;> omega
      split_ifs <;> omega
    by_cases it : t=i
    · subst i
      split_ifs <;> omega
    split_ifs <;> omega
  split_ifs <;> omega

theorem mrep (t u z k : ℕ) :
    meter t u (replicate z k) = z * score t u k := by
  rw [←Multiset.nsmul_singleton,map_nsmul,meter_one,nsmul_eq_mul]

theorem mbetween (bd : ∀ i∈S, t ≤ i ∧ i ≤ u) : meter t u S = 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons i S ih =>
    rw [←Multiset.singleton_add,map_add,meter_one,ih (fun x hx => bd _ (Multiset.mem_cons_of_mem hx))]
    have := bd i (by simp)
    unfold score;omega

theorem mcore (jt : j ≤ t) (uk : u ≤ k) (S : Multiset ℕ) :
    meter j k (up t (core t u S)) = 0 := by
  apply mbetween
  intro i hi
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hi
  have := memCore hx
  omega

theorem mbelow (tu : t ≤ u) (lo : ∀ i∈S, i ≤ t) :
    meter t u S = (t:ℤ)*S.card-S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons i S ih =>
    rw [←Multiset.singleton_add,map_add,meter_one,ih (fun x hx => lo _ (Multiset.mem_cons_of_mem hx)),
      Multiset.card_add,Multiset.sum_add,Multiset.card_singleton,Multiset.sum_singleton,
      Nat.cast_add,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    have := lo i (by simp)
    unfold score;omega

theorem mabove (tu : t ≤ u) (S : Multiset ℕ) :
    meter t u (up u S) = - (S.sum : ℤ) := by
  induction S using Multiset.induction_on with
  | empty => simp [up]
  | @cons i S ih =>
    rw [←Multiset.singleton_add,up,Multiset.map_add,Multiset.map_singleton,map_add,meter_one,
      ←show up u S=S.map (u+·) from rfl,ih,Multiset.sum_add,Multiset.sum_singleton]
    unfold score;omega

theorem equalCost (tu : t ≤ u) (eq : meter t u S=0) :
    (smalls t S).sum + (bigs u S).sum = t*(smalls t S).card := by
  have e := congrArg (meter t u) (parts tu S)
  rw [map_add,map_add,map_add,mbelow tu (fun _ hx => (memSmalls hx).2.le),
    mrep,mcore le_rfl le_rfl,mabove tu,eq,
    show score t u t=0 by unfold score;omega,mul_zero] at e
  rw [←Nat.cast_mul] at e
  omega

end PivotRows
end EqualRows

-- File JadeMass
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

open Multiset (replicate)

theorem partMass (sz : S.card=n*m) (wt : S.sum=(n*t+r)*m)
    (eq : meter t (t+r) S=0) :
    (smalls t S).card + S.count t + (core t (t+r) S).card + (bigs (t+r) S).card = n*m ∧
    (core t (t+r) S).sum + r*(bigs (t+r) S).card = r*m := by
  have e := parts (Nat.le_add_right t r) S
  have lo := equalCost (Nat.le_add_right t r) eq
  have cs := congrArg Multiset.card e
  have ws := congrArg Multiset.sum e
  simp only [sz,Multiset.card_add,Multiset.card_replicate,up,Multiset.card_map] at cs
  simp only [wt,Multiset.sum_add,Multiset.sum_replicate,up_sum,smul_eq_mul] at ws
  refine ⟨cs.symm,?_⟩
  linarith only [ws,lo,congrArg (fun x : ℕ => t*x) cs]

theorem partSizes (sz : S.card=(d+1)*m) (wt : S.sum=((d+1)*t+r)*m)
    (eq : meter t (t+r) S=0) (rp : 0 < r)
    (zq : (smalls t S).card+z=d*(bigs (t+r) S).card) :
    (bigs (t+r) S).card ≤ m ∧
    (core t (t+r) S).sum=r*(m-(bigs (t+r) S).card) ∧
    S.count t + (core t (t+r) S).card = z+(d+1)*(m-(bigs (t+r) S).card) := by
  obtain ⟨ca,we⟩ := partMass sz wt eq
  have le := Nat.le_of_mul_le_mul_left (show r*(bigs (t+r) S).card ≤ r*m by omega) rp
  refine ⟨le,?_,?_⟩
  · rw [Nat.mul_sub];omega
  linarith only [ca,zq,show (d+1)*(m-(bigs (t+r) S).card)+(d+1)*(bigs (t+r) S).card=
    (d+1)*m by rw [←Nat.mul_add,Nat.sub_add_cancel le]]

theorem wholeMass (le : r ≤ d+1) (pos : ∀ i∈X, 0 < i) :
    r*(X.card+d*X.count r) ≤ (d+1)*X.sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | @cons i X ih =>
    have ip := pos i (by simp)
    specialize ih fun x hx => pos x (Multiset.mem_cons_of_mem hx)
    rw [←Multiset.singleton_add,Multiset.card_add,Multiset.card_singleton,
      Multiset.count_add,Multiset.count_singleton,Multiset.sum_add,Multiset.sum_singleton]
    split
    · subst i
      linarith only [ih]
    · have h := Nat.le_mul_of_pos_right (d+1) ip
      linarith only [ih,h,le]

theorem wholeRoom (sz : S.card=(d+1)*m) (wt : S.sum=((d+1)*t+r)*m)
    (eq : meter t (t+r) S=0) (rp : 0 < r) (le : r ≤ d+1)
    (zq : (smalls t S).card+z=d*(bigs (t+r) S).card) :
    z+d*S.count (t+r) ≤ S.count t := by
  obtain ⟨_,we,ca⟩ := partSizes sz wt eq rp zq
  have a := wholeMass (X:=core t (t+r) S) le (fun i hi => (memCore hi).1)
  rw [we,coreCount,if_pos (by omega),add_comm r t,
    show (d+1)*(r*(m-(bigs (t+r) S).card))=r*((d+1)*(m-(bigs (t+r) S).card)) by ring] at a
  have := Nat.le_of_mul_le_mul_left a rp
  omega

theorem wholeRest (sz : S.card=(d+1)*m) (wt : S.sum=((d+1)*t+r)*m)
    (eq : meter t (t+r) S=0) (rp : 0 < r)
    (zq : (smalls t S).card+z=d*(bigs (t+r) S).card)
    (le : z ≤ S.count t) :
    (replicate (S.count t-z) 0 + core t (t+r) S).card=(d+1)*(m-(bigs (t+r) S).card) ∧
    (replicate (S.count t-z) 0 + core t (t+r) S).sum=r*(m-(bigs (t+r) S).card) := by
  obtain ⟨_,we,ca⟩ := partSizes sz wt eq rp zq
  rw [Multiset.card_add,Multiset.card_replicate,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul]
  constructor <;> omega

end PivotRows
end EqualRows

-- File JadeOne
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

open Multiset (replicate)

theorem oneLow (eq : meter 1 (1+r) S=0) :
    smalls 1 S=replicate (bigs (1+r) S).sum 0 := by
  have v : smalls 1 S=replicate (smalls 1 S).card 0 := by
    have e : (smalls 1 S).count 0=(smalls 1 S).card :=
      Multiset.count_eq_card.mpr fun x hx => by have := memSmalls hx;omega
    refine Multiset.ext.mpr fun i => ?_
    rw [Multiset.count_replicate]
    split
    · subst i;exact e
    · rw [smallsCount,if_neg (by omega)]
  have q := equalCost (Nat.le_add_right 1 r) eq
  have hz : (smalls 1 S).sum=0 := by
    rw [v,Multiset.sum_replicate,smul_eq_mul,mul_zero]
  have z : (smalls 1 S).card=(bigs (1+r) S).sum := by omega
  exact v.trans (congrArg (fun x => replicate x 0) z)

theorem highShift (tu : t ≤ u) (X : Multiset ℕ) (k : ℕ) :
    meter t u (up (u+k) X) = - (X.sum : ℤ) - k*X.card := by
  have e : up (u+k) X=up u (up k X) := by
    simp [up,Multiset.map_map,Function.comp_def,add_assoc]
  rw [e,mabove tu,up_sum]
  push_cast
  ring

theorem mnonpos (bd : ∀ i∈S, t ≤ i) (u : ℕ) : meter t u S ≤ 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons i S ih =>
    rw [←Multiset.singleton_add,map_add,meter_one]
    have := bd i (by simp)
    specialize ih fun x hx => bd _ (Multiset.mem_cons_of_mem hx)
    unfold score;omega

private def paid (u z : ℕ) (H : Multiset ℕ) :=
  replicate H.sum 0+replicate z 1+up u H

theorem mpaid (tp : 1 ≤ t) (tu : t ≤ u) (e : u+d*(t-1)=k)
    (ez : H.sum+z=d*H.card) : meter t u (paid k z H)=0 := by
  unfold paid
  rw [map_add,map_add,mrep,mrep,←e,highShift tu,
    show score t u 0=t by unfold score;omega,
    show score t u 1=(t:ℤ)-1 by unfold score;omega,
    Nat.cast_mul,Nat.cast_sub tp,Nat.cast_one]
  have eq : (H.sum:ℤ)+z=d*H.card := by exact_mod_cast ez
  linarith only [congrArg (fun x : ℤ => x*(t-1)) eq]

theorem firstRoom (sz : S.card=(d+1)*m) (wt : S.sum=((d+1)*1+r)*m)
    (eq : meter 1 (1+r) S=0) (rp : 0 < r)
    (fi : Fits (d+1) ((d+1)*1+r) S)
    (zq : (bigs (1+r) S).sum+z=d*(bigs (1+r) S).card) : z ≤ S.count 1 := by
  by_cases le : r ≤ d+1
  · have v := wholeRoom (z:=z) sz wt eq rp le
      (by rw [oneLow eq,Multiset.card_replicate];exact zq)
    omega
  let k := 1+r-d
  have k2 : 2 ≤ k := by unfold k;omega
  have kd : k+d=1+r := by unfold k;omega
  have cost := fi 2 k k2 (by omega)
  have lot := congrArg (meter 2 k) (parts (Nat.le_add_right 1 r) S)
  have pen : meter 2 k (up 1 (core 1 (1+r) S)) ≤ 0 := by
    apply mnonpos
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx
    have := memCore hi
    omega
  have high := highShift k2 (bigs (1+r) S) d
  rw [kd,←Nat.cast_mul] at high
  rw [map_add,map_add,map_add,oneLow eq,mrep,mrep,high,
    show score 2 k 0=2 by unfold score;omega,
    show score 2 k 1=1 by unfold score;omega] at lot
  omega

theorem paidRows (ez : H.sum+z=d*H.card) (bd : ∀ i∈H, i ≤ d) (u : ℕ) :
    Eqm (d+1) H.card (d+u) (paid u z H) := by
  induction H using Multiset.induction_on generalizing z with
  | empty =>
    simp at ez
    subst z
    apply Eqm.empty
    simp [paid,up]
  | @cons i H ih =>
    have le := bd i (by simp)
    rw [←Multiset.singleton_add,Multiset.sum_add,Multiset.sum_singleton,Multiset.card_add,
      Multiset.card_singleton,mul_add,mul_one] at ez
    have sz := Multiset.sum_le_card_nsmul H d (fun x hx => bd _ (Multiset.mem_cons_of_mem hx))
    rw [smul_eq_mul,mul_comm] at sz
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le sz
    have ze : z=(d-i)+l := by omega
    specialize ih (z:=l) hl.symm (fun x hx => bd _ (Multiset.mem_cons_of_mem hx))
    have row : Eqm (d+1) 1 (d+u) (replicate i 0+replicate (d-i) 1+{u+i}) := by
      apply Eqm.single
      · simp;omega
      · simp [Multiset.sum_replicate];omega
    rw [←Multiset.singleton_add,Multiset.card_add,Multiset.card_singleton,
      show paid u z ({i}+H)=replicate i 0+replicate (d-i) 1+{u+i}+paid u l H by
        rw [paid,paid,Multiset.sum_add,Multiset.sum_singleton,ze,
          Multiset.replicate_add,Multiset.replicate_add,up,Multiset.map_add,Multiset.map_singleton,up]
        ac_rfl]
    exact row.glue ih

end PivotRows
end EqualRows

-- File JadePeel
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

open Multiset (replicate)

private def rim (t r z : ℕ) (S : Multiset ℕ) :=
  smalls t S + replicate z t + up (t+r) (bigs (t+r) S)

private def inside (t r z : ℕ) (S : Multiset ℕ) :=
  replicate (S.count t-z) 0 + core t (t+r) S

theorem rimSplit (le : z ≤ S.count t) (r : ℕ) :
    S=rim t r z S+up t (inside t r z S) := by
  have e := parts (Nat.le_add_right t r) S
  unfold inside rim
  rw [show up t (replicate (S.count t-z) 0 + core t (t+r) S)=
      up t (replicate (S.count t-z) 0) + up t (core t (t+r) S) by simp only [up,Multiset.map_add],
    upMany,add_zero]
  have v := Multiset.replicate_add z (S.count t-z) t
  rw [Nat.add_sub_of_le le] at v
  rw [v] at e
  exact e.trans (by ac_rfl)

end PivotRows
end EqualRows

-- File JadeTick
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

open Multiset (replicate)

private def tick (t : ℕ) : Multiset ℕ →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun i => if t < i then 1 else 0))

@[simp] theorem tickOne (t i : ℕ) : tick t {i}=if t < i then 1 else 0 := by
  change (({i}:Multiset ℕ).map (fun i => if t < i then 1 else 0)).sum=_
  simp

theorem tickZero : tick t X=0 ↔ ∀ i∈X, i ≤ t := by
  induction X using Multiset.induction_on with
  | empty => simp
  | @cons i X ih =>
    rw [←Multiset.singleton_add,map_add,tickOne,add_eq_zero,ih]
    simp

theorem tickAll (gt : ∀ i∈X, t < i) : tick t X=X.card := by
  induction X using Multiset.induction_on with
  | empty => simp
  | @cons i X ih =>
    rw [←Multiset.singleton_add,map_add,tickOne,if_pos (gt i (by simp)),
      ih (fun x hx => gt _ (Multiset.mem_cons_of_mem hx)),Multiset.card_add,Multiset.card_singleton]

theorem tickRow (sz : S.card=n) (wt : S.sum=n*t+1) : 1 ≤ tick t S := by
  by_contra! h
  have sm := tickZero.mp (show tick t S=0 by omega)
  have := Multiset.sum_le_card_nsmul S t sm
  rw [sz,smul_eq_mul] at this
  omega

theorem tickRows {B : Fin m → Multiset ℕ}
    (hb : ∀ i, (B i).card=n ∧ (B i).sum=n*t+1)
    (cnt : tick t (∑ i, B i)=m) : ∀ i, tick t (B i)=1 := by
  have le : ∀ i, 1 ≤ tick t (B i) := fun i => tickRow (hb i).1 (hb i).2
  rw [map_sum] at cnt
  intro i
  by_contra! h
  have lt : ∑ _ : Fin m, (1:ℕ) < ∑ j : Fin m, tick t (B j) :=
    Finset.sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,by have := le i;omega⟩
  simp [cnt] at lt

theorem tickFirst (sz : S.card=d+1) (wt : S.sum=(d+1)*t+1)
    (cnt : tick t S=1) (mem : t+1 ∈ S) : S={t+1}+replicate d t := by
  obtain ⟨X,rfl⟩ := exists_add_of_le (Multiset.singleton_le.mpr mem)
  rw [map_add,tickOne,if_pos (by omega)] at cnt
  have sm := tickZero.mp (by omega : tick t X=0)
  rw [Multiset.card_add,Multiset.card_singleton] at sz
  rw [Multiset.sum_add,Multiset.sum_singleton,add_mul,one_mul] at wt
  have all : ∀ x∈X, t=x := by
    intro x hx
    have le := sm x hx
    obtain ⟨V,hv⟩ := exists_add_of_le (Multiset.singleton_le.mpr hx)
    rw [hv,Multiset.card_add,Multiset.card_singleton] at sz
    rw [hv,Multiset.sum_add,Multiset.sum_singleton] at wt
    have v := Multiset.sum_le_card_nsmul V t
      (fun a ha => sm a (by rw [hv];exact Multiset.mem_add.mpr (.inr ha)))
    rw [smul_eq_mul] at v
    rw [show d=1+V.card by omega,add_mul,one_mul] at wt
    omega
  congr 1
  apply Multiset.ext.mpr
  intro i
  rw [Multiset.count_replicate]
  split
  · subst i
    rw [Multiset.count_eq_card.mpr all]
    omega
  exact Multiset.count_eq_zero.mpr (fun hi => by have := all _ hi;omega)

private def liftHigh (t k : ℕ) : Multiset ℕ →+ Multiset ℕ :=
  Multiset.mapAddMonoidHom (fun i => if t < i then k+i else i)

theorem lifted (t k : ℕ) (X : Multiset ℕ) :
    (liftHigh t k X).sum=X.sum+k*tick t X := by
  induction X using Multiset.induction_on with
  | empty => simp
  | @cons i X ih =>
    rw [←Multiset.singleton_add,map_add,map_add,Multiset.sum_add,ih,tickOne,
      Multiset.sum_add,Multiset.sum_singleton]
    change (({i}:Multiset ℕ).map (fun i => if t < i then k+i else i)).sum + _ = _
    rw [Multiset.map_singleton,Multiset.sum_singleton,mul_add]
    split <;> omega

theorem tickLift (eq : Eqm n m (n*t+1) S) (cnt : tick t S=m) (k : ℕ) :
    Eqm n m (n*t+1+k) (liftHigh t k S) := by
  obtain ⟨B,hB,rfl⟩ := eq
  have ct := tickRows hB cnt
  refine ⟨fun i => liftHigh t k (B i),fun i => ?_,(map_sum (liftHigh t k) B univ).symm⟩
  rw [lifted,(hB i).2,ct i,mul_one]
  exact ⟨(Multiset.card_map _ _).trans (hB i).1,rfl⟩

end PivotRows
end EqualRows

-- File JadeUndo
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

open Multiset (replicate)

private def packed (t r d z q : ℕ) (S : Multiset ℕ) :=
  smalls t S + replicate (z+d*q) t + replicate q (t+1) +
    up (t+1) (bigs (t+r) S)

theorem packedMore (t r d z q : ℕ) (S : Multiset ℕ) :
    packed t r d z (q+1) S={t+1}+replicate d t+packed t r d z q S := by
  unfold packed
  rw [mul_add,mul_one,←add_assoc,Multiset.replicate_add (z+d*q) d,
    Multiset.replicate_add q 1,Multiset.replicate_one]
  ac_rfl

theorem packedTick (t r d z q : ℕ) (S : Multiset ℕ) :
    tick t (packed t r d z q S)=(bigs (t+r) S).card+q := by
  have a : ∀ i∈smalls t S, i ≤ t := fun _ h => (memSmalls h).2.le
  have b : ∀ i∈replicate (z+d*q) t, i ≤ t := by
    intro i hi
    have := Multiset.mem_replicate.mp hi
    omega
  have c : ∀ i∈replicate q (t+1), t < i := by
    intro i hi
    have := Multiset.mem_replicate.mp hi
    omega
  have h : ∀ i∈up (t+1) (bigs (t+r) S), t < i := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hi
    omega
  rw [packed,map_add,map_add,map_add,tickZero.mpr a,tickZero.mpr b,tickAll c,
    tickAll h,Multiset.card_replicate,up,Multiset.card_map]
  omega

theorem packedErase
    (eq : Eqm (d+1) ((bigs (t+r) S).card+q) ((d+1)*t+1) (packed t r d z q S)) :
    Eqm (d+1) (bigs (t+r) S).card ((d+1)*t+1) (packed t r d z 0 S) := by
  induction q with
  | zero => exact eq
  | succ q ih =>
    apply ih
    obtain ⟨B,hB,he⟩ := eq
    have ck := tickRows hB (by rw [he,packedTick])
    rw [packedMore] at he
    have mem : t+1∈∑ i, B i := by rw [he];simp
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp mem
    have one := tickFirst (hB i).1 (hB i).2 (ck i) hi
    have split := (Fin.sum_univ_succAbove B i).symm.trans he
    rw [one] at split
    exact ⟨fun j => B (i.succAbove j),fun j => hB _,add_left_cancel split⟩

theorem liftSmall (bd : ∀ x∈X, x ≤ t) (k : ℕ) : liftHigh t k X=X := by
  induction X using Multiset.induction_on with
  | empty => simp
  | @cons i X ih =>
    have le := bd i (by simp)
    rw [←Multiset.singleton_add,map_add,ih (fun x hx => bd _ (Multiset.mem_cons_of_mem hx))]
    change ({i}:Multiset ℕ).map (fun i => if t < i then k+i else i) + X = _
    rw [Multiset.map_singleton,if_neg (by omega)]

theorem liftBig (t k : ℕ) (X : Multiset ℕ) :
    liftHigh t k (up (t+1) X)=up (t+(1+k)) X := by
  change (X.map (t+1+·)).map (fun i => if t < i then k+i else i)=_
  rw [Multiset.map_map,up]
  congr 1
  funext i
  simp only [Function.comp_apply]
  split <;> omega

theorem packedUndo (rp : 0 < r)
    (eq : Eqm (d+1) ((bigs (t+r) S).card+q) ((d+1)*t+1) (packed t r d z q S)) :
    Eqm (d+1) (bigs (t+r) S).card ((d+1)*t+r) (rim t r z S) := by
  have h := tickLift (packedErase eq) (packedTick _ _ _ _ 0 _) (r-1)
  have bd : ∀ i∈smalls t S+replicate z t, i ≤ t := by
    intro i hi
    rcases Multiset.mem_add.mp hi with a|a
    · exact (memSmalls a).2.le
    have := Multiset.mem_replicate.mp a
    omega
  rw [packed,mul_zero,add_zero,Multiset.replicate_zero,add_zero,
    map_add,liftSmall bd,liftBig,add_assoc,show 1+(r-1)=r by omega] at h
  exact h

end PivotRows
end EqualRows

-- File JadeLoad
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

open Multiset (replicate)

theorem packedSize (eq : meter t (t+r) S=0)
    (zq : (smalls t S).card+z=d*(bigs (t+r) S).card) (q : ℕ) :
    (packed t r d z q S).card=(d+1)*((bigs (t+r) S).card+q) ∧
    (packed t r d z q S).sum=((d+1)*t+1)*((bigs (t+r) S).card+q) := by
  have f := equalCost (Nat.le_add_right t r) eq
  unfold packed
  constructor
  · simp only [Multiset.card_add,Multiset.card_replicate,up,Multiset.card_map]
    linarith only [zq]
  simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,up_sum]
  linarith only [f,congrArg (fun x : ℕ => t*x) zq]

theorem highRowShift (ju : j ≤ u) (k v : ℕ) (X : Multiset ℕ) :
    meter j (u+k) (up u X) = meter j (u+v+k) (up (u+v) X) := by
  induction X using Multiset.induction_on with
  | empty => simp [up]
  | @cons i X ih =>
    rw [←Multiset.singleton_add]
    simp only [up,Multiset.map_add,Multiset.map_singleton,map_add,meter_one,score] at ih ⊢
    omega

theorem packedFits (dp : 0 < d) (rp : 0 < r)
    (fi : Fits (d+1) ((d+1)*t+r) S) (z q : ℕ) :
    Fits (d+1) ((d+1)*t+1) (packed t r d z q S) := by
  intro j u ju e
  rw [add_mul,add_mul,one_mul,one_mul] at e
  have jt : j ≤ t := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    rw [Nat.mul_succ] at this
    omega
  have gt := Nat.mul_le_mul_left d jt
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ u by omega)
  subst u
  have rate := fi j (t+r+k) (by omega) (by rw [add_mul,add_mul,one_mul,one_mul];omega)
  have ex := congrArg (meter j (t+r+k)) (parts (Nat.le_add_right t r) S)
  have base : meter j (t+r+k) (smalls t S) = meter j (t+1+k) (smalls t S) := by
    have v : ∀ i∈smalls t S, i ≤ t := fun _ h => (memSmalls h).2.le
    generalize smalls t S=X at *
    clear rate ex fi
    induction X using Multiset.induction_on with
    | empty => simp
    | @cons i X ih =>
      rw [←Multiset.singleton_add,map_add,map_add,meter_one,meter_one]
      have := v i (by simp)
      specialize ih fun x hx => v _ (Multiset.mem_cons_of_mem hx)
      unfold score;omega
  have high := highRowShift (show j ≤ t+1 by omega) k (r-1) (bigs (t+r) S)
  rw [show t+1+(r-1)=t+r by omega] at high
  rw [map_add,map_add,map_add,base,mrep,mcore jt (Nat.le_add_right _ _),
    show score j (t+r+k) t=0 by unfold score;omega,mul_zero] at ex
  rw [packed,map_add,map_add,map_add,mrep,mrep,high,
    show score j (t+1+k) t=0 by unfold score;omega,
    show score j (t+1+k) (t+1)=0 by unfold score;omega,mul_zero,mul_zero]
  omega

theorem packedCount (rp : 0 < r) (th : t < h) (hu : h ≤ t+r)
    (e : S=A+{h}) (z d i : ℕ) :
    (packed t r d z (S.count (t+r+1)) S).count i=
      if i < t then A.count i else if i=t then z+d*S.count (t+r+1) else
        A.count (max (t+2) i + (r-1)) := by
  rw [packed,Multiset.count_add,Multiset.count_add,Multiset.count_add,upCount,
    smallsCount,Multiset.count_replicate,Multiset.count_replicate,bigsCount]
  by_cases il : i ≤ t
  · rw [if_neg (by omega : ¬t+1 ≤ i)]
    by_cases it : i=t
    · subst i
      split_ifs <;> omega
    rw [e,Multiset.count_add,Multiset.count_singleton]
    split_ifs <;> omega
  by_cases it : i=t+1
  · subst i
    rw [show max (t+2) (t+1)+(r-1)=t+r+1 by omega,e]
    simp only [Multiset.count_add,Multiset.count_singleton]
    split_ifs <;> omega
  rw [show max (t+2) i+(r-1)=i-(t+1)+(t+r) by omega,e]
  simp only [Multiset.count_add,Multiset.count_singleton]
  split_ifs <;> omega

end PivotRows
end EqualRows

-- File JadePack
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

open Multiset (replicate)

theorem packedMono (dp : 0 < d) (rp : 0 < r) (th : t < h) (hu : h ≤ t+r)
    (e : S=A+{h}) (da : Decr A) (le : z+d*S.count (t+r+1) ≤ S.count t) :
    Decr (packed t r d z (S.count (t+r+1)) S) := by
  intro i j ip ij
  rw [packedCount rp th hu e,packedCount rp th hu e]
  have atT : S.count t=A.count t := by
    rw [e,Multiset.count_add,Multiset.count_singleton,if_neg (by omega),add_zero]
  have ax : S.count (t+r+1)=A.count (t+r+1) := by
    rw [e,Multiset.count_add,Multiset.count_singleton,if_neg (by omega),add_zero]
  have era := Nat.le_mul_of_pos_left (S.count (t+r+1)) dp
  have yx := da (t+r+1) (max (t+2) j+(r-1)) (by omega) (by omega)
  have im := da i (max (t+2) j+(r-1)) ip (by omega)
  have full := da (max (t+2) i+(r-1)) (max (t+2) j+(r-1)) (by omega) (by omega)
  have norm := da i j ip ij
  by_cases it : i ≤ t
  · have := da i t ip it
    split_ifs <;> omega
  split_ifs <;> omega

theorem packedSmaller (sz : S.card=(d+1)*m) (wt : S.sum=((d+1)*t+1)*m)
    (eq : meter t (t+1) S=0) (e : S=A+{t+1}) (da : Decr A) :
    (bigs (t+1) S).card + S.count (t+1+1) < m := by
  have less : S.count (t+1+1) < S.count (t+1) := by
    have := da (t+1) (t+1+1) (by omega) (by omega)
    simp only [e,Multiset.count_add,Multiset.count_singleton]
    split_ifs <;> omega
  obtain ⟨_,we⟩ := partMass sz wt eq
  have le := Multiset.count_le_card 1 (core t (t+1) S)
  rw [coreCount,if_pos (by omega),add_comm 1 t] at le
  have w := Multiset.card_nsmul_le_sum (s:=core t (t+1) S) (a:=1)
    (fun x hx => (memCore hx).1)
  rw [smul_eq_mul] at w
  omega

end PivotRows
end EqualRows

-- File JadeCurve
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

private def tent (d : ℕ) : Multiset ℕ →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun i => min i (2*d-i)))

theorem bigsAdd (k : ℕ) (X Y : Multiset ℕ) :
    bigs k (X+Y) = bigs k X + bigs k Y := by
  rw [bigs,bigs,bigs,Multiset.filter_add,down_add]

theorem tentOne (k d x : ℕ) :
    tent d (bigs k {x})=min (x-k) (2*d-(x-k)) := by
  by_cases kx : k < x
  · have one : bigs k {x}={x-k} := by
      apply Multiset.ext.mpr
      intro i
      rw [bigsCount,Multiset.count_singleton,Multiset.count_singleton]
      split_ifs <;> omega
    rw [one]
    change (({x-k} : Multiset ℕ).map (fun i => min i (2*d-i))).sum=_
    simp
  have none : bigs k {x}=0 := by
    apply Multiset.ext.mpr
    intro i
    rw [bigsCount,Multiset.count_singleton,Multiset.count_zero]
    split_ifs <;> omega
  rw [none,map_zero]
  omega

theorem curve (d j k : ℕ) (S : Multiset ℕ) :
    meter j (k+2*d) S + meter (j+2) k S - 2*meter (j+1) (k+d) S =
      (S.count (j+1) : ℤ) - tent d (bigs k S) := by
  induction S using Multiset.induction_on with
  | empty => simp [bigs,down]
  | @cons i S ih =>
    rw [←Multiset.singleton_add,bigsAdd,map_add,map_add,map_add,map_add,
      Multiset.count_add,Multiset.count_singleton,meter_one,meter_one,meter_one,tentOne]
    unfold score
    split <;> omega

theorem tentLarger (le : k ≤ v) (da : Decr A) (h d : ℕ) :
    tent d (bigs v A) ≤ tent d (bigs k (A+{h})) := by
  have sub : bigs v A ≤ bigs k (A+{h}) := by
    apply Multiset.le_iff_count.mpr
    intro i
    rw [bigsCount,bigsCount,Multiset.count_add]
    split
    · have := da (i+k) (i+v) (by omega) (by omega)
      omega
    omega
  obtain ⟨X,hx⟩ := exists_add_of_le sub
  rw [hx,map_add]
  omega

private def curveAt (d c : ℕ) (S : Multiset ℕ) (j : ℕ) :=
  meter j (c-d*j) S

private def bend (f : ℕ → ℤ) (i : ℕ) := f i + f (i+2) - 2*f (i+1)

theorem bendEq (le : d*(j+2) ≤ c) (S : Multiset ℕ) :
    bend (curveAt d c S) j =
      (S.count (j+1) : ℤ) - tent d (bigs (c-d*(j+2)) S) := by
  have aa : d*(j+2)=d*j+2*d := by ring
  have bb : d*(j+1)=d*j+d := by ring
  unfold bend curveAt
  have e := curve d j (c-d*(j+2)) S
  rw [show c-d*(j+2)+2*d=c-d*j by omega,
    show c-d*(j+2)+d=c-d*(j+1) by omega] at e
  exact e

theorem bendOrder (ji : j < i) (le : d*(i+2) ≤ c) (ih : i+1 < h)
    (hu : h ≤ c-d*(i+1)) (e : S=A+{h}) (da : Decr A) :
    bend (curveAt d c S) i ≤ bend (curveAt d c S) j := by
  have v := Nat.mul_le_mul_left d (show j+2 ≤ i+1 by omega)
  have w := Nat.mul_le_mul_left d (show i+1 ≤ i+2 by omega)
  have right := tentLarger (show c-d*(i+2) ≤ c-d*(j+2) by omega) da h d
  rw [bendEq le,bendEq (show d*(j+2) ≤ c by omega),e]
  have z : tent d (bigs (c-d*(j+2)) {h})=0 := by
    rw [tentOne]
    omega
  rw [bigsAdd (c-d*(j+2)),map_add,z,add_zero,Multiset.count_add,Multiset.count_add,
    Multiset.count_singleton,Multiset.count_singleton]
  have dec := da (j+1) (i+1) (by omega) (by omega)
  split_ifs <;> omega

end PivotRows
end EqualRows

-- File JadeSlope
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

theorem bendPositive (f : ℕ → ℤ) (f0 : f 0 ≤ 0) (f1 : 0 < f 1)
    (conv : ∀ j, j < i → 0 ≤ bend f j) :
    0 < f (i+1) ∧ f i < f (i+1) := by
  induction i with
  | zero => exact ⟨f1,lt_of_le_of_lt f0 f1⟩
  | succ i ih =>
    specialize ih fun j h => conv _ (by omega)
    have h := conv i (by omega)
    unfold bend at h
    change 0 < f (i+2) ∧ f (i+1) < f (i+2)
    omega

theorem Fits.atRank (fi : Fits (d+1) c S) (le : (d+1)*j ≤ c) :
    0 ≤ curveAt d c S j := by
  rw [add_mul,one_mul] at le
  exact fi j (c-d*j) (by omega) (by rw [add_mul,one_mul];omega)

theorem noEarly (fi : Fits (d+1) c S) (le : (d+1)*(i+2) ≤ c)
    (f1 : 0 < curveAt d c S 1) (ih : i+1 < h) (hu : h ≤ c-d*(i+1))
    (e : S=A+{h}) (da : Decr A) : 0 < curveAt d c S (i+1) := by
  have v := Nat.mul_le_mul_left (d+1) (show i ≤ i+2 by omega)
  have w := Nat.mul_le_mul_left (d+1) (show i+1 ≤ i+2 by omega)
  have fp := fi.atRank (v.trans le)
  have fy := fi.atRank (w.trans le)
  have fn := fi.atRank le
  have fz : curveAt d c S 0 ≤ 0 := by
    unfold curveAt
    rw [meter_zero]
    omega
  by_contra! neg
  have bi : 0 ≤ bend (curveAt d c S) i := by
    unfold bend;omega
  have conv : ∀ j, j < i → 0 ≤ bend (curveAt d c S) j :=
    fun j ji => le_trans bi (bendOrder ji (by rw [add_mul,one_mul] at le;omega) ih hu e da)
  exact (not_lt.mpr neg) (bendPositive _ fz f1 conv).1

theorem upperMove (ju : j ≤ u) (X : Multiset ℕ) (d : ℕ) :
    meter j (u+d) (up u X) ≤ (d:ℤ)*X.card-X.sum := by
  induction X using Multiset.induction_on with
  | empty => simp [up]
  | @cons i X ih =>
    rw [←Multiset.singleton_add,up,Multiset.map_add,Multiset.map_singleton,map_add,meter_one,
      ←show up u X=X.map (u+·) from rfl,Multiset.sum_add,Multiset.sum_singleton,
      Multiset.card_add,Multiset.card_singleton,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    unfold score;omega

theorem slopeBound (eq : meter (j+1) (j+1+r) S=0)
    (pos : 0 < meter j (j+1+r+d) S) :
    (smalls (j+1) S).card < d*(bigs (j+1+r) S).card := by
  have lo : ∀ x∈smalls (j+1) S, x ≤ j :=
    fun _ hx => Nat.le_of_lt_succ (memSmalls hx).2
  have m := equalCost (Nat.le_add_right (j+1) r) eq
  have v := congrArg (meter j (j+1+r+d)) (parts (Nat.le_add_right (j+1) r) S)
  rw [map_add,map_add,map_add,mbelow (by omega) lo,mrep,
    mcore (by omega) (by omega),show score j (j+1+r+d) (j+1)=0 by unfold score;omega,
    mul_zero,←Nat.cast_mul] at v
  have hi := upperMove (show j ≤ j+1+r by omega) (bigs (j+1+r) S) d
  rw [←Nat.cast_mul] at hi
  rw [add_mul,one_mul] at m
  omega

theorem lastOnly (fi : Fits (d+1) ((d+1)*t+r) S)
    (eq : meter t (t+r) S=0) (tp : 2 ≤ t) (f1 : 0 < curveAt d ((d+1)*t+r) S 1)
    (th : t < h) (hu : h ≤ t+r) (e : S=A+{h}) (da : Decr A) :
    r ≤ d ∧ (smalls t S).card < d*(bigs (t+r) S).card := by
  obtain _|_|j := t
  · omega
  · omega
  simp only [show j+1+1=j+2 from rfl] at *
  have a : (d+1)*(j+2)+r=d*(j+2)+(j+2+r) := by ring
  have b : d*(j+2)=d*(j+1)+d := by ring
  constructor
  · by_contra! rd
    have le : (d+1)*(j+1+2) ≤ (d+1)*(j+2)+r := by
      rw [show j+1+2=j+2+1 by omega,Nat.mul_succ];omega
    have pos := noEarly (i:=j+1) fi le f1 th (by change h ≤ (d+1)*(j+2)+r-d*(j+2);omega) e da
    change 0 < meter (j+2) ((d+1)*(j+2)+r-d*(j+2)) S at pos
    rw [show (d+1)*(j+2)+r-d*(j+2)=j+2+r by omega] at pos
    omega
  have pos := noEarly (i:=j) fi (by omega) f1 (by omega : j+1 < h) (by omega) e da
  unfold curveAt at pos
  rw [show (d+1)*(j+2)+r-d*(j+1)=j+2+r+d by omega] at pos
  exact slopeBound eq pos

end PivotRows
end EqualRows

-- File JadeGate
open Finset HigherCut Passage Stripe


-- File JadeProof
open Finset HigherCut Passage Stripe


-- File JadeSwap
open Finset HigherCut Passage Stripe


-- File JadePlan
open Finset HigherCut Passage Stripe


-- File JadeAnchor
open Finset HigherCut Passage Stripe


-- File JadeLight
open Finset HigherCut Passage Stripe


-- File JadeLead
open Finset HigherCut Passage Stripe


-- File JadeLoose
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

open Multiset (replicate)

private def Loose (S : Multiset ℕ) : Prop :=
  Decr S ∨ ∃ h A, S=A+{h+1} ∧ Decr A ∧ 0 < h

theorem Decr.stepL (mX : Decr X) (bp : 0 < b) :
    Loose (X+{b}+{1}) := by
  by_cases e : b=1
  · subst b
    exact .inl mX.plusOne.plusOne
  refine .inr ⟨b-1,X+{1},?_,mX.plusOne,by omega⟩
  · rw [Nat.sub_add_cancel bp,add_right_comm]

theorem Loose.trim (ma : Loose S) (eq : ∀ i, 1 ≤ i →
    V.count i = if i+a ≤ k then S.count (i+a) else 0) : Loose V := by
  rcases ma with hs | ⟨h,A,rfl,ha,hp⟩
  · exact .inl (hs.trim eq)
  by_cases bd : a ≤ h ∧ h+1 ≤ k
  · have m : h-a+1 ∈ V := by
      apply Multiset.count_pos.mp
      rw [eq _ (by omega),if_pos (by omega),show h-a+1+a=h+1 by omega,
        Multiset.count_add,Multiset.count_singleton,if_pos rfl]
      omega
    obtain ⟨X,rfl⟩ := exists_add_of_le (Multiset.singleton_le.mpr m)
    have ex : ∀ i, 1 ≤ i → X.count i = if i+a ≤ k then A.count (i+a) else 0 := by
      intro i hi
      specialize eq i hi
      simp only [Multiset.count_add,Multiset.count_singleton] at eq
      split_ifs at eq ⊢ <;> omega
    have dX := ha.trim ex
    by_cases e : h=a
    · subst h
      rw [Nat.sub_self,zero_add,add_comm]
      exact .inl dX.plusOne
    refine .inr ⟨h-a,X,add_comm _ _,dX,by omega⟩
  left
  apply ha.trim (a:=a) (k:=k)
  intro i hi
  rw [eq i hi,Multiset.count_add,Multiset.count_singleton]
  split_ifs <;> omega

theorem Loose.choose (ma : Loose S) (large : ∃ i∈S, 1 < i) :
    ∃ b A, S=A+{b+1} ∧ Decr A ∧ 0 < b := by
  rcases ma with h | h
  · obtain ⟨i,hi,ip⟩ := large
    obtain ⟨k,hk,top⟩ := Multiset.exists_max_image (fun x => x) (by intro e;rw [e] at hi;simp at hi : S ≠ 0)
    have ki := top i hi
    obtain _|b := k
    · simp at ki;omega
    change i ≤ b+1 at ki
    obtain ⟨A,eq⟩ := exists_add_of_le (Multiset.singleton_le.mpr hk)
    refine ⟨b,A,eq.trans (add_comm _ _),?_,by omega⟩
    · intro x y hx xy
      have g := h x y hx xy
      rw [eq,Multiset.count_add,Multiset.count_add,Multiset.count_singleton,
        Multiset.count_singleton] at g
      by_cases e : b+1 < y
      · have : y∉A := by
          intro my
          have q := top y (by rw [eq];exact Multiset.mem_add.mpr (.inr my))
          change y ≤ b+1 at q
          omega
        rw [Multiset.count_eq_zero.mpr this];omega
      split_ifs at g <;> omega
  exact h

theorem Loose.chooseZero (ma : Loose S) (large : ∃ i∈S, 1 < i)
    (pos : 0 < S.count 0) :
    ∃ b X, S=X+{b+1}+{0} ∧ Decr X ∧ 0 < b := by
  obtain ⟨b,A,rfl,ha,hb⟩ := ma.choose large
  rw [Multiset.count_add,Multiset.count_singleton,if_neg (by omega)] at pos
  obtain ⟨X,rfl⟩ := exists_add_of_le (Multiset.singleton_le.mpr
    (Multiset.count_pos.mp (by omega : 0 < A.count 0)))
  refine ⟨b,X,by ac_rfl,?_,hb⟩
  · intro i j hi ij
    have g := ha i j hi ij
    simp only [Multiset.count_add,Multiset.count_singleton] at g
    split_ifs at g <;> omega

theorem Loose.restore (ma : Loose S) (z : ℕ) :
    Loose (replicate z 0 + core t u S) := by
  apply ma.trim (a:=t) (k:=u)
  intro i ip
  rw [Multiset.count_add,Multiset.count_replicate,if_neg (by omega),zero_add,coreCount]
  split_ifs <;> omega

private def RequestL (n m c : ℕ) (S : Multiset ℕ) : Prop :=
  S.card=n*m → S.sum=c*m → Fits n c S → Loose S → Eqm n m c S

private def EarlierL (n m c : ℕ) (S : Multiset ℕ) : Prop :=
  ∀ c' m' T, c' < c ∨ c'=c ∧ (m' < m ∨ m'=m ∧ T.count 0 < S.count 0) →
    RequestL n m' c' T

theorem rimJoinL (sz : S.card=(d+1)*m) (wt : S.sum=((d+1)*t+r)*m)
    (eq : meter t (t+r) S=0) (rp : 0 < r) (tp : 0 < t)
    (zq : (smalls t S).card+z=d*(bigs (t+r) S).card)
    (le : z ≤ S.count t) (ma : Loose S) (prev : EarlierL (d+1) m ((d+1)*t+r) S)
    (safe : Fits (d+1) r (inside t r z S))
    (out : Eqm (d+1) (bigs (t+r) S).card ((d+1)*t+r) (rim t r z S)) :
    Eqm (d+1) m ((d+1)*t+r) S := by
  obtain ⟨mb,_,_⟩ := partSizes sz wt eq rp zq
  obtain ⟨ca,we⟩ := wholeRest sz wt eq rp zq le
  have e := prev r _ (inside t r z S) (.inl (by rw [add_mul,one_mul];omega))
    ca we safe (ma.restore _)
  have f := Eqm.raise t e
  rw [mul_comm t] at f
  have g := out.glue f
  rw [Nat.add_sub_of_le mb,←rimSplit le] at g
  exact g

theorem firstPaidL (sz : S.card=(d+1)*m) (wt : S.sum=((d+1)*1+r)*m)
    (eq : meter 1 (1+r) S=0) (rp : 0 < r)
    (fi : Fits (d+1) ((d+1)*1+r) S)
    (ma : Loose S) (prev : EarlierL (d+1) m ((d+1)*1+r) S) :
    Eqm (d+1) m ((d+1)*1+r) S := by
  have bd : ∀ i∈bigs (1+r) S, i ≤ d := by
    intro i hi
    have := fi.bound _ (memBigs hi).2
    omega
  have le := Multiset.sum_le_card_nsmul _ _ bd
  rw [smul_eq_mul,mul_comm] at le
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le le
  have zl := firstRoom sz wt eq rp fi hz.symm
  have cp : (smalls 1 S).card+z=d*(bigs (1+r) S).card := by
    rw [oneLow eq,Multiset.card_replicate,←hz]
  have front : rim 1 r z S=paid (1+r) z (bigs (1+r) S) := by
    rw [rim,oneLow eq,paid]
  apply rimJoinL sz wt eq rp (by omega) cp zl ma prev
  · have ee : Fits (d+1) ((d+1)*1+r) (up 1 (inside 1 r z S)) := by
      intro t u tu w
      have g := fi _ _ tu w
      have src : u+d*t=1+r+d := by
        rw [add_mul,one_mul] at w
        omega
      rw [rimSplit zl r,map_add,front] at g
      by_cases tp : 1 ≤ t
      · rw [mpaid tp tu (by have := Nat.le_mul_of_pos_right d tp;rw [Nat.mul_sub,mul_one];omega :
          u+d*(t-1)=1+r) hz.symm] at g
        omega
      have t0 : t=0 := by omega
      subst t
      rw [meter_zero] at g
      omega
    exact ee.descend (by ring)
  rw [front,show (d+1)*1+r=d+(1+r) by omega]
  exact paidRows hz.symm bd _

theorem packedPaidL (sz : S.card=(d+1)*m) (wt : S.sum=((d+1)*t+r)*m)
    (eq : meter t (t+r) S=0) (rp : 0 < r) (rn : r ≤ d) (tp : 0 < t)
    (fi : Fits (d+1) ((d+1)*t+r) S) (ma : Loose S)
    (prev : EarlierL (d+1) m ((d+1)*t+r) S)
    (th : t < h) (hu : h ≤ t+r) (e : S=A+{h}) (da : Decr A)
    (zq : (smalls t S).card+z=d*(bigs (t+r) S).card) :
    Eqm (d+1) m ((d+1)*t+r) S := by
  have le := wholeRoom sz wt eq rp (by omega) zq
  have qle : S.count (t+r+1) ≤ S.count (t+r) := by
    have v := da (t+r) (t+r+1) (by omega) (by omega)
    simp only [e,Multiset.count_add,Multiset.count_singleton]
    split_ifs <;> omega
  have room := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left d qle) z) le
  apply rimJoinL (z:=z) sz wt eq rp tp zq (by omega) ma prev
  · apply Fits.small (by omega)
    intro i hi
    rcases Multiset.mem_add.mp hi with a|a
    · have := Multiset.mem_replicate.mp a
      omega
    have := memCore a
    omega
  apply packedUndo (q:=S.count (t+r+1)) rp
  apply prev
  · by_cases rr : r=1
    · subst r
      have hh : h=t+1 := by omega
      subst h
      exact .inr ⟨rfl,.inl (packedSmaller sz wt eq e da)⟩
    exact .inl (by omega)
  · exact (packedSize eq zq _).1
  · exact (packedSize eq zq _).2
  · exact packedFits (by omega) rp fi _ _
  exact .inl (packedMono (by omega) rp th hu e da room)

theorem atBarrierL (sz : S.card=(d+1)*m) (wt : S.sum=c*m)
    (fi : Fits (d+1) c S) (ma : Loose S) (prev : EarlierL (d+1) m c S)
    (tp : 1 ≤ t) (th : t < h) (hu : h ≤ u) (w : (d+1)*t+u=c+t)
    (eq : meter t u S=0) (e : S=A+{h}) (da : Decr A) :
    Eqm (d+1) m c S := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ u by omega)
  have rp : 0 < r := by omega
  have nc : d+1 < c := by have := Nat.le_mul_of_pos_right (d+1) tp;omega
  have v := fi.atRank (j:=1) (by omega)
  by_cases f0 : curveAt d c S 1=0
  · have er : c=(d+1)*1+(c-(d+1)) := by omega
    unfold curveAt at f0
    rw [show c-d*1=1+(c-(d+1)) by omega] at f0
    rw [er] at wt fi prev ⊢
    exact firstPaidL sz wt f0 (by omega) fi ma prev
  have f1 : 0 < curveAt d c S 1 := by omega
  have et : c=(d+1)*t+r := by omega
  subst c
  have t2 : 2 ≤ t := by
    by_contra! h
    have tv : t=1 := by omega
    subst t
    unfold curveAt at f1
    rw [show (d+1)*1+r-d*1=1+r by omega] at f1
    omega
  obtain ⟨le,sl⟩ := lastOnly fi eq t2 f1 th hu e da
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le sl.le
  exact packedPaidL sz wt eq rp le tp fi ma prev th hu e da hz.symm

theorem noZeroL (mp : 0 < m) (np : 0 < n) (sz : S.card=n*m) (wt : S.sum=c*m)
    (fi : Fits n c S) (ma : Loose S) (prev : EarlierL n m c S)
    (no : S.count 0=0) : Eqm n m c S := by
  have lo : ∀ i∈S, 1 ≤ i := by
    intro i hi
    have := Multiset.count_eq_zero.mp no
    by_contra! h
    exact this (show 0 ∈ S by rwa [show 0=i by omega])
  have count : (down 1 S).card=n*m := by
    rw [down,Multiset.card_map,Multiset.filter_eq_self.mpr lo,sz]
  have clean : up 1 (down 1 S)=S := by
    rw [show up 1 (down 1 S)=Punctured.up 1 (down 1 S) by
      simp only [up,Punctured.up,add_comm 1]]
    exact cleanTail lo
  have eq := congrArg Multiset.sum clean
  rw [up_sum,count,wt,one_mul] at eq
  have nc := Nat.le_of_mul_le_mul_right (show n*m ≤ c*m by omega) mp
  have wt' : (down 1 S).sum=(c-n)*m := by rw [Nat.sub_mul];omega
  have ec : 1*n+(c-n)=c := by omega
  have fi' := Fits.descend (S:=down 1 S) (by rwa [clean]) ec
  have ma' : Loose (down 1 S) := by
    apply ma.trim (a:=1) (k:=c)
    intro i hi
    rw [down_count]
    split
    · rfl
    exact Multiset.count_eq_zero.mpr (fun hm => by have := fi.bound _ hm;omega)
  have g := Eqm.raise 1 (prev (c-n) m _ (.inl (by omega)) count wt' fi' ma')
  rwa [clean,ec] at g

private def TurnL (n : ℕ) : Prop :=
  ∀ (m c : ℕ) (X : Multiset ℕ) (b : ℕ),
    0 < m → 0 < b → b+1 ≤ c → Decr X →
    EarlierL n m c (X+{b+1}+{0}) →
    Eqm n m c (X+{b}+{1}) → Eqm n m c (X+{b+1}+{0})

theorem pivotStepL (step : TurnL (d+1)) (prev : EarlierL (d+1) m c S) :
    RequestL (d+1) m c S := by
  intro sz wt fi ma
  by_cases mp : m=0
  · subst m
    rw [mul_zero] at sz
    exact Eqm.empty sz
  by_cases sm : ∀ i∈S, i ≤ 1
  · exact allSmall sz wt (by omega) sm
  push Not at sm
  by_cases no : S.count 0=0
  · exact noZeroL (by omega) (by omega) sz wt fi ma prev no
  obtain ⟨b,X,ex,dx,bp⟩ := ma.chooseZero sm (by omega)
  have hc : b+1 ≤ c := fi.bound _ (by rw [ex];simp)
  have e : S=X+{0}+{b+1} := ex.trans (add_right_comm _ _ _)
  have xr : Decr (X+{0}) := by
    intro i j ip ij
    have := dx i j ip ij
    simp only [Multiset.count_add,Multiset.count_singleton]
    split_ifs <;> omega
  by_cases ok : ∀ t u : ℕ, 1 ≤ t → t ≤ b → b < u → (d+1)*t+u=c+t → 0 < meter t u S
  · subst S
    apply step _ _ X b (by omega) bp hc dx prev
    apply prev c m (X+{b}+{1})
    · right
      refine ⟨rfl,.inr ⟨rfl,?_⟩⟩
      simp only [Multiset.count_add,Multiset.count_singleton]
      split_ifs <;> omega
    · simpa only [Multiset.card_add,Multiset.card_singleton] using sz
    · simp only [Multiset.sum_add,Multiset.sum_singleton] at wt ⊢
      omega
    · exact fi.decrease ok
    exact dx.stepL bp
  push Not at ok
  obtain ⟨t,u,tp,le,gt,w,fee⟩ := ok
  have zero := le_antisymm fee (fi t u (by omega) w)
  exact atBarrierL sz wt fi ma prev tp (by omega : t < b+1) gt w zero e xr

theorem pivotSolveL (step : TurnL (d+1)) (c m : ℕ) (S : Multiset ℕ) :
    RequestL (d+1) m c S := by
  induction c using Nat.strong_induction_on generalizing m S with
  | h c cs =>
    induction m using Nat.strong_induction_on generalizing S with
    | h m ms =>
      generalize eh : S.count 0=z
      induction z using Nat.strong_induction_on generalizing S with
      | h z zs =>
        apply pivotStepL step
        intro c' m' T h
        rcases h with lt | ⟨rfl,lt|⟨rfl,lt⟩⟩
        · exact cs _ lt m' T
        · exact ms _ lt T
        exact zs _ (by rw [←eh];exact lt) T rfl

theorem byTurnL (step : TurnL (d+1)) (ms : Mono S) (cs : ∀ i∈S, i ≤ c)
    (sz : S.card=(d+1)*m) (wt : S.sum=c*m) : Eqm (d+1) m c S :=
  pivotSolveL step c m S sz wt (monoFits (by omega) ms cs sz wt)
    (.inl (fun _ _ _ hij => ms _ _ hij))

end PivotRows
end EqualRows

-- File JadeCost
open Finset HigherCut Passage Stripe


-- File JadeLevel
open Finset HigherCut Passage Stripe


-- File JadeLadder
open Finset HigherCut Passage Stripe


-- File JadeEnd
open Finset HigherCut Passage Stripe


-- File JadeMinus
open Finset HigherCut Passage Stripe


-- File JadeCap
open Finset HigherCut Passage Stripe


-- File JadeReflect
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

private def Reflected (c : ℕ) (S : Multiset ℕ) : Prop :=
  ∀ i j, i+j=c → S.count i=S.count j

theorem monoReflection (ms : Mono S) (cs : ∀ i∈S, i ≤ c) :
    2*S.sum ≤ c*S.card ∧ (2*S.sum=c*S.card → Reflected c S) := by
  refine Punctured.Flat.induct (b:=0) (X:=S)
    (pred:=fun A => (∀ i∈A, i ≤ c) → 2*A.sum ≤ c*A.card ∧
      (2*A.sum=c*A.card → Reflected c A))
    (by intro i hi;omega) ms (by simp [Reflected]) ?_ cs
  intro k Y _ _ _ _ pk ih hi
  have ck := hi (k-1) (Multiset.mem_add.mpr (Or.inl (Multiset.count_pos.mp
    (by rw [count_D,if_pos (show k-1 < k by omega)];omega))))
  obtain ⟨le,ig⟩ := ih (fun i h => hi i (Multiset.mem_add.mpr (.inr h)))
  rw [Multiset.sum_add,Multiset.card_add,Punctured.dsum,Punctured.dcard,mul_add,mul_add]
  have eq := C_twice k
  have cmp := Nat.mul_le_mul_right k (show k ≤ c+1 by omega)
  rw [add_mul,one_mul] at cmp
  refine ⟨by omega,?_⟩
  intro e i j ij
  have top := Nat.le_of_mul_le_mul_right (show (c+1)*k ≤ k*k by rw [add_mul,one_mul];omega) pk
  rw [Multiset.count_add,Multiset.count_add,ig (by omega) i j ij,count_D,count_D,
    if_pos (by omega : i < k),if_pos (by omega : j < k)]

theorem reflectedPair (rf : Reflected c S) (bd : ∀ i∈S, i ≤ c)
    (sz : S.card=2*m) : Eqm 2 m c S := by
  induction m generalizing S with
  | zero => exact Eqm.empty (by omega)
  | succ m ih =>
    have ne : S ≠ 0 := by intro e;rw [e,Multiset.card_zero] at sz;omega
    obtain ⟨i,hi,lo⟩ := Multiset.exists_min_image (fun x => x) ne
    have le := bd i hi
    let j := c-i
    have ij : i+j=c := by unfold j;omega
    have p : j∈S := Multiset.count_pos.mp (by rw [←rf i j ij];exact Multiset.count_pos.mpr hi)
    obtain ⟨A,ea⟩ := exists_add_of_le (Multiset.singleton_le.mpr hi)
    have ja : j∈A := by
      by_cases ji : i=j
      · have al : ∀ x∈S,i=x := by
          intro x hx
          have b := bd x hx
          have y : c-x∈S := Multiset.count_pos.mp (by
            rw [←rf x _ (Nat.add_sub_of_le b)]
            exact Multiset.count_pos.mpr hx)
          have v : i ≤ x := lo x hx
          have w : i ≤ c-x := lo _ y
          omega
        have ca := Multiset.count_eq_card.mpr al
        rw [sz,ea,Multiset.count_add,Multiset.count_singleton,if_pos rfl] at ca
        rw [←ji]
        exact Multiset.count_pos.mp (by omega)
      rw [ea,Multiset.mem_add,Multiset.mem_singleton] at p
      exact p.resolve_left (by omega)
    obtain ⟨T,et⟩ := exists_add_of_le (Multiset.singleton_le.mpr ja)
    rw [et] at ea
    rw [ea,Multiset.card_add,Multiset.card_add,Multiset.card_singleton,
      Multiset.card_singleton] at sz
    have ht : Reflected c T := by
      intro a b ab
      have g := rf a b ab
      simp only [ea,Multiset.count_add,Multiset.count_singleton] at g
      split_ifs at g <;> omega
    specialize ih ht (fun x h => bd _ (by rw [ea];simp [h])) (by omega)
    have row : Eqm 2 1 c ({i}+{j}) :=
      Eqm.single (by simp) (by rwa [Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton])
    rw [ea,show ({i}:Multiset ℕ)+({j}+T)=T+({i}+{j}) by ac_rfl]
    exact ih.glue row

theorem twoSlots (ms : Mono S) (cs : ∀ i∈S, i ≤ c)
    (sz : S.card=2*m) (wt : S.sum=c*m) : Eqm 2 m c S := by
  have e : 2*S.sum=c*S.card := by rw [wt,sz];ring
  exact reflectedPair ((monoReflection ms cs).2 e) cs sz

end PivotRows
end EqualRows

-- File JadeGoal
open Finset HigherCut Passage Stripe

namespace EqualRows
open HigherCut.Punctured (Mono Below Full)
variable {a b d n m k q L G F r t T e h i j l v x y u w z f s p g c N P U B R : ℕ}
    {X Y Z S H V A I J : Multiset ℕ}

namespace PivotRows
open HigherCut.Punctured (down down_count down_add)

open OMA.S_finance_monotone_count_vector_blocks

theorem officialOfEqm (solve : ∀ n : ℕ, 3 ≤ n → ∀ (m c : ℕ) (S : Multiset ℕ),
    Mono S → (∀ i∈S, i ≤ c) → S.card=n*m → S.sum=c*m → Eqm n m c S) :
    OMA.R_finance_monotone_count_vector_blocks_R3.H1 := by
  intro n K m c hn _ _ kc y hm size w
  have mono : Mono (countMultiset K y) := Passage.input_falls hm
  have cs : ∀ i∈countMultiset K y, i ≤ c :=
    fun i hi => (Rail.mem_counts.mp hi).1.trans kc
  have ca := (Rail.mass K y).trans size
  have we := (Rail.weight K y).trans w
  have eq : Eqm n m c (countMultiset K y) := by
    by_cases two : n=2
    · subst n
      exact twoSlots mono cs ca we
    exact solve _ (by omega) _ _ _ mono cs ca we
  obtain ⟨B,hB,e⟩ := eq
  refine ⟨B,fun i => ⟨(hB i).1,?_,(hB i).2⟩,e⟩
  intro x hx
  have mem : x∈∑ j, B j := Multiset.mem_sum.mpr ⟨i,mem_univ _,hx⟩
  rw [e] at mem
  exact (Rail.mem_counts.mp mem).1

theorem officialTurnL (step : ∀ n, 3 ≤ n → TurnL n) :
    OMA.R_finance_monotone_count_vector_blocks_R3.H1 := by
  apply officialOfEqm
  intro n hn m c S ms cs sz wt
  obtain _|d := n
  · omega
  exact byTurnL (step _ hn) ms cs sz wt

end PivotRows
end EqualRows

end

theorem main : H1 → H2 → OMA.R_finance_monotone_count_vector_blocks_R3.H1 := by
  intro h1 h2
  apply EqualRows.PivotRows.officialTurnL
  intro n hn m c X b hm hb hc dx _ sol
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h
    exact h1 m c b hm hb hc X dx sol
  · exact h2 n m c b h hm hb hc X dx sol

end OMA.R_finance_monotone_count_vector_blocks_R3_H1_R2
