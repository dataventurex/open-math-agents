import OMAReductions.R_oeis_a384275_R1_H2_R1_H1_R2

/-!
# An unconditional bound for fixed points of A384275

Scott R. Shannon asked whether the only fixed points are 1, 2 and 9
in https://oeis.org/A384275. The project statement credits Sudharsan
Rajendiran.

This proof establishes that a fixed point at index n ≥ 4 must have both n
and the first missing positive even number X immediately before it below
2^54. It leaves the bounded case open.

## Prior work

The proof imports the finite reduction in this batch, which builds on
the merged reduction by @ZedingZhang (PR 249273) and its first-multiple
semiprime theorem. That reduction credits
@vidvudsc (PR 229270) and @fundedkaizen (PR 163840) for the sequence
infrastructure. The crossing argument, pairing of prime steps with adjacent
descents, and estimates for the numbers of high values build on the work
of @HMunns9526 in PRs 378711 and 378871. The prime interval estimate there
also motivated the use of the coefficient binom(3m,m) below.

## Outline

We only need to describe primes larger than the square root of the
threshold. A second multiple can have cofactor 4 in our estimates.
The height induction in chargeRaw bounds the simultaneous cost of many
different prime factors at a single threshold. Two adjacent intervals of
equal length then constrain all sufficiently late multiples of twice the
least prime divisor of n. The packing estimate counts a common charge at
most once per distinct prime divisor. It forces a contradiction whenever
X is at least 2^54 and exceeds n by more than X divided by 5e, where e
is the binary digit count of X.

The final sections count omitted primes and high ordinary terms, including
the case of an even hole below the counting threshold. The weighted binomial
estimate proves the required deficit without computing any sequence prefix.
-/
namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

noncomputable def V (i : ℕ) := (terms i).headD 0

def Past (i r : ℕ) : Prop := ∃ x ∈ (terms i).tail, r ∣ x

theorem initV : V 0 = 4 := rfl
theorem grow (i : ℕ) : terms (i+1) = V (i+1) :: terms i := rfl
theorem back (i : ℕ) : (terms (i+1)).tail = terms i := rfl

theorem current (i : ℕ) : V i ∈ terms i := by
  cases i with
  | zero => change 4 ∈ [4,2,1]; simp
  | succ i => rw [grow]; simp

theorem earlier {x i j : ℕ} (h : i ≤ j) (mem : x ∈ terms i) : x ∈ terms j := by
  induction h with
  | refl => exact mem
  | step _ ih => rw [grow]; exact List.mem_cons_of_mem _ ih

theorem locate {x i : ℕ} (mem : x ∈ terms i) (large : 2 < x) :
    ∃ j ≤ i, V j = x := by
  induction i with
  | zero =>
    change x ∈ [4,2,1] at mem
    simp at mem
    exact ⟨0,le_rfl,by rw [initV]; omega⟩
  | succ i ih =>
    rw [grow, List.mem_cons] at mem
    rcases mem with eq | used
    · exact ⟨i+1,le_rfl,eq.symm⟩
    obtain ⟨j,ji,eq⟩ := ih used
    exact ⟨j,by omega,eq⟩

theorem pastTwo (i : ℕ) : Past i 2 := by
  cases i with
  | zero => exact ⟨2,by decide,dvd_rfl⟩
  | succ i => exact ⟨2,earlier (Nat.zero_le i) (by decide : 2 ∈ terms 0),dvd_rfl⟩

theorem gcdShare {x y r : ℕ} (rp : r.Prime) (xp : 0 < x)
    (dx : r ∣ x) (dy : r ∣ y) : 1 < x.gcd y :=
  lt_of_lt_of_le rp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y xp) (Nat.dvd_gcd dx dy))

theorem greedyAux {i x : ℕ} (pos : 0 < x) (fresh : x ∉ terms i)
    (a : 1 < x.gcd (V i)) (b : ∃ t ∈ (terms i).tail, 1 < x.gcd t) :
    V (i+1) ≤ x := by
  change next (terms i) ≤ x
  exact Nat.sInf_le (s := {m | 0 < m ∧ m ∉ terms i ∧ 1 < m.gcd (V i) ∧
    ∃ w ∈ (terms i).tail, 1 < m.gcd w}) ⟨pos,fresh,a,b⟩

theorem greedy {i x r s : ℕ} (pos : 0 < x) (fresh : x ∉ terms i)
    (rp : r.Prime) (dx : r ∣ x) (dh : r ∣ V i)
    (sp : s.Prime) (sx : s ∣ x) (past : Past i s) : V (i+1) ≤ x := by
  obtain ⟨t,mt,dt⟩ := past
  exact greedyAux pos fresh (gcdShare rp pos dx dh) ⟨t,mt,gcdShare sp pos sx dt⟩

theorem evMove {i x r : ℕ} (pos : 0 < x) (fresh : x ∉ terms i)
    (ev : 2 ∣ x) (rp : r.Prime) (dx : r ∣ x) (dh : r ∣ V i) : V (i+1) ≤ x :=
  greedy pos fresh rp dx dh Nat.prime_two ev (pastTwo _)

theorem rules {i : ℕ} (hi : 1 < V i) :
    0 < V (i+1) ∧ V (i+1) ∉ terms i ∧ 1 < (V (i+1)).gcd (V i) ∧
    ∃ w ∈ (terms i).tail, 1 < (V (i+1)).gcd w := by
  have bounded (L : List ℕ) : ∃ d, ∀ x ∈ L, x < d := by
    induction L with
    | nil => exact ⟨1,by simp⟩
    | cons a l ih =>
      obtain ⟨d,h⟩ := ih
      refine ⟨a+d+1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with eq | mem
      · omega
      · have := h _ mem; omega
  obtain ⟨d,h⟩ := bounded (terms i)
  let y := (V i)*(2*d)
  have dp := h _ (current i)
  have lower : 2*d ≤ y := Nat.le_mul_of_pos_left _ (by omega)
  have yp : 0 < y := by omega
  obtain ⟨w,wm,wd⟩ := pastTwo i
  have y2 : 2 ∣ y := dvd_mul_of_dvd_right (dvd_mul_right 2 d) _
  exact Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ terms i ∧ 1 < m.gcd (V i) ∧
    ∃ z ∈ (terms i).tail, 1 < m.gcd z}) ⟨y,yp,fun hy => by have := h _ hy; omega,
    by rw [Nat.gcd_eq_right (dvd_mul_right (V i) (2*d))]; exact hi,
    w,wm,gcdShare Nat.prime_two yp y2 wd⟩

theorem gtOne (i : ℕ) : 1 < V i := by
  induction i with
  | zero => rw [initV]; decide
  | succ i ih =>
    obtain ⟨p,_,h,_⟩ := rules ih
    exact h.trans_le (Nat.le_of_dvd p (Nat.gcd_dvd_left _ _))

theorem unused (i : ℕ) : V (i+1) ∉ terms i := (rules (gtOne i)).2.1

theorem future {i j : ℕ} (lt : i < j) : V j ∉ terms i := by
  cases j with
  | zero => omega
  | succ j => exact fun m => unused j (earlier (Nat.le_of_lt_succ lt) m)

theorem uniqueV : Function.Injective V := by
  intro i j eq
  rcases lt_trichotomy i j with ij | e | ji
  · exact (future ij (eq ▸ current i)).elim
  · exact e
  · exact (future ji (eq.symm ▸ current j)).elim

theorem fixedMiss {n : ℕ} (hn : 4 ≤ n) (eq : a n = n) : n ∉ terms (n-4) := by
  have len (i : ℕ) : (terms i).length = i+3 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [grow,List.length_cons,ih]
  obtain ⟨j,rfl⟩ : ∃ j, n = j+4 := ⟨n-4,by omega⟩
  have ind : a (j+4) = V (j+1) := by
    unfold a
    rw [List.getD_reverse _ (by rw [len]; omega),len,
      show j+4+3-1-(j+4-1)=3 by omega]
    rfl
  have e := ind.symm.trans eq
  rw [show j+4-4=j by omega]
  exact e ▸ unused j

theorem bridge {x y : ℕ} (h : 1 < x.gcd y) :
    ∃ r, r.Prime ∧ r ∣ x ∧ r ∣ y := by
  obtain ⟨r,rp,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  exact ⟨r,rp,d.trans (Nat.gcd_dvd_left _ _),d.trans (Nat.gcd_dvd_right _ _)⟩

theorem priorLabel {i p : ℕ} (pp : p.Prime) (dp : p ∣ V i)
    (no : ¬Past i p) :
    ∃ q, q.Prime ∧ q < p ∧ V i = p*q ∧ Past i q ∧
    ∀ j, 0 < j → j < p → j*q ∈ (terms i).tail := by
  cases i with
  | zero =>
    have d : p ∣ 2*2 := dp
    have e := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp ((pp.dvd_mul.mp d).elim id id)
    exact (no (e.symm ▸ pastTwo _)).elim
  | succ i =>
    have fresh (x : ℕ) (m : x ∈ terms i) (d : p ∣ x) : False := no ⟨x,m,d⟩
    obtain ⟨q,hq,l,e,dq,_,h⟩ := ShannonPrimeIndex.first_prime_semiprime pp fresh dp
    exact ⟨q,hq,l,e,⟨V i,current i,dq⟩,h⟩

theorem oldAtMin (i : ℕ) : Past i (V i).minFac := by
  by_contra no
  obtain ⟨q,pq,lt,eq,_⟩ := priorLabel
    (Nat.minFac_prime (ne_of_gt (gtOne i))) (Nat.minFac_dvd _) no
  have dq : q ∣ V i := eq.symm ▸ dvd_mul_left _ _
  exact (not_lt_of_ge (Nat.minFac_le_of_dvd pq.two_le dq)) lt

theorem evenOld {i p : ℕ} (pp : p.Prime) (dp : p ∣ V i)
    (ev : 2 ∣ V i) (big : 2*p < V i) : Past i p := by
  by_contra no
  obtain ⟨q,hq,_,eq,_⟩ := priorLabel pp dp no
  have ne : p ≠ 2 := fun e => no (e.symm ▸ pastTwo _)
  rw [eq] at ev big
  rcases Nat.prime_two.dvd_mul.mp ev with a | b
  · exact ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp a).symm
  · have two := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp b
    rw [←two,Nat.mul_comm] at big
    omega

/-- A primorial estimate for primes above the chosen numerical cutoff. -/
theorem piSmall {x : ℕ} (big : 2^27 ≤ x) : 9*x.primeCounting ≤ x := by
  let A := x.primesLE.filter (fun p => 2^20 ≤ p)
  have lower : (2^20)^A.card ≤ ∏ p ∈ A, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (by intros; omega)
    exact fun p hp => (mem_filter.mp hp).2
  have upper : (∏ p ∈ A, p) ≤ 4^x := by
    refine le_trans ?_ (primorial_le_four_pow x)
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_lt.le)
  have exp := lower.trans upper
  rw [← pow_mul,show (4:ℕ) = 2^2 by decide,←pow_mul] at exp
  have l := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp exp
  have part := Finset.card_filter_add_card_filter_not (s:=x.primesLE) (fun p => 2^20 ≤ p)
  have sub : (x.primesLE.filter (fun p => ¬2^20 ≤ p)) ⊆ range (2^20) :=
    fun p hp => mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  have count := card_le_card sub
  rw [card_range] at count
  rw [Nat.primesLE_card_eq_primeCounting] at part
  unfold A at *
  omega

noncomputable def up (b t : ℕ) :=
  (range t).filter (fun i => V i ≤ b ∧ b < V (i+1))

noncomputable def down (b t : ℕ) :=
  (range t).filter (fun i => b < V i ∧ V (i+1) ≤ b)

theorem flow {b : ℕ} (hb : 4 ≤ b) (t : ℕ) :
    (up b t).card = (down b t).card + if b < V t then 1 else 0 := by
  unfold up down
  induction t with
  | zero => simp [initV,not_lt_of_ge hb]
  | succ t ih =>
    rw [range_add_one, filter_insert, filter_insert]
    have no (P : ℕ → Prop) [DecidablePred P] : t ∉ (range t).filter P :=
      fun h => (Nat.lt_irrefl _) (mem_range.mp (mem_filter.mp h).1)
    split_ifs at ih ⊢ <;> try simp only [card_insert_of_notMem (no _)]
    all_goals omega

theorem upFresh {b t i j : ℕ} (hi : i ∈ up b t) (hj : j ∈ up b t)
    (lt : i < j) : (V i).minFac ≠ (V j).minFac := by
  intro same
  have hp := Nat.minFac_prime (ne_of_gt (gtOne i))
  have dj : (V i).minFac ∣ V j := same.symm ▸ Nat.minFac_dvd (V j)
  have small := greedy (by have := gtOne j; omega : 0 < V j)
    (future lt) hp dj (Nat.minFac_dvd _) hp dj (oldAtMin i)
  exact (not_lt_of_ge (small.trans (mem_filter.mp hj).2.1)) (mem_filter.mp hi).2.2

theorem upCount {b t X : ℕ} (T : Finset ℕ) (sub : T ⊆ up b t)
    (bound : ∀ i ∈ T, (V i).minFac ≤ X) : T.card ≤ X.primeCounting := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn (fun i => (V i).minFac)
  · intro i h
    exact Nat.mem_primesLE.mpr ⟨bound _ h,Nat.minFac_prime (ne_of_gt (gtOne i))⟩
  · intro i hi j hj eq
    rcases lt_trichotomy i j with ij | e | ji
    · exact (upFresh (sub hi) (sub hj) ij eq).elim
    · exact e
    · exact (upFresh (sub hj) (sub hi) ji eq.symm).elim

theorem smallerShown {p i x r : ℕ} (xp : 2 < p)
    (missing : ∀ z ∈ terms i, ¬p ∣ z) (mem : x ∈ terms i) (rp : r.Prime) (dx : r ∣ x) :
    r < p := by
  induction i generalizing x with
  | zero =>
    change x ∈ [4,2,1] at mem
    simp at mem
    rcases mem with rfl | rfl | rfl
    · have h : r ∣ 2*2 := dx
      have := Nat.le_of_dvd (by decide : 0 < 2) ((rp.dvd_mul.mp h).elim id id)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) dx; omega
    · have := Nat.le_of_dvd (by decide : 0 < 1) dx; omega
  | succ i ih =>
    have prev (z : ℕ) (m : z ∈ terms i) := missing z (earlier (by omega : i ≤ i+1) m)
    rw [grow,List.mem_cons] at mem
    rcases mem with e | old
    · subst x
      by_cases was : Past (i+1) r
      · obtain ⟨z,hz,dz⟩ := was
        exact ih prev hz dz
      obtain ⟨q,_,_,_,_,many⟩ := priorLabel rp dx was
      rcases lt_trichotomy r p with lt | eq | gt
      · exact lt
      · exact (missing _ (current _) (eq ▸ dx)).elim
      · exact (prev _ (many p (by omega) gt) (dvd_mul_right _ _)).elim
    · exact ih prev old dx

theorem noHighBefore {s t : ℕ} (large : 2 < s) (fresh : ∀ z ∈ terms t, ¬ s ∣ z) :
    ((down (2*s) (t+1)).image V).card ≤ s.primeCounting := by
  have bound : (up (2*s) (t+1)).card ≤ s.primeCounting := by
    refine upCount _ (Subset.refl _) ?_
    intro i hi
    have it := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    exact (smallerShown large fresh (earlier it (current i))
      (Nat.minFac_prime (ne_of_gt (gtOne i))) (Nat.minFac_dvd _)).le
  have bal := flow (b:=2*s) (by omega) (t+1)
  exact card_image_le.trans (by omega)

theorem highMem {s t y : ℕ} (large : 2 < s) (fresh : ∀ z ∈ terms t, ¬ s ∣ z)
    (mem : y ∈ terms t) (hi : 2*s < y) (ev : 2 ∣ y) :
    y ∈ (down (2*s) (t+1)).image V := by
  obtain ⟨i,it,eq⟩ := locate mem (by omega)
  subst y
  have no : 2*s ∉ terms i :=
    fun h => fresh _ (earlier it h) (dvd_mul_left s 2)
  have ret := evMove (by omega : 0 < 2*s) no (dvd_mul_right 2 _)
    Nat.prime_two (dvd_mul_right 2 _) ev
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega), hi,ret⟩,rfl⟩

theorem firstDouble {s t : ℕ} (big : 2^27 ≤ s) (sp : s.Prime)
    (fresh : ∀ z ∈ terms t, ¬ s ∣ z) (ds : s ∣ V (t+1)) :
    V (t+1) = 2*s := by
  have no : ¬Past (t+1) s := fun ⟨x,h,d⟩ => fresh x h d
  obtain ⟨q,hq,_,eq,_,many⟩ := priorLabel sp ds no
  by_cases two : q=2
  · rw [eq,two,Nat.mul_comm]
  have three : 3 ≤ q := by have := hq.two_le; omega
  let J := Icc (s/3+1) ((s-1)/2)
  have sub : J.image (fun i => (2*i)*q) ⊆ (down (2*s) (t+1)).image V := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    have lower := Nat.mul_le_mul_left (2*i) three
    exact highMem (by omega) fresh (many (2*i) (by omega) (by omega))
      (by omega) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have inj : Function.Injective (fun i => (2*i)*q) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.mul_right_cancel hq.pos h)
  have size := (card_le_card sub).trans (noHighBefore (by omega) fresh)
  rw [card_image_of_injective _ inj,Nat.card_Icc] at size
  have := piSmall big
  omega

theorem gapAfterDouble {s t : ℕ} (big : 2^27 ≤ s)
    (fresh : ∀ z ∈ terms t, ¬ s ∣ z) (eq : V (t+1) = 2*s) :
    V (t+1+1) < 3*s := by
  by_contra! contra
  let J := Icc (s+1) ((3*s-1)/2)
  have sub : J.image (fun i => 2*i) ⊆ (down (2*s) (t+1)).image V := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    apply highMem (by omega) fresh _ (by omega) (dvd_mul_right _ _)
    by_contra miss
    have missing : 2*i ∉ terms (t+1) := by
      rw [grow,List.mem_cons,eq,not_or]; exact ⟨by omega,miss⟩
    have ev : 2 ∣ V (t+1) := eq.symm ▸ dvd_mul_right _ _
    have := evMove (by omega) missing (dvd_mul_right _ _) Nat.prime_two (dvd_mul_right _ _) ev
    omega
  have inj : Function.Injective (fun i => 2*i) := by intros i j h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have size := (card_le_card sub).trans (noHighBefore (by omega) fresh)
  rw [card_image_of_injective _ inj,Nat.card_Icc] at size
  have := piSmall big
  omega

end ShannonPacking

namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

theorem tailUnless {i x : ℕ} (mem : x ∈ terms i) (ne : V i ≠ x) :
    x ∈ (terms i).tail := by
  cases i with
  | zero =>
    change x ∈ [4,2,1] at mem
    change x ∈ [2,1]
    simp at mem ⊢
    rw [initV] at ne
    omega
  | succ i =>
    rw [grow,List.mem_cons] at mem
    exact mem.resolve_left (Ne.symm ne)

theorem shownDouble {s x i : ℕ} (big : 2^27 ≤ s) (sp : s.Prime)
    (dx : s ∣ x) (mem : x ∈ terms i) : 2*s ∈ terms i := by
  induction i generalizing x with
  | zero =>
    change x ∈ [4,2,1] at mem
    simp at mem
    have := Nat.le_of_dvd (by omega : 0 < x) dx
    omega
  | succ i ih =>
    by_cases has : ∃ z ∈ terms i, s ∣ z
    · obtain ⟨z,m,d⟩ := has
      exact earlier (by omega : i ≤ i+1) (ih d m)
    have fresh (z : ℕ) (m : z ∈ terms i) (d : s ∣ z) : False := has ⟨z,m,d⟩
    rw [grow,List.mem_cons] at mem
    rcases mem with eq | used
    · have h := firstDouble big sp fresh (eq ▸ dx : s ∣ V (i+1))
      exact h ▸ current (i+1)
    · exact (fresh _ used dx).elim

theorem evEarlier {i y r : ℕ} (yp : 0 < y) (ev : 2 ∣ y)
    (rp : r.Prime) (dy : r ∣ y) (dh : r ∣ V i) (small : y < V (i+1)) :
    y ∈ terms i := by
  by_contra miss
  exact (not_lt_of_ge (evMove yp miss ev rp dy dh)) small

theorem largeStepOld {r i : ℕ} (rp : r.Prime) (dh : r ∣ V i)
    (large : 4*r < V (i+1)) : Past i r := by
  have pos := rp.pos
  have two := evEarlier (by omega : 0 < 2*r) (dvd_mul_right 2 r)
    rp (dvd_mul_left r 2) dh (by omega)
  have four := evEarlier (by omega : 0 < 4*r) (by omega : 2 ∣ 4*r)
    rp (dvd_mul_left r 4) dh large
  by_cases e : V i = 2*r
  · exact ⟨4*r,tailUnless four (by omega),dvd_mul_left r 4⟩
  · exact ⟨2*r,tailUnless two e,dvd_mul_left r 2⟩

theorem separated {s i : ℕ} (big : 2^27 ≤ s) (sp : s.Prime)
    (ds : s ∣ V (i+1)) (ne : V (i+1) ≠ 2*s)
    (old : ∀ j, j ≤ i → s ∣ V j → V j = 2*s) : ¬ s ∣ V i := by
  intro dh
  have head := old i le_rfl dh
  cases i with
  | zero => rw [initV] at head; omega
  | succ i =>
    have fresh (z : ℕ) (m : z ∈ terms i) (d : s ∣ z) : False :=
      unused i (head.symm ▸ shownDouble big sp d m)
    have small := gapAfterDouble big fresh head
    obtain ⟨c,eq⟩ := ds
    have clt : c < 3 := Nat.lt_of_mul_lt_mul_left
      (show s*c < s*3 by rw [←eq,Nat.mul_comm s 3]; exact small)
    have n0 : c ≠ 0 := by
      intro h; rw [h,Nat.mul_zero] at eq
      have := gtOne (i+1+1); omega
    have n2 : c ≠ 2 := by
      intro h; rw [h,Nat.mul_comm] at eq; exact ne eq
    rw [show c=1 by omega,Nat.mul_one] at eq
    obtain ⟨z,m,g⟩ := (rules (gtOne (i+1))).2.2.2
    rw [eq] at g
    obtain ⟨p,hp,d,dz⟩ := bridge g
    have ep := (Nat.prime_dvd_prime_iff_eq hp sp).mp d
    exact fresh z m (ep ▸ dz)

/-- A sufficiently large prime appears immediately after its second multiple. -/
theorem secondArc {s i : ℕ} (big : 2^27 ≤ s) (sp : s.Prime)
    (ds : s ∣ V (i+1)) (ne : V (i+1) ≠ 2*s)
    (old : ∀ j, j ≤ i → s ∣ V j → V j = 2*s) :
    ∃ c, ((c.Prime ∧ 2 < c) ∨ c = 4) ∧ V (i+1) = c*s ∧ V (i+1+1) = s := by
  have sep := separated big sp ds ne old
  obtain ⟨r,rp,d,dh⟩ := bridge (rules (gtOne i)).2.2.1
  have nr : r ≠ s := fun e => sep (e ▸ dh)
  have shown := shownDouble big sp ds (current _)
  rw [grow,List.mem_cons] at shown
  have oldS : Past i s := ⟨2*s,tailUnless (shown.resolve_left (Ne.symm ne))
    (fun e => sep (e.symm ▸ dvd_mul_left s 2)),dvd_mul_left s 2⟩
  obtain ⟨c,eq⟩ := ds
  have dc : r ∣ c := (rp.dvd_mul.mp (eq ▸ d)).resolve_left
    (fun h => nr ((Nat.prime_dvd_prime_iff_eq rp sp).mp h))
  have cp : 0 < c := by
    by_contra! h
    rw [show c = 0 by omega,Nat.mul_zero] at eq
    have := gtOne (i+1); omega
  have le : r ≤ c := Nat.le_of_dvd cp dc
  have mult : ((c.Prime ∧ 2 < c) ∨ c = 4) ∧ (c = r ∨ (r = 2 ∧ c = 4)) := by
    by_cases two : r=2
    · rw [two] at dh dc
      have fourMiss : 4*s ∉ terms i := by
        intro h
        obtain ⟨j,hj,e⟩ := locate h (by omega)
        have := old j hj (e.symm ▸ dvd_mul_left s 4)
        omega
      have bound := evMove (by omega) fourMiss (by omega) Nat.prime_two (by omega) dh
      have cl : c ≤ 4 := Nat.le_of_mul_le_mul_left
        (show s*c ≤ s*4 by rw [←eq,Nat.mul_comm s 4]; exact bound) sp.pos
      have c4 : c=4 := by
        by_contra nn
        have c2 : c=2 := by omega
        exact ne (by rw [eq,c2,Nat.mul_comm])
      exact ⟨Or.inr c4,Or.inr ⟨two,c4⟩⟩
    have rt : 2 < r := by have := rp.two_le; omega
    have nm : s*r ∉ terms i := by
      intro h
      have lower : s*2 < s*r := Nat.mul_lt_mul_of_pos_left rt sp.pos
      obtain ⟨j,hj,e⟩ := locate h (by omega)
      have := old j hj (e.symm ▸ dvd_mul_right _ _)
      omega
    have upper := greedy (Nat.mul_pos sp.pos rp.pos) nm rp (dvd_mul_left _ _) dh
      sp (dvd_mul_right _ _) oldS
    have ec := le_antisymm (Nat.le_of_mul_le_mul_left (eq ▸ upper) sp.pos) le
    exact ⟨Or.inl (ec.symm ▸ And.intro rp rt),Or.inl ec⟩
  have ed : V (i+1) = c*s := by rw [eq,Nat.mul_comm]
  have c2 : 2 < c := by rcases mult.1 with h | h <;> omega
  have oldR := largeStepOld rp dh (by
    rw [ed]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ le)
      (by rw [Nat.mul_comm c s]; exact Nat.mul_lt_mul_of_pos_right (by omega) cp))
  have all (y : ℕ) (yp : 0 < y) (sy : y < V (i+1)) (dy : r ∣ y) : y ∈ terms i := by
    by_contra miss
    exact (not_lt_of_ge (greedy yp miss rp dy dh rp dy oldR)) sy
  have sm : s < V (i+1) := by
    rw [ed]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < c) sp.pos
  have missing : s ∉ terms (i+1) := by
    rw [grow,List.mem_cons,not_or]
    refine ⟨sm.ne,?_⟩
    intro h
    obtain ⟨j,hj,e⟩ := locate h (by omega)
    have := old j hj (e.symm ▸ dvd_rfl)
    omega
  have next := greedy sp.pos missing sp dvd_rfl (eq.symm ▸ dvd_mul_right s c) sp dvd_rfl
    (show Past (i+1) s from ⟨2*s,shown.resolve_left (Ne.symm ne),dvd_mul_left s 2⟩)
  refine ⟨c,mult.1,ed,?_⟩
  obtain ⟨u,hp,du,db⟩ := bridge (rules (gtOne (i+1))).2.2.1
  have vp := gtOne (i+1+1)
  rw [ed] at db
  rcases hp.dvd_mul.mp db with a | b
  · have ur : u=r := by
      apply (Nat.prime_dvd_prime_iff_eq hp rp).mp
      rcases mult.2 with e | ⟨e,f⟩
      · exact e ▸ a
      · rw [f] at a
        rw [e]
        exact (hp.dvd_mul.mp (show u ∣ 2*2 from a)).elim id id
    have m := all _ (by omega : 0 < V (i+1+1)) (by omega) (ur ▸ du)
    exact (unused (i+1) (earlier (by omega : i ≤ i+1) m)).elim
  · have us := (Nat.prime_dvd_prime_iff_eq hp sp).mp b
    exact le_antisymm next (Nat.le_of_dvd (by omega) (us ▸ du))

theorem primeProfile {k s : ℕ} (big : 2^27 ≤ s) (sp : s.Prime) (val : V k = s) :
    ∃ i c, k = i+2 ∧ ((c.Prime ∧ 2 < c) ∨ c = 4) ∧ V (i+1) = c*s ∧
      V (k+1) ≤ 4*s ∧ (c ≠ 3 → V (k+1) ≤ 3*s) ∧ (c = 3 → V (k+1) = 4*s) := by
  classical
  have someJ : ∃ j, s ∣ V j ∧ V j ≠ 2*s :=
    ⟨k,by rw [val],by omega⟩
  let j := Nat.find someJ
  have dj : s ∣ V j := (Nat.find_spec someJ).1
  have ne : V j ≠ 2*s := (Nat.find_spec someJ).2
  have nz : 0 < j := by
    by_contra! h
    rw [show j=0 by omega,initV] at dj
    have := Nat.le_of_dvd (by decide : 0 < 4) dj
    omega
  obtain ⟨i,ei⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  have old (t : ℕ) (ti : t ≤ i) (dt : s ∣ V t) : V t = 2*s := by
    by_contra bad
    exact Nat.find_min someJ (show t < j by omega) ⟨dt,bad⟩
  rw [ei] at dj ne
  obtain ⟨c,type,prev,v⟩ := secondArc big sp dj ne old
  have e := uniqueV (val.trans v.symm)
  subst k
  have cs : 3 ≤ c := by rcases type with h | h <;> omega
  have newV (d : ℕ) (ld : 3 ≤ d) (dc : d ≠ c) :
      d*s ∉ terms (i+1+1) := by
    have gt := Nat.mul_le_mul_right s ld
    have ds : d*s ≠ c*s := fun h => dc (Nat.mul_right_cancel sp.pos h)
    rw [grow,List.mem_cons,grow,List.mem_cons,v,prev]
    rintro (a | b | m)
    · omega
    · exact ds b
    obtain ⟨t,ti,et⟩ := locate m (by omega)
    have := old t ti (et.symm ▸ dvd_mul_left s d)
    omega
  have oldS : Past (i+1+1) s := ⟨V (i+1),current _,dj⟩
  have hi (d : ℕ) (ld : 3 ≤ d) (dc : d ≠ c) : V (i+1+1+1) ≤ d*s :=
    greedy (Nat.mul_pos (by omega) sp.pos) (newV d ld dc) sp (dvd_mul_left s d)
      (by rw [v]) sp (dvd_mul_left s d) oldS
  have three (nc : c ≠ 3) := hi 3 le_rfl (Ne.symm nc)
  have four : V (i+1+1+1) ≤ 4*s := by
    by_cases h : c=3
    · exact hi 4 (by decide) (by omega)
    · have := three h; omega
  refine ⟨i,c,rfl,type,prev,four,three,?_⟩
  intro c3
  obtain ⟨r,rp,d,dh⟩ := bridge (rules (gtOne (i+1+1))).2.2.1
  rw [v] at dh
  have eq := (Nat.prime_dvd_prime_iff_eq rp sp).mp dh
  subst r
  obtain ⟨u,eu⟩ := d
  have le : u ≤ 4 := Nat.le_of_mul_le_mul_left
    (show s*u ≤ s*4 by rw [←eu,Nat.mul_comm s 4]; exact four) sp.pos
  have pos := gtOne (i+1+1+1)
  have no := unused (i+1+1)
  have us : s ∈ terms (i+1+1) := v ▸ current (i+1+1)
  have two := shownDouble big sp dvd_rfl us
  have th : 3*s ∈ terms (i+1+1) := by
    rw [c3] at prev
    exact earlier (by omega : i+1 ≤ i+1+1) (prev ▸ current _)
  interval_cases u <;> simp only [Nat.mul_comm s,Nat.zero_mul,Nat.one_mul] at eu <;> first
  | omega
  | exact (no (eu.symm ▸ us)).elim
  | exact (no (eu.symm ▸ two)).elim
  | exact (no (eu.symm ▸ th)).elim

end ShannonPacking

namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

def run (b H d : ℕ) := Icc (b/d+1) ((b+H)/d)

theorem runInside {b H d u : ℕ} (dp : 0 < d) (hu : u ∈ run b H d) :
    b < d*u ∧ d*u ≤ b+H := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hu
  rw [Nat.mul_comm]
  exact ⟨(Nat.div_lt_iff_lt_mul dp).mp lo,(Nat.le_div_iff_mul_le dp).mp hi⟩

theorem runLower (b H : ℕ) {d : ℕ} (dp : 0 < d) :
    H ≤ d*((run b H d).card+1) := by
  have large := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self ((b+H)/d))
  have small := Nat.div_mul_le_self b d
  have y : (b+H)/d+1 ≤ b/d + ((run b H d).card+1) := by
    unfold run; rw [Nat.card_Icc]; omega
  have hi := large.trans_le (Nat.mul_le_mul_right d y)
  rw [Nat.add_mul, Nat.mul_comm _ d] at hi
  rw [Nat.mul_comm (b/d)] at small
  rw [Nat.mul_comm d]
  omega

def Delay (X b : ℕ) : Prop := ∀ t s, X.sqrt < s → 3*s < b → 3*s ∉ terms t →
    (∀ z, 0 < z → z ≤ b → 2 ∣ z → z ∈ terms t) →
    b ≤ 3*s + 6*(3*X.sqrt.primeCounting + 40)

def Marked (Q v : ℕ) : Prop :=
  2 ∣ v ∧ ∃ r, r.Prime ∧ 2 < r ∧ r ≤ Q ∧ r ∣ v

def Link (k i : ℕ) : Prop := V k ∣ V i ∧ (i+1 = k ∨ V i = 4*V k)

def Window (X b k : ℕ) : Prop := 3*V k ≤ b ∧ b ≤ 3*V k + 6*(3*X.sqrt.primeCounting+40)

noncomputable def charged (Q b t : ℕ) := by
  classical
  exact (down b t).filter fun i => Marked Q (V i)

theorem largeLabel {X b k t : ℕ} (bx : b ≤ X) (hu : k ∈ up b t)
    (large : X.sqrt < (V k).minFac) : (V k).Prime ∧ X.sqrt < V k := by
  have pos : 0 < V k := by have := gtOne k; omega
  refine ⟨?_,lt_of_lt_of_le large (Nat.minFac_le pos)⟩
  by_contra notPrime
  have square := (Nat.minFac_sq_le_self pos notPrime).trans
    ((mem_filter.mp hu).2.1.trans bx)
  exact (not_lt_of_ge (Nat.le_sqrt.mpr (by simpa [pow_two] using square))) large

theorem divisorFour {r s : ℕ} (rp : r.Prime) (sp : s.Prime) (large : 2 < r)
    (d : r ∣ 4*s) : r = s := by
  rcases rp.dvd_mul.mp d with a | b
  · have := Nat.le_of_dvd (by decide : 0 < 2)
      ((rp.dvd_mul.mp (show r ∣ 2*2 from a)).elim id id)
    omega
  · exact (Nat.prime_dvd_prime_iff_eq rp sp).mp b

theorem linkUnique {i k l : ℕ} (pk : (V k).Prime) (pl : (V l).Prime)
    (bk : 2 < V k) (bl : 2 < V l) (a : Link k i) (b : Link l i) : k=l := by
  rcases a.2 with sa | ea
  · rcases b.2 with sb | eb
    · omega
    · exact uniqueV (divisorFour pk pl bk (eb ▸ a.1))
  · exact uniqueV (divisorFour pl pk bl (ea ▸ b.1)).symm

theorem unmarked {s Q c : ℕ} (sp : s.Prime) (big : 2 < s) (large : Q < s)
    (form : (c.Prime ∧ 2 < c) ∨ c=4) : ¬Marked Q (c*s) := by
  rintro ⟨ev,r,rp,rb,small,d⟩
  rcases form with ⟨cp,cb⟩ | four
  · rcases Nat.prime_two.dvd_mul.mp ev with a | b
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp a; omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two sp).mp b; omega
  · rw [four] at d
    have := divisorFour rp sp rb d
    omega

theorem afterTriple {X b i s : ℕ} (lag : Delay X b)
    (big : 2^27 ≤ s) (large : X.sqrt < s) (sp : s.Prime) (low : 3*s ≤ b)
    (v : V (i+1) = 3*s) (atS : V (i+1+1) = s) (w : V (i+1+1+1) = 4*s)
    (high : b < 4*s) (above : b < V (i+1+1+1+1)) :
    b ≤ 3*s + 6*(3*X.sqrt.primeCounting+40) := by
  have odd : ¬ 2 ∣ 3*s := by have := sp.eq_two_or_odd; omega
  have evens (z : ℕ) (zp : 0 < z) (le : z ≤ b) (ev : 2 ∣ z) : z ∈ terms i := by
    have used := evEarlier zp ev Nat.prime_two ev
      (show 2 ∣ V (i+1+1+1) by rw [w]; omega) (le.trans_lt above)
    rw [grow,List.mem_cons,grow,List.mem_cons,grow,List.mem_cons,w,atS,v] at used
    have := sp.eq_two_or_odd
    rcases used with h | h | h | h <;> first | exact h | omega
  have missing : 3*s ∉ terms i := v ▸ unused i
  rcases lt_or_eq_of_le low with lt | eq
  · exact lag i s large lt missing evens
  · omega

theorem partner {X b t k Q : ℕ} (lag : Delay X b) (size : 2^27 ≤ X.sqrt)
    (bx : b ≤ X) (lq : 4*Q < b) (hu : k ∈ up b t)
    (large : X.sqrt < (V k).minFac) (inside : k+1 < t) (out : ¬Window X b k) :
    ∃ i ∈ down b t, ¬Marked Q (V i) ∧ Link k i := by
  obtain ⟨sp,gt⟩ := largeLabel bx hu large
  obtain ⟨i,c,eq,type,prev,four,three,atFour⟩ :=
    primeProfile (size.trans gt.le) sp rfl
  subst k
  obtain ⟨_,lo,hi⟩ := mem_filter.mp hu
  have largeS : Q < V (i+2) := by omega
  by_cases high : b < V (i+1)
  · refine ⟨i+1,mem_filter.mpr ⟨mem_range.mpr (by omega),high,lo⟩,?_,?_,Or.inl rfl⟩
    · rw [prev]
      exact unmarked sp (by omega) largeS type
    · rw [prev]; exact dvd_mul_left _ _
  have cs : 3 ≤ c := by rcases type with h | h <;> omega
  have b3 : 3*V (i+2) ≤ b := by have := Nat.mul_le_mul_right (V (i+2)) cs; omega
  have c3 : c = 3 := by
    by_contra h
    have := three h
    omega
  rw [c3] at prev
  have w := atFour c3
  have ret : V (i+2+1+1) ≤ b := by
    by_contra! above
    exact out ⟨b3,afterTriple lag (size.trans gt.le) gt sp b3 prev rfl w (by omega) above⟩
  refine ⟨i+2+1,mem_filter.mpr ⟨mem_range.mpr inside,hi,ret⟩,?_,?_,Or.inr w⟩
  · rw [w]; exact unmarked sp (by omega) largeS (Or.inr rfl)
  · rw [w]; exact dvd_mul_left _ _

def position (s : ℕ) := s/6*2+s%6/4

theorem goodResidues {s : ℕ} (sp : s.Prime) (big : 3 < s) :
    s%6 = 1 ∨ s%6 = 5 := by
  have two := sp.eq_two_or_odd
  have three : ¬ 3 ∣ s := by
    intro d
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) sp).mp d
    omega
  omega

theorem chargeAux {X b t Q : ℕ} (lag : Delay X b) (size : 2^27 ≤ X.sqrt)
    (bx : b ≤ X) (lq : 4*Q < b) (hb : 4 ≤ b) :
    (charged Q b t).card ≤ 3*X.sqrt.primeCounting+39 := by
  classical
  let U := up b t
  let A := U.filter (fun k => (V k).minFac ≤ X.sqrt)
  let B := U.filter (fun k => ¬(V k).minFac ≤ X.sqrt)
  let P := B.filter (fun k => k+1 < t ∧ ¬Window X b k)
  let C := 3*X.sqrt.primeCounting+40
  have small : A.card ≤ X.sqrt.primeCounting :=
    upCount A (filter_subset _ U) (fun _ h => (mem_filter.mp h).2)
  have excess : B.card ≤ P.card + (2*X.sqrt.primeCounting+31) + 1 := by
    let W := B.filter (Window X b)
    have win : W.card ≤ 2*X.sqrt.primeCounting+31 := by
      let f (k : ℕ) := position (V k)
      have good (k : ℕ) (hk : k ∈ W) : V k % 6 = 1 ∨ V k % 6 = 5 := by
        obtain ⟨hu,n⟩ := mem_filter.mp (mem_filter.mp hk).1
        obtain ⟨p,h⟩ := largeLabel bx hu (lt_of_not_ge n)
        exact goodResidues p (by omega)
      have into : Set.MapsTo f (↑W) (↑(Icc ((b-6*C)/9-1) (b/9+1))) := by
        intro k hk
        have h : Window X b k := (mem_filter.mp hk).2
        have := good k hk
        unfold Window at h
        apply mem_Icc.mpr
        unfold f position C
        omega
      have inj : Set.InjOn f (↑W) := by
        intro i hi j hj eq
        have a := good i hi
        have d := good j hj
        unfold f position at eq
        apply uniqueV
        omega
      have count := card_le_card_of_injOn _ into inj
      rw [Nat.card_Icc] at count
      unfold C at count
      omega
    have sub : B ⊆ insert (t-1) (P ∪ W) := by
      intro k hk
      have kt := mem_range.mp (mem_filter.mp (mem_filter.mp hk).1).1
      by_cases last : k=t-1
      · exact mem_insert.mpr (.inl last)
      apply mem_insert.mpr; right
      by_cases near : Window X b k
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hk,near⟩))
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨hk,by omega,near⟩))
    have cap := (card_le_card sub).trans (card_insert_le _ _)
    have := card_union_le P W
    omega
  have data (k : ℕ) (hk : k ∈ P) :
      ∃ i ∈ down b t \ charged Q b t, Link k i := by
    obtain ⟨h,lt,out⟩ := mem_filter.mp hk
    obtain ⟨u,n⟩ := mem_filter.mp h
    obtain ⟨i,d,no,link⟩ := partner lag size bx lq u (lt_of_not_ge n) lt out
    exact ⟨i,mem_sdiff.mpr ⟨d,fun h => no (mem_filter.mp h).2⟩,link⟩
  choose! f fd fl using data
  have label (k : ℕ) (hk : k ∈ P) : (V k).Prime ∧ 2 < V k := by
    obtain ⟨u,n⟩ := mem_filter.mp (mem_filter.mp hk).1
    obtain ⟨p,g⟩ := largeLabel bx u (lt_of_not_ge n)
    exact ⟨p,by omega⟩
  have inj : Set.InjOn f (↑P) := by
    intro k hk l hl eq
    obtain ⟨pk,gk⟩ := label k hk
    obtain ⟨pl,gl⟩ := label l hl
    exact linkUnique pk pl gk gl (fl k hk) (eq.symm ▸ fl l hl)
  have pairs := Finset.card_le_card_of_injOn f (t := down b t \ charged Q b t)
    (fun k hk => fd _ hk) inj
  have sub : charged Q b t ⊆ down b t := filter_subset _ _
  rw [card_sdiff_of_subset sub] at pairs
  have cnt : A.card+B.card=(up b t).card :=
    card_filter_add_card_filter_not (s:=U) (fun k => (V k).minFac ≤ X.sqrt)
  have limit := card_le_card sub
  have bal := flow hb t
  omega

theorem chargedLag {X b r t y : ℕ} (rp : r.Prime) (large : 2 < r) (br : 4*r < b)
    (div : r ∣ b) (missing : b ∉ terms t) (lo : b < y)
    (full : ∀ z, 0 < z → z ≤ y → 2 ∣ z → z ∈ terms t)
    (bound : (charged r b (t+1)).card ≤ 3*X.sqrt.primeCounting+39) :
    y ≤ b + (2*r)*(3*X.sqrt.primeCounting+40) := by
  classical
  let J := run b (y-b) (2*r)
  have dp : 0 < 2*r := by omega
  have sub : J.image (fun i => (2*r)*i) ⊆ (charged r b (t+1)).image V := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨high,low⟩ := runInside dp hk
    have ev := dvd_mul_of_dvd_left (dvd_mul_right 2 r) k
    have fac := dvd_mul_of_dvd_left (dvd_mul_left r 2) k
    have mem := full _ (by omega) (by omega) ev
    obtain ⟨i,it,ei⟩ := locate mem (by omega)
    rw [←ei] at ev fac high
    have ret := greedy (by omega : 0 < b) (fun h => missing (earlier it h)) rp div fac
      rp div (evenOld rp fac ev (by omega))
    exact mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),high,ret⟩,ev,r,rp,large,le_rfl,fac⟩,ei⟩
  have inj : Function.Injective (fun i => (2*r)*i) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left dp e
  have cnt := (card_le_card sub).trans (card_image_le.trans bound)
  rw [card_image_of_injective _ inj] at cnt
  have low := (runLower b (y-b) dp).trans
    (Nat.mul_le_mul_left (2*r) (show J.card+1 ≤ 3*X.sqrt.primeCounting+40 by omega))
  omega

/-- Strong induction on the crossing height controls the exceptional prime window. -/
theorem chargeRaw {X b : ℕ} (size : 2^27 ≤ X.sqrt) (bx : b ≤ X) :
    ∀ t Q, 4*Q < b → 4 ≤ b → (charged Q b t).card ≤ 3*X.sqrt.primeCounting+39 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have lag : Delay X b := by
      intro t s large low miss full
      have bound := ih (3*s) low (low.le.trans bx) (t+1) 3 (by omega) (by omega)
      exact chargedLag (by decide : Nat.Prime 3) (by decide) (by omega)
        (dvd_mul_right 3 s) miss low full bound
    intro t Q lq hb
    exact chargeAux lag size bx lq hb

theorem chargeBound {X b t Q : ℕ} (size : 2^27 ≤ X.sqrt)
    (bx : b ≤ X) (lq : 4*Q < b) (hb : 4 ≤ b) :
    (charged Q b t).card ≤ X.sqrt := by
  have raw := chargeRaw size bx t Q lq hb
  have pi := piSmall size
  omega

end ShannonPacking

namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

def Good (Q b H : ℕ) (U : Finset ℕ) (r : ℕ) : Prop :=
  r.Prime ∧ 2 < r ∧ r ≤ Q ∧
  ∀ v, b < v → v ≤ b+H → 2 ∣ v → r ∣ v → v ∈ U

noncomputable def active (Q b H : ℕ) (U : Finset ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 Q).filter (Good Q b H U)

def incidences (U : Finset ℕ) (r : ℕ) := (U.filter (fun v => r ∣ v)).card

noncomputable def cover (Q b H : ℕ) (U : Finset ℕ) (B : ℕ) :=
  (active Q b H U).biUnion fun r => (Icc 1 (B/r)).image (fun i => r*i)

theorem isGood {Q b H r : ℕ} {U : Finset ℕ} (ar : r ∈ active Q b H U) :
    Good Q b H U r := by
  classical
  exact (mem_filter.mp ar).2

theorem covered {Q b H r B y : ℕ} {U : Finset ℕ}
    (good : Good Q b H U r) (yp : 0 < y) (le : y ≤ B) (dv : r ∣ y) :
    y ∈ cover Q b H U B := by
  classical
  have rp := good.1.pos
  have ar : r ∈ active Q b H U :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨rp,good.2.2.1⟩,good⟩
  obtain ⟨i,eq⟩ := dv
  have pos : 1 ≤ i := by
    by_contra! h
    rw [show i=0 by omega,Nat.mul_zero] at eq
    omega
  have ib : i ≤ B/r := (Nat.le_div_iff_mul_le rp).mpr (by rw [Nat.mul_comm,←eq]; exact le)
  exact mem_biUnion.mpr ⟨r,ar,mem_image.mpr ⟨i,mem_Icc.mpr ⟨pos,ib⟩,eq.symm⟩⟩

theorem manyIncidences {Q b H r : ℕ} {U : Finset ℕ}
    (long : 4*Q ≤ H) (ar : r ∈ active Q b H U) : H ≤ 4*r*incidences U r := by
  obtain ⟨prime,_,rq,rich⟩ := isGood ar
  have dp : 0 < 2*r := by have := prime.pos; omega
  let J := run b H (2*r)
  have incl : J.image (fun i => (2*r)*i) ⊆ U.filter (fun v => r ∣ v) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨lo,hi⟩ := runInside dp hi
    have d := dvd_mul_of_dvd_left (dvd_mul_left r 2) i
    exact mem_filter.mpr ⟨rich _ lo hi
      (dvd_mul_of_dvd_left (dvd_mul_right 2 r) i) d,d⟩
  have inj : Function.Injective (fun i => (2*r)*i) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left dp e
  have count : J.card ≤ incidences U r := by
    have h := card_le_card incl
    rw [card_image_of_injective _ inj] at h
    exact h
  have lo := (runLower b H dp).trans (Nat.mul_le_mul_left (2*r) (Nat.succ_le_succ count))
  rw [Nat.mul_succ,Nat.mul_assoc] at lo
  rw [Nat.mul_assoc]
  omega

theorem countPrimes {X v : ℕ} {R : Finset ℕ} (vp : 0 < v) (vx : v ≤ X)
    (data : ∀ r ∈ R, r.Prime ∧ 256 ≤ r) :
    8*(R.filter (fun r => r ∣ v)).card ≤ Nat.log 2 X+1 := by
  let P := R.filter (fun r => r ∣ v)
  have sub : P ⊆ v.primeFactors := by
    intro r hr
    obtain ⟨m,d⟩ := mem_filter.mp hr
    exact Nat.mem_primeFactors.mpr ⟨(data _ m).1,d,vp.ne'⟩
  have lower : (2^8)^P.card ≤ ∏ r ∈ P, r := by
    rw [← prod_const]
    apply Finset.prod_le_prod' (fun r hr => (data _ (mem_filter.mp hr).1).2)
  have upper : (∏ r ∈ P, r) ≤ ∏ p ∈ v.primeFactors, p :=
    prod_le_prod_of_subset_of_one_le' sub
      (fun p hp _ => (Nat.mem_primeFactors.mp hp).1.pos)
  have pow := lower.trans (upper.trans ((Nat.le_of_dvd vp (Nat.prod_primeFactors_dvd v)).trans vx))
  rw [←pow_mul] at pow
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) pow).trans (Nat.le_succ _)

/-- Count incidences between charged integers and distinct large prime divisors. -/
theorem crossSum {X Q b H : ℕ} {U : Finset ℕ}
    (long : 4*Q ≤ H) (tall : 1024*X.sqrt ≤ H) (sp : 0 < X.sqrt)
    (bounds : ∀ v ∈ U, 0 < v ∧ v ≤ X) (cap : U.card ≤ X.sqrt) :
    8*(∑ r ∈ active Q b H U, incidences U r) ≤ (Nat.log 2 X+1)*X.sqrt := by
  let R := active Q b H U
  have big (r : ℕ) (ar : r ∈ R) : r.Prime ∧ 256 ≤ r := by
    refine ⟨(isGood ar).1,?_⟩
    have small : incidences U r ≤ X.sqrt := (card_le_card (filter_subset _ U)).trans cap
    have lo := (manyIncidences long ar).trans (Nat.mul_le_mul_left (4*r) small)
    exact Nat.le_of_mul_le_mul_right
      (show 256*X.sqrt ≤ r*X.sqrt by rw [Nat.mul_assoc] at lo; omega) sp
  have count : (∑ r ∈ R, incidences U r) =
      ∑ v ∈ U, (R.filter (fun r => r ∣ v)).card := by
    simp only [incidences,Finset.card_filter]
    rw [Finset.sum_comm]
  change 8*(∑ r ∈ R, incidences U r) ≤ _
  rw [count,Finset.mul_sum]
  calc
    _ ≤ ∑ _v ∈ U, (Nat.log 2 X+1) := Finset.sum_le_sum (fun v hv =>
      countPrimes (bounds _ hv).1 (bounds _ hv).2 big)
    _ = U.card*(Nat.log 2 X+1) := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ cap

theorem packing {X Q b H : ℕ} {U : Finset ℕ}
    (long : 4*Q ≤ H) (tall : 1024*X.sqrt ≤ H) (sp : 0 < X.sqrt)
    (bounds : ∀ v ∈ U, 0 < v ∧ v ≤ X) (cap : U.card ≤ X.sqrt) (B : ℕ) :
    2*H*(cover Q b H U B).card ≤ B*((Nat.log 2 X+1)*X.sqrt) := by
  let R := active Q b H U
  have size : (cover Q b H U B).card ≤ ∑ r ∈ R, B/r := by
    refine card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro r hr
    apply card_image_le.trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  calc
    _ ≤ 2*H*(∑ r ∈ R, B/r) := Nat.mul_le_mul_left _ size
    _ = ∑ r ∈ R, 2*H*(B/r) := Finset.mul_sum _ _ _
    _ ≤ ∑ r ∈ R, B*(8*incidences U r) := by
      apply Finset.sum_le_sum
      intro r hr
      have lo := manyIncidences long hr
      calc
        _ ≤ 2*(4*r*incidences U r)*(B/r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 lo)
        _ = (B/r*r)*(8*incidences U r) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = B*(8*∑ r ∈ R, incidences U r) := by rw [Finset.mul_sum,Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (crossSum long tall sp bounds cap)

noncomputable def supply (X Q b t : ℕ) : Finset ℕ :=
  ((charged Q b t).image V).filter fun z => z ≤ X

theorem supplyMem {X Q b t r z : ℕ} (rp : r.Prime) (rb : 2 < r) (rq : r ≤ Q)
    (b4 : 4 ≤ b) (hi : b < z) (le : z ≤ X) (ev : 2 ∣ z) (d : r ∣ z)
    (mem : z ∈ terms t) (fall : ∀ i, i ≤ t → V i = z → V (i+1) ≤ b) :
    z ∈ supply X Q b (t+1) := by
  classical
  obtain ⟨i,it,ei⟩ := locate mem (by omega)
  subst z
  exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hi,fall i it rfl⟩,ev,r,rp,rb,rq,d⟩,rfl⟩,le⟩

theorem supplyPacking {X Q b H : ℕ} (size : 2^27 ≤ X.sqrt)
    (bx : b ≤ X) (lq : 4*Q < b) (hb : 4 ≤ b)
    (long : 4*Q ≤ H) (tall : 1024*X.sqrt ≤ H) (t B : ℕ) :
    2*H*(cover Q b H (supply X Q b t) B).card ≤ B*((Nat.log 2 X+1)*X.sqrt) := by
  classical
  apply packing long tall (by omega)
  · intro v hv
    obtain ⟨m,le⟩ := mem_filter.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact ⟨by have := gtOne i; omega,le⟩
  · exact (card_le_card (filter_subset _ _)).trans
      (card_image_le.trans (chargeBound size bx lq hb))

end ShannonPacking

namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

def Full (y t : ℕ) : Prop := ∀ z, 0 < z → z ≤ y → 2 ∣ z → z ∈ terms t

theorem frontier {y N : ℕ} (big : 6 ≤ y) (full : Full y N) :
    ∃ t, t+1 ≤ N ∧ Full y (t+1) ∧ ∃ d, 0 < d ∧ d ≤ y ∧ 2 ∣ d ∧ d ∉ terms t := by
  classical
  have someJ : ∃ j, Full y j := ⟨N,full⟩
  let j := Nat.find someJ
  have fj : Full y j := Nat.find_spec someJ
  have jn : j ≤ N := Nat.find_min' someJ full
  have nz : 0 < j := by
    by_contra! h
    have m := fj 6 (by decide) big (by decide)
    rw [show j=0 by omega] at m
    exact (by decide : 6 ∉ terms 0) m
  have absent : ¬Full y (j-1) := Nat.find_min someJ (show j-1 < j by omega)
  unfold Full at absent
  push Not at absent
  exact ⟨j-1,by omega,by rw [show j-1+1=j by omega]; exact fj,absent⟩

theorem forced {i r x N : ℕ} (rp : r.Prime) (xp : 0 < x)
    (miss : x ∉ terms N) (early : i ≤ N) (dx : r ∣ x) (dv : r ∣ V i)
    (ev : 2 ∣ V i) (large : 2*r < V i) : V (i+1) ≤ x :=
  greedy xp (fun h => miss (earlier early h)) rp dx dv rp dx (evenOld rp dv ev large)

theorem earlyCover {X w p Q y H k i t d : ℕ} (pp : p.Prime) (dp : p ∣ w)
    (pQ : p ≤ Q) (wQ : 4*Q < w) (wy : w ≤ y) (w4 : 4 ≤ w)
    (endX : y+H ≤ X) (miss : w ∉ terms t)
    (sel : V i = (2*p)*k) (early : i ≤ t)
    (tall : y+H < (2*p)*k) (kb : k ≤ Q/2)
    (pos : 0 < d) (dd : d ≤ y) (ed : 2 ∣ d) (hole : d ∉ terms t) :
    k ∈ cover Q y H (supply X Q y (t+1)) (Q/2) := by
  have kp : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,Nat.mul_zero] at tall
    omega
  cases i with
  | zero => rw [initV] at sel; omega
  | succ i =>
    obtain ⟨r,rp,dv,dh⟩ := bridge (rules (gtOne i)).2.2.1
    have it : i ≤ t := by omega
    have odd : 2 < r := by
      by_contra! h
      have two : r=2 := by have := rp.two_le; omega
      rw [two] at dh
      have := evMove pos (fun h => hole (earlier it h)) ed Nat.prime_two ed dh
      omega
    have diff : r ≠ p := by
      intro eq
      subst r
      have old := largeStepOld pp dh (by omega)
      have := greedy (by omega : 0 < w) (fun h => miss (earlier it h)) pp dp dh pp dp old
      omega
    rw [sel] at dv
    have dk : r ∣ k := by
      rcases rp.dvd_mul.mp dv with a | b
      · rcases rp.dvd_mul.mp a with c | c
        · have := Nat.le_of_dvd (by decide : 0 < 2) c; omega
        · exact (diff ((Nat.prime_dvd_prime_iff_eq rp pp).mp c)).elim
      exact b
    have rq : r ≤ Q := by have := Nat.le_of_dvd kp dk; omega
    refine covered (r:=r) ⟨rp,odd,rq,?_⟩ kp kb dk
    intro z lo hi ev dz
    have seen := evEarlier (by omega : 0 < z) ev rp dz dh (by omega)
    refine supplyMem rp odd rq (by omega) lo (by omega) ev dz (earlier it seen) ?_
    intro j jt ej
    have ev' : 2 ∣ V j := ej.symm ▸ ev
    exact (evMove pos (fun h => hole (earlier jt h)) ed Nat.prime_two ed ev').trans dd

theorem lateGood {X w Q H x t r : ℕ} (wQ : 4*Q < w) (w4 : 4 ≤ w)
    (endX : w+H ≤ X) (full : Full (w+H) t)
    (xp : 0 < x) (xw : x ≤ w) (odd : ¬2 ∣ x) (miss : x ∉ terms t)
    (rp : r.Prime) (rq : r ≤ Q) (dx : r ∣ x) :
    Good Q w H (supply X Q w (t+1)) r := by
  have big : 2 < r := by
    by_contra! h
    have eq : r=2 := by have := rp.two_le; omega
    exact odd (eq ▸ dx)
  refine ⟨rp,big,rq,?_⟩
  intro z lo hi ev dz
  have seen := full z (by omega) hi ev
  refine supplyMem rp big rq w4 lo (by omega) ev dz seen ?_
  intro j jt ej
  exact (forced rp xp miss jt dx (ej.symm ▸ dz) (ej.symm ▸ ev) (by omega)).trans xw

theorem lateCover {X w p Q H k i t N : ℕ} (pp : p.Prime) (dp : p ∣ w)
    (pQ : p ≤ Q) (wQ : 4*Q < w) (w4 : 4 ≤ w) (q : Q=X/p)
    (endX : w+H ≤ X) (miss : w ∉ terms N)
    (sel : V i = (2*p)*k) (prior : i ≤ N) (late : t ≤ i)
    (tall : w < (2*p)*k) (kb : k ≤ Q/2) (full : Full (w+H) t)
    (avoid : k ∉ cover Q w H (supply X Q w (t+1)) (Q/2)) :
    ∃ u ∈ insert 1 (cover Q w H (supply X Q w (t+1)) Q), V (i+1) = p*u := by
  have kp : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,Nat.mul_zero] at tall
    omega
  have ev : 2 ∣ V i := sel.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right 2 p) k
  have dv : p ∣ V i := sel.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left p 2) k
  have xw := forced pp (by omega : 0 < w) miss prior dp dv ev (by omega)
  have xp : 0 < V (i+1) := by have := gtOne (i+1); omega
  have absent : V (i+1) ∉ terms t := fun h => unused i (earlier late h)
  have odd : ¬2 ∣ V (i+1) := fun h => absent (full _ xp (by omega) h)
  have dx : p ∣ V (i+1) := by
    obtain ⟨r,rp,dx,dh⟩ := bridge (rules (gtOne i)).2.2.1
    rw [sel] at dh
    rcases rp.dvd_mul.mp dh with a | b
    · rcases rp.dvd_mul.mp a with c | c
      · have e := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp c
        exact (odd (e ▸ dx)).elim
      have e := (Nat.prime_dvd_prime_iff_eq rp pp).mp c
      exact e ▸ dx
    have rq : r ≤ Q := by have := Nat.le_of_dvd kp b; omega
    exact (avoid (covered (lateGood wQ w4 endX full xp xw odd absent rp rq dx) kp kb b)).elim
  obtain ⟨u,eu⟩ := dx
  have up : 0 < u := by
    by_contra! h
    rw [show u=0 by omega,Nat.mul_zero] at eu
    omega
  have uq : u ≤ Q := by
    rw [q,Nat.le_div_iff_mul_le pp.pos,Nat.mul_comm,←eu]
    omega
  refine ⟨u,mem_insert.mpr ?_,eu⟩
  by_cases one : u=1
  · exact Or.inl one
  obtain ⟨r,rp,du⟩ := Nat.exists_prime_and_dvd one
  have rq := (Nat.le_of_dvd up du).trans uq
  have dr : r ∣ V (i+1) := eu.symm ▸ dvd_mul_of_dvd_right du p
  exact Or.inr (covered (lateGood wQ w4 endX full xp xw odd absent rp rq dr) up uq du)


/-- Pack early and late multiples of twice a fixed divisor into two adjacent intervals. -/
theorem triggerBound {X w p Q H N : ℕ} (pp : p.Prime) (dp : p ∣ w)
    (pQ : p ≤ Q) (wQ : 4*Q < w) (w6 : 6 ≤ w) (q : Q=X/p)
    (endX : w+3*H < X) (miss : w ∉ terms N) (full : Full (X-1) N)
    (size : 2^27 ≤ X.sqrt) (long : 4*Q ≤ H)
    (tall : 1024*X.sqrt ≤ H) :
    H*H ≤ 2*X*((Nat.log 2 X+1)*X.sqrt) + 4*p*H := by
  classical
  have fullY : Full (w+H) N := fun z zp le ev => full z zp (by omega) ev
  obtain ⟨t,tn,atCut,d,pos,dd,ed,hole⟩ := frontier (by omega) fullY
  let A := cover Q (w+H) H (supply X Q (w+H) (t+1)) (Q/2)
  let B := cover Q w H (supply X Q w (t+1+1)) (Q/2)
  let C := cover Q w H (supply X Q w (t+1+1)) Q
  let M := run (w+H+H) H (2*p)
  let D := M \ (A ∪ B)
  have dp2 : 0 < 2*p := by have := pp.pos; omega
  have liftU (k : ℕ) (hk : k ∈ D) :
      ∃ i u, V i = (2*p)*k ∧ u ∈ insert 1 C ∧ V (i+1) = p*u := by
    obtain ⟨m,avoid⟩ := mem_sdiff.mp hk
    obtain ⟨above,below⟩ := runInside dp2 m
    have kb : k ≤ Q/2 := by
      have le : 2*k ≤ Q := by
        rw [q,Nat.le_div_iff_mul_le pp.pos]
        rw [show 2*k*p=2*p*k by ring]
        omega
      omega
    have used := full ((2*p)*k) (by omega) (by omega)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨i,prior,sel⟩ := locate used (by omega)
    have late : t+1 ≤ i := by
      by_contra! h
      have early := earlyCover pp dp pQ wQ (by omega : w ≤ w+H) (by omega)
        (by omega : w+H+H ≤ X) (fun u => miss (earlier (by omega : t ≤ N) u))
        sel (by omega) above kb pos dd ed hole
      exact avoid (mem_union.mpr (.inl early))
    obtain ⟨u,cu,eu⟩ := lateCover pp dp pQ wQ (by omega) q
      (by omega : w+H ≤ X) miss sel prior late (by omega) kb atCut
      (fun h => avoid (mem_union.mpr (.inr h)))
    exact ⟨i,u,sel,cu,eu⟩
  choose! index liftV form target link using liftU
  have inject : Set.InjOn liftV (↑D) := by
    intro k hk l hl eq
    have e : V (index k+1) = V (index l+1) := by rw [link k hk,link l hl,eq]
    have same := Nat.succ.inj (uniqueV e)
    exact Nat.eq_of_mul_eq_mul_left dp2 (by rw [←form k hk,←form l hl,same])
  have remaining : D.card ≤ C.card+1 :=
    (card_le_card_of_injOn liftV (s:=D) (t:=insert 1 C)
      (fun _ hk => target _ hk) inject).trans (card_insert_le _ _)
  have split : M.card ≤ A.card + B.card + C.card + 1 := by
    have sub : M ⊆ D ∪ (A ∪ B) := by
      intro k hk
      by_cases h : k ∈ A ∪ B
      · exact mem_union.mpr (.inr h)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hk,h⟩))
    have cap := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le A B
    omega
  let E := (Nat.log 2 X+1)*X.sqrt
  have smallA : 2*H*A.card ≤ Q/2*E :=
    supplyPacking size (by omega) (by omega) (by omega) long tall _ _
  have smallB : 2*H*B.card ≤ Q/2*E :=
    supplyPacking size (by omega) (by omega) (by omega) long tall _ _
  have smallC : 2*H*C.card ≤ Q*E :=
    supplyPacking size (by omega) (by omega) (by omega) long tall _ _
  have sum : 2*H*(M.card+1) ≤ 2*Q*E+4*H := by
    have h := Nat.mul_le_mul_left (2*H) (Nat.succ_le_succ split)
    simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] at h
    have half := Nat.mul_le_mul_right E (show 2*(Q/2) ≤ Q by omega)
    rw [Nat.mul_assoc] at half
    rw [Nat.mul_assoc 2 Q E,Nat.mul_add,Nat.mul_one]
    omega
  have lo : H ≤ (2*p)*(M.card+1) := runLower _ _ dp2
  have pQx : p*Q ≤ X := by rw [q,Nat.mul_comm]; exact Nat.div_mul_le_self X p
  calc
    H*H ≤ H*((2*p)*(M.card+1)) := Nat.mul_le_mul_left _ lo
    _ = p*(2*H*(M.card+1)) := by ring
    _ ≤ p*(2*Q*E+4*H) := Nat.mul_le_mul_left p sum
    _ = 2*(p*Q)*E + 4*p*H := by ring
    _ ≤ _ := Nat.add_le_add_right
      (Nat.mul_le_mul_right E (Nat.mul_le_mul_left 2 pQx)) _

end ShannonPacking

namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

theorem cubicGrowth (l : ℕ) (large : 54 ≤ l) : (800*(l+1)^3)^2 ≤ 2^l := by
  induction l, large using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have inc : 10*(j+1+1) ≤ 11*(j+1) := by omega
    have a := Nat.pow_le_pow_left inc 6
    rw [Nat.mul_pow,Nat.mul_pow] at a
    rw [show ((800:ℕ)*(j+1)^3)^2=640000*(j+1)^6 by ring] at ih
    rw [show ((800:ℕ)*(j+1+1)^3)^2=640000*(j+1+1)^6 by ring,pow_succ 2 j]
    omega

theorem earlierHalf {X n : ℕ} (hn : 4 ≤ n) (full : Full (X-1) (n-4)) :
    X ≤ 2*n := by
  have len (i : ℕ) : (terms i).length = i+3 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [grow,List.length_cons,ih]
  have sub : (Icc 1 ((X-1)/2)).image (fun i => 2*i) ⊆ (terms (n-4)).toFinset := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨low,high⟩ := mem_Icc.mp hi
    exact List.mem_toFinset.mpr (full _ (by omega) (by omega) (dvd_mul_right _ _))
  have inj : Function.Injective (fun i => 2*i) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have cnt := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [card_image_of_injective _ inj,Nat.card_Icc,len] at cnt
  omega

theorem shortRun {X e H S D : ℕ} (ep : 55 ≤ e) (sp : 0 < S)
    (growth : 800*e^3 ≤ S) (sq : S*S ≤ X) (cost : X < 5*e*D)
    (length : D ≤ 3*H+3) :
    80*e*S ≤ H ∧ 1024*S ≤ H ∧ 3*X*(e*S) < H*H := by
  have lead : 800*e^3*S ≤ X := (Nat.mul_le_mul_right _ growth).trans sq
  have base : 800*e ≤ X := by
    have e3 := Nat.pow_le_pow_right (by omega : 0 < e) (by decide : 1 ≤ 3)
    rw [pow_one] at e3
    exact (Nat.mul_le_mul_left 800 e3).trans ((Nat.le_mul_of_pos_right _ sp).trans lead)
  have hlo : 15 ≤ H := by
    by_contra! h
    have d : D ≤ 45 := by omega
    have x := cost.trans_le (Nat.mul_le_mul_left (5*e) d)
    rw [Nat.mul_comm _ 45] at x
    omega
  have bound : X ≤ 16*e*H := by
    have h := cost.trans_le (Nat.mul_le_mul_left (5*e) length)
    calc
      X ≤ 5*e*(3*H+3) := h.le
      _ = 15*e*H + 15*e := by ring
      _ ≤ 15*e*H + H*e := Nat.add_le_add_left (Nat.mul_le_mul_right _ hlo) _
      _ = 16*e*H := by ring
  have long : 80*e*S ≤ H := by
    have cubic := Nat.mul_le_mul_right (e^2) (by omega : 2 ≤ e)
    have h : 1280*e^2 ≤ 800*e^3 := by
      rw [show e*e^2=e^3 by ring] at cubic
      omega
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 16*e)
    calc
      16*e*(80*e*S) = 1280*e^2*S := by ring
      _ ≤ 800*e^3*S := Nat.mul_le_mul_right _ h
      _ ≤ X := lead
      _ ≤ 16*e*H := bound
  refine ⟨long,(Nat.mul_le_mul_right _ (by omega : 1024 ≤ 80*e)).trans long,?_⟩
  have strict : 768*e^3*S < X := by
    have ep3 : 0 < e^3 := Nat.pow_pos (by omega)
    have h := Nat.mul_lt_mul_of_pos_right (show 768*e^3 < 800*e^3 by omega) sp
    exact h.trans_le lead
  have xp : 0 < X := by omega
  have mul := Nat.mul_lt_mul_of_pos_right strict xp
  apply Nat.lt_of_mul_lt_mul_left (a:=(16*e)^2)
  calc
    (16*e)^2*(3*X*(e*S)) = 768*e^3*S*X := by ring
    _ < X*X := mul
    _ ≤ (16*e*H)*(16*e*H) := Nat.mul_le_mul bound bound
    _ = (16*e)^2*(H*H) := by ring

theorem largeGeometry {X p n H : ℕ} (big : 2^54 ≤ X)
    (nx : n < X) (cost : X < 5*(Nat.log 2 X+1)*(X-n))
    (factor : X < (10*(Nat.log 2 X+1)*p)^2) (pp : p.Prime)
    (h : H=(X-n-1)/3) :
    2^27 ≤ X.sqrt ∧ 4*(X/p) ≤ H ∧ 1024*X.sqrt ≤ H ∧
    3*X*((Nat.log 2 X+1)*X.sqrt) < H*H := by
  let e := Nat.log 2 X+1
  let S := X.sqrt
  have ep : 55 ≤ e := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 2) big)
  have sb : 2^27 ≤ S := Nat.le_sqrt.mpr (by omega)
  have growth : 800*e^3 ≤ S := Nat.le_sqrt.mpr (by
    have lg := (cubicGrowth (Nat.log 2 X) (by omega)).trans
      (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
    simpa only [e,pow_two] using lg)
  have sq : S*S ≤ X := Nat.sqrt_le X
  obtain ⟨long,tall,high⟩ := shortRun ep (by omega : 0 < S) growth sq cost (by omega : X-n ≤ 3*H+3)
  refine ⟨sb,?_,tall,high⟩
  have lt : S+1 ≤ 10*e*p := by
    by_contra! bad
    have sq' := Nat.mul_le_mul (show 10*e*p ≤ S by omega) (show 10*e*p ≤ S by omega)
    exact (not_lt_of_ge (by simpa only [e,pow_two] using sq'.trans sq)) factor
  have xlt : X < (S+1)*(S+1) := Nat.lt_succ_sqrt X
  have step : X ≤ 10*e*(S+1)*p := by
    rw [show 10*e*(S+1)*p=(10*e*p)*(S+1) by ring]
    exact xlt.le.trans (Nat.mul_le_mul_right _ lt)
  have q : X/p ≤ 10*e*(S+1) := by
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    exact (Nat.div_mul_le_self X p).trans step
  calc
    4*(X/p) ≤ 4*(10*e*(S+1)) := Nat.mul_le_mul_left 4 q
    _ ≤ 4*(10*e*(2*S)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (by omega))
    _ = 80*e*S := by ring
    _ ≤ H := long

theorem factorCost {X n p : ℕ} (size : 2^27 ≤ X.sqrt)
    (nx : n < X) (cost : X < 5*(Nat.log 2 X+1)*(X-n))
    (pp : p.Prime) (po : 2 < p) (large : 4*p < n) (dp : p ∣ n)
    (miss : n ∉ terms (n-4)) (full : Full (X-1) (n-4)) :
    X < (10*(Nat.log 2 X+1)*p)^2 := by
  let e := Nat.log 2 X+1
  have cap := chargeRaw size nx.le (n-4+1) p large (by omega)
  have lim : X-1 ≤ n + 2*p*(3*X.sqrt.primeCounting+40) := by
    rcases lt_or_ge n (X-1) with lt | le
    · exact chargedLag pp po large dp miss lt full cap
    exact le.trans (Nat.le_add_right _ _)
  have pi := piSmall size
  have upper : X-n ≤ 2*p*X.sqrt := by
    have le := Nat.mul_le_mul_left (2*p) (show 3*X.sqrt.primeCounting+40+1 ≤ X.sqrt by omega)
    rw [Nat.mul_add,Nat.mul_one] at le
    omega
  have prod : X < 10*e*p*X.sqrt := by
    calc
      X < 5*e*(X-n) := cost
      _ ≤ 5*e*(2*p*X.sqrt) := Nat.mul_le_mul_left _ upper
      _ = 10*e*p*X.sqrt := by ring
  have lt := Nat.lt_of_mul_lt_mul_right ((Nat.sqrt_le X).trans_lt prod)
  rw [pow_two]
  exact prod.trans_le (Nat.mul_le_mul_left _ lt.le)

/-- A sufficiently large even frontier with a large deficit rules out a fixed point. -/
theorem tailObstruction {n X : ℕ} (hn : 4 ≤ n) (composite : ¬n.Prime)
    (nx : n < X) (big : 2^54 ≤ X)
    (used : ∀ z, 0 < z → z < X → 2 ∣ z → z ∈ terms (n-4))
    (cost : X < 5*(Nat.log 2 X+1)*(X-n)) : a n ≠ n := by
  intro fixed
  let H := (X-n-1)/3
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have dp : p ∣ n := Nat.minFac_dvd _
  have full : Full (X-1) (n-4) := fun z zp le ev => used _ zp (by omega) ev
  have half := earlierHalf hn full
  have miss := fixedMiss hn fixed
  have pos : 2 < p := by
    by_contra! h
    have eq : p=2 := by have := pp.two_le; omega
    exact miss (used n (by omega) nx (eq ▸ dp))
  have p2 : p*p ≤ n := by
    rw [←pow_two]
    exact Nat.minFac_sq_le_self (by omega) composite
  have small : 4*p < n := by
    by_cases h : p ≤ 4
    · omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) pp.pos) p2
  have psq := p2.trans nx.le
  have ps := Nat.le_sqrt.mpr psq
  have pQ := (Nat.le_div_iff_mul_le pp.pos).mpr psq
  have sb : 2^27 ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
  have factor := factorCost sb nx cost pp pos small dp miss full
  have endX : n+3*H < X := by unfold H; omega
  obtain ⟨size,long,tall,high⟩ := largeGeometry big nx cost factor pp (rfl : H=(X-n-1)/3)
  have core := triggerBound pp dp pQ (by omega) (by omega) rfl endX miss full size long tall
  have e4 : 4 ≤ Nat.log 2 X+1 := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) big
    omega
  have err : 4*p*H ≤ X*((Nat.log 2 X+1)*X.sqrt) := by
    rw [Nat.mul_comm X]
    exact Nat.mul_le_mul (Nat.mul_le_mul e4 ps) (by omega)
  rw [Nat.mul_assoc 2] at core
  rw [Nat.mul_assoc 3] at high
  omega

end ShannonPacking

namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

def Special (X z : ℕ) : Prop := ∃ s, X.sqrt < s ∧ s.Prime ∧ z=4*s

def Ordinary (X z : ℕ) : Prop := 2 ∣ z ∧ ¬Special X z

noncomputable def exits (X N : ℕ) := by
  classical
  exact (down X (N+1)).filter fun i => Ordinary X (V i)

noncomputable def ordinarySet (X N : ℕ) := (exits X N).image V

def HasHole (X N : ℕ) : Prop := ∃ y, 0 < y ∧ y ≤ X ∧ 2 ∣ y ∧ y ∉ terms N

theorem landsLow {X i N : ℕ} (_size : 4 ≤ X) (hole : HasHole X N) (early : i ≤ N) (evenV : 2 ∣ V i) :
    V (i+1) ≤ X :=
  by
    obtain ⟨y,pos,le,ev,miss⟩ := hole
    exact (evMove pos (fun h => miss (earlier early h)) ev Nat.prime_two ev evenV).trans le

theorem ordinaryMem {X z N : ℕ} (size : 4 ≤ X) (hole : HasHole X N) (mem : z ∈ terms N) (hi : X < z)
    (oddCase : Ordinary X z) : z ∈ ordinarySet X N := by
  classical
  obtain ⟨i,it,ei⟩ := locate mem (by omega)
  subst z
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
    hi,landsLow size hole it oddCase.1⟩,oddCase⟩,rfl⟩

theorem ordinaryPartner {X N k : ℕ} (size : 2^27 ≤ X.sqrt) (start : 4 ≤ X)
    (hole : HasHole X N) (hu : k ∈ up X (N+1))
    (large : X.sqrt < (V k).minFac) (inside : k < N) :
    ∃ i ∈ down X (N+1), ¬Ordinary X (V i) ∧ Link k i := by
  obtain ⟨sp,gt⟩ := largeLabel le_rfl hu large
  obtain ⟨i,c,eq,type,prev,four,three,atFour⟩ :=
    primeProfile (size.trans gt.le) sp rfl
  subst k
  obtain ⟨_,lo,hi⟩ := mem_filter.mp hu
  by_cases high : X < V (i+1)
  · refine ⟨i+1,mem_filter.mpr ⟨mem_range.mpr (by omega),high,lo⟩,?_,?_,Or.inl rfl⟩
    · rintro ⟨evenV,no⟩
      rcases type with ⟨cp,b⟩ | e
      · rw [prev] at evenV
        rcases Nat.prime_two.dvd_mul.mp evenV with l | r
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp l; omega
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two sp).mp r; omega
      exact no ⟨_,gt,sp,by rw [prev,e]⟩
    · rw [prev]; exact dvd_mul_left _ _
  have cs : 3 ≤ c := by rcases type with h | h <;> omega
  have c3 : c = 3 := by
    by_contra h
    have := three h
    have := Nat.mul_le_mul_right (V (i+2)) cs
    omega
  have w := atFour c3
  have ret := landsLow start hole (by omega : i+2+1 ≤ N) (by omega)
  refine ⟨i+2+1,mem_filter.mpr ⟨mem_range.mpr (by omega),hi,ret⟩,?_,?_,Or.inr w⟩
  · exact fun h => h.2 ⟨_,gt,sp,w⟩
  · rw [w]; exact dvd_mul_left _ _

theorem ordinaryCount {X N : ℕ} (size : 2^27 ≤ X.sqrt) (start : 4 ≤ X)
    (hole : HasHole X N) :
    (ordinarySet X N).card ≤ X.sqrt.primeCounting+1 := by
  classical
  let U := up X (N+1)
  let A := U.filter (fun k => (V k).minFac ≤ X.sqrt)
  let B := U.filter (fun k => ¬(V k).minFac ≤ X.sqrt)
  let P := B.erase N
  have small : A.card ≤ X.sqrt.primeCounting :=
    upCount A (filter_subset _ U) (fun _ h => (mem_filter.mp h).2)
  have excess : B.card ≤ P.card+1 := by
    unfold P
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  have data (k : ℕ) (hk : k ∈ P) :
      ∃ i ∈ down X (N+1) \ exits X N, Link k i := by
    obtain ⟨ne,h⟩ := mem_erase.mp hk
    obtain ⟨u,n⟩ := mem_filter.mp h
    have := mem_range.mp (mem_filter.mp u).1
    obtain ⟨i,d,no,link⟩ := ordinaryPartner size start hole u (lt_of_not_ge n) (by omega)
    exact ⟨i,mem_sdiff.mpr ⟨d,fun h => no (mem_filter.mp h).2⟩,link⟩
  choose! f fd fl using data
  have label (k : ℕ) (hk : k ∈ P) : (V k).Prime ∧ 2 < V k := by
    obtain ⟨u,n⟩ := mem_filter.mp (mem_erase.mp hk).2
    obtain ⟨p,g⟩ := largeLabel le_rfl u (lt_of_not_ge n)
    exact ⟨p,by omega⟩
  have inj : Set.InjOn f (↑P) := by
    intro k hk l hl eq
    obtain ⟨pk,gk⟩ := label k hk
    obtain ⟨pl,gl⟩ := label l hl
    exact linkUnique pk pl gk gl (fl k hk) (eq.symm ▸ fl l hl)
  have pairs := Finset.card_le_card_of_injOn f (t := down X (N+1) \ exits X N)
    (fun k hk => fd _ hk) inj
  have sub : exits X N ⊆ down X (N+1) := filter_subset _ _
  rw [card_sdiff_of_subset sub] at pairs
  have cnt : A.card+B.card=(up X (N+1)).card :=
    card_filter_add_card_filter_not (s:=U) (fun k => (V k).minFac ≤ X.sqrt)
  have limit := card_le_card sub
  have bal := flow start (N+1)
  exact card_image_le.trans (by omega)

theorem jumpBound {X i N r : ℕ} (size : 2^27 ≤ X.sqrt) (start : 4 ≤ X)
    (hole : HasHole X N) (prior : i+1 ≤ N)
    (rp : r.Prime) (odd : 2 < r) (dr : r ∣ V i) (hi : X < V (i+1)) :
    V (i+1) ≤ X + 2*r*(X.sqrt.primeCounting+3) := by
  classical
  let J := run X (V (i+1)-X) (2*r)
  have dp : 0 < 2*r := by omega
  have sub : J.image (fun i => (2*r)*i) ⊆ insert (4*r) (ordinarySet X N) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨lo,upper⟩ := runInside dp hk
    have evenZ := dvd_mul_of_dvd_left (dvd_mul_right 2 r) k
    have fac := dvd_mul_of_dvd_left (dvd_mul_left r 2) k
    have mem : (2*r)*k ∈ terms N := by
      rcases lt_or_ge ((2*r)*k) (V (i+1)) with lt | ge
      · exact earlier (by omega : i ≤ N) (evEarlier (by omega) evenZ rp fac dr lt)
      rw [show (2*r)*k = V (i+1) by omega]
      exact earlier prior (current _)
    by_cases special : Special X ((2*r)*k)
    · obtain ⟨s,_,sp,eq⟩ := special
      have e := divisorFour rp sp odd (eq ▸ fac)
      exact mem_insert.mpr (.inl (by rw [eq,e]))
    exact mem_insert.mpr (.inr (ordinaryMem start hole mem lo
      ⟨evenZ,special⟩))
  have inj : Function.Injective (fun i => (2*r)*i) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left dp e
  have cnt := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_of_injective _ inj] at cnt
  have ordinary := ordinaryCount size start hole
  have length : J.card+1 ≤ X.sqrt.primeCounting+3 := by omega
  have := (runLower X (V (i+1)-X) dp).trans (Nat.mul_le_mul_left (2*r) length)
  omega

theorem sizeGap {X : ℕ} (size : 2^27 ≤ X.sqrt) : 100*(X.sqrt+3) ≤ X := by
  have sq := Nat.sqrt_le X
  have lo := Nat.mul_le_mul_right X.sqrt (show 101 ≤ X.sqrt by omega)
  omega

/-- Beyond a quarter of the threshold, a second multiple must be the triple. -/
theorem limitSecond {X N i s c : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) (early : i+1 ≤ N)
    (sp : s.Prime) (sx : X < 4*s) (form : (c.Prime ∧ 2<c) ∨ c=4)
    (prev : V (i+1)=c*s) (old : ∀ j, j ≤ i → s ∣ V j → V j = 2*s) :
    c=3 ∧ s ≤ X/3+2*(X.sqrt.primeCounting+3) := by
  have span := sizeGap size
  have pi := piSmall size
  have c3 : 3 ≤ c := by rcases form with h | h <;> omega
  by_cases high : X < V (i+1)
  · have no : ¬2 ∣ V i := fun h =>
      (not_lt_of_ge (landsLow (by omega) hole (by omega : i ≤ N) h)) high
    obtain ⟨r,rp,d,dh⟩ := bridge (rules (gtOne i)).2.2.1
    rw [prev] at d
    have rb : 2 < r := by
      by_contra! h
      have e : r=2 := by have := rp.two_le; omega
      exact no (e ▸ dh)
    have dc : r ∣ c := by
      rcases rp.dvd_mul.mp d with a | b
      · exact a
      have e := (Nat.prime_dvd_prime_iff_eq rp sp).mp b
      have h := old i le_rfl (e ▸ dh)
      exact (no (h.symm ▸ dvd_mul_right _ _)).elim
    have jmp := jumpBound size (by omega) hole early rp rb dh high
    rcases form with ⟨cp,b⟩ | e
    · have eq := (Nat.prime_dvd_prime_iff_eq rp cp).mp dc
      subst r
      rw [prev] at jmp
      have c5 : c < 5 := by
        by_contra! h
        have lo := Nat.mul_le_mul_right (s-2*(X.sqrt.primeCounting+3)) h
        rw [Nat.mul_sub c,show c*(2*(X.sqrt.primeCounting+3)) =
          2*c*(X.sqrt.primeCounting+3) by ring] at lo
        omega
      have := cp.eq_two_or_odd
      rw [show c=3 by omega] at jmp
      omega
    rw [e] at dc
    have := Nat.le_of_dvd (by decide : 0 < 2)
      ((rp.dvd_mul.mp (show r ∣ 2*2 from dc)).elim id id)
    omega
  have lt : c < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_right s h
    omega
  have e : c=3 := by omega
  rw [e] at prev
  omega

theorem highPrimeArc {X N j s : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) (jn : j ≤ N)
    (sp : s.Prime) (sx : X < 4*s) (dj : s ∣ V j) (ne : V j ≠ 2*s) :
    s ≤ X/3+2*(X.sqrt.primeCounting+3) ∧
    ∃ i, i+1 ≤ j ∧ V (i+1) = 3*s ∧ V (i+2) = s ∧ V (i+2+1) = 4*s ∧
         ∀ k, k ≤ i → s ∣ V k → V k = 2*s := by
  classical
  have span := sizeGap size
  have big : 2^27 ≤ s := by omega
  have ex : ∃ t, s ∣ V t ∧ V t ≠ 2*s := ⟨j,dj,ne⟩
  let t := Nat.find ex
  have tj : t ≤ j := Nat.find_min' ex ⟨dj,ne⟩
  have dt : s ∣ V t := (Nat.find_spec ex).1
  have nt : V t ≠ 2*s := (Nat.find_spec ex).2
  have nz : 0 < t := by
    by_contra! h
    rw [show t=0 by omega,initV] at dt
    have := Nat.le_of_dvd (by decide : 0 < 4) dt
    omega
  obtain ⟨i,ei⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
  have old (k : ℕ) (ki : k ≤ i) (dk : s ∣ V k) : V k = 2*s := by
    by_contra bad
    exact Nat.find_min ex (show k < t by omega) ⟨dk,bad⟩
  rw [ei] at dt nt
  obtain ⟨c,type,prev,v⟩ := secondArc big sp dt nt old
  obtain ⟨e,cap⟩ := limitSecond size hole (by omega : i+1 ≤ N) sp sx type prev old
  rw [e] at prev
  refine ⟨cap,i,by omega,prev,v,?_,old⟩
  obtain ⟨l,d,eq,_,pd,_,_,last⟩ := primeProfile big sp v
  have le : l=i := by omega
  subst l
  exact last (Nat.mul_right_cancel sp.pos (pd.symm.trans prev))

theorem primeBound {X N s : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N)
    (sp : s.Prime) (mem : s ∈ terms N) :
    s ≤ X/3+2*(X.sqrt.primeCounting+3) := by
  by_cases small : 4*s ≤ X
  · omega
  have span := sizeGap size
  obtain ⟨j,jn,eq⟩ := locate mem (by omega)
  exact (highPrimeArc size hole jn sp (by omega) (by rw [eq]) (by omega)).1

theorem oddEntry {X N j : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) (jn : j ≤ N)
    (high : X < V (j+1)) (odd : ¬2 ∣ V (j+1)) (lo : V j ≤ X) :
    (V j).minFac ≤ X.sqrt := by
  by_contra! large
  have hu : j ∈ up X (N+1) := mem_filter.mpr ⟨mem_range.mpr (by omega),lo,high⟩
  obtain ⟨sp,gt⟩ := largeLabel le_rfl hu large
  obtain ⟨_,_,_,_,_,four,_,_⟩ := primeProfile (size.trans gt.le) sp rfl
  obtain ⟨_,i,_,_,e,f,_⟩ :=
    highPrimeArc size hole jn sp (high.trans_le four) dvd_rfl (by omega)
  have := uniqueV e
  have eq : i+2=j := this
  rw [eq] at f
  omega

end ShannonPacking

namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

theorem seenFactor {X N x r : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) (mem : x ∈ terms N)
    (rp : r.Prime) (d : r ∣ x) : r ≤ X := by
  by_contra! h
  have span := sizeGap size
  have big : 2^27 ≤ r := by omega
  have even := shownDouble big rp d mem
  obtain ⟨j,jn,eq⟩ := locate even (by omega)
  cases j with
  | zero => rw [initV] at eq; omega
  | succ j =>
    have fresh (z : ℕ) (mz : z ∈ terms j) (dz : r ∣ z) : False :=
      unused j (eq.symm ▸ shownDouble big rp dz mz)
    obtain ⟨s,sp,ds,dh⟩ := bridge (rules (gtOne j)).2.2.1
    rw [eq] at ds
    rcases sp.dvd_mul.mp ds with a | b
    · have e := (Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp a
      have := landsLow (by omega) hole (by omega : j ≤ N) (e ▸ dh)
      omega
    · have e := (Nat.prime_dvd_prime_iff_eq sp rp).mp b
      exact fresh _ (current _) (e ▸ dh)

theorem ordinaryHeight {X N z : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) (mem : z ∈ ordinarySet X N) :
    0 < z ∧ z ≤ X*X := by
  classical
  have span := sizeGap size
  have pi := piSmall size
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  obtain ⟨inside,high,_⟩ := mem_filter.mp (mem_filter.mp hi).1
  have le := Nat.le_of_lt_succ (mem_range.mp inside)
  have old := earlier le (current i)
  refine ⟨by omega,?_⟩
  cases i with
  | zero => rw [initV] at high; omega
  | succ i =>
    obtain ⟨r,rp,d,dh⟩ := bridge (rules (gtOne i)).2.2.1
    have rb : 2 < r := by
      by_contra! bad
      have e : r=2 := by have := rp.two_le; omega
      have := landsLow (by omega) hole (by omega : i ≤ N) (e ▸ dh)
      omega
    have rx := seenFactor size hole old rp d
    have bound := jumpBound size (by omega) hole le rp rb dh high
    calc
      _ ≤ X + 2*r*(X.sqrt.primeCounting+3) := bound
      _ ≤ X + 2*X*(X.sqrt.primeCounting+3) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 rx)) X
      _ = X*(1+2*(X.sqrt.primeCounting+3)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem distinctDivisors {X z : ℕ} (pos : 0 < z) (le : z ≤ X*X) :
    z.primeFactors.card ≤ 2*(Nat.log 2 X+1) := by
  have lower : (2:ℕ)^z.primeFactors.card ≤ ∏ r ∈ z.primeFactors,r := by
    rw [←prod_const]
    apply Finset.prod_le_prod' (fun r hr => (Nat.mem_primeFactors.mp hr).1.two_le)
  have top := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have a := lower.trans ((Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd z)).trans le)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.mul_comm 2, pow_mul,pow_two]
  exact a.trans (Nat.mul_le_mul top.le top.le)

def plain (X : ℕ) := (Icc 1 (2*X.sqrt)).image (fun r => (X/r+1)*r)

noncomputable def reserve (X N : ℕ) :=
  plain X ∪ (ordinarySet X N).biUnion (fun z => z.primeFactors.image (fun r => z+r))

theorem reserveCard {X N : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) :
    (reserve X N).card ≤ 2*X.sqrt+(X.sqrt.primeCounting+1)*(2*(Nat.log 2 X+1)) := by
  classical
  have span := sizeGap size
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply card_image_le.trans; rw [Nat.card_Icc,Nat.add_sub_cancel]
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _z ∈ ordinarySet X N, 2*(Nat.log 2 X+1) := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨pos,le⟩ := ordinaryHeight size hole hz
        exact card_image_le.trans (distinctDivisors pos le)
      _ = (ordinarySet X N).card*(2*(Nat.log 2 X+1)) := sum_const_nat (fun _ _ => rfl)
      _ ≤ _ := Nat.mul_le_mul_right _ (ordinaryCount size (by omega) hole)

theorem nextMultiple {r X z : ℕ} (rp : r.Prime) (d : r ∣ z)
    (high : X < z) (low : z-r ≤ X) : (X/r+1)*r = z := by
  obtain ⟨j,eq⟩ := d
  rw [Nat.mul_comm] at eq
  have lo : X/r < j := (Nat.div_lt_iff_lt_mul rp.pos).mpr (by omega)
  have hi : j-1 ≤ X/r := (Nat.le_div_iff_mul_le rp.pos).mpr (by
    rw [Nat.sub_mul,one_mul]; omega)
  rw [show X/r+1=j by omega,←eq]

def Away (X N i : ℕ) : Prop :=
  X < V i ∧ ¬2 ∣ V i ∧ V i ∉ reserve X N

theorem farEdge {X N i : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) (early : i+1 ≤ N) (far : Away X N (i+1)) :
    ∃ r, r.Prime ∧ 2*X.sqrt < r ∧ r ≤ X ∧ r ∣ V i ∧ r ∣ V (i+1) ∧
    V (i+1) < r*(2*X.sqrt) ∧ (V (i+1)-r ≤ X ∨ (X < 4*r ∧ V (i+1)=5*r)) := by
  classical
  have span := sizeGap size
  have pi := piSmall size
  obtain ⟨hi,odd,no⟩ := far
  obtain ⟨r,rp,d,dh⟩ := bridge (rules (gtOne i)).2.2.1
  have rb : 2 < r := by
    by_contra! bad
    have e : r=2 := by have := rp.two_le; omega
    exact odd (e ▸ d)
  have rx := seenFactor size hole (earlier early (current _)) rp d
  have alt : 2*X.sqrt < r ∧ (V (i+1)-r ≤ X ∨ (X < 4*r ∧ V (i+1)=5*r)) := by
    rcases le_or_gt (V (i+1)-r) X with lo | upper
    · refine ⟨?_,Or.inl lo⟩
      by_contra! small
      exact no (mem_union.mpr (.inl (mem_image.mpr
        ⟨r,mem_Icc.mpr ⟨rp.pos,small⟩,nextMultiple rp d hi lo⟩)))
    have res := rp.eq_two_or_odd
    have even : 2 ∣ V (i+1)-r := by omega
    have dr := Nat.dvd_sub d (dvd_refl r)
    have mem := evEarlier (by omega) even rp dr dh (by omega)
    by_cases special : Special X (V (i+1)-r)
    · obtain ⟨s,_,sp,eq⟩ := special
      have e := divisorFour rp sp rb (eq ▸ dr)
      exact ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
    have x := ordinaryMem (by omega) hole (earlier (by omega : i ≤ N) mem)
      upper ⟨even,special⟩
    have y := Nat.mem_primeFactors.mpr ⟨rp,dr,by omega⟩
    exact (no (mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨_,x,mem_image.mpr ⟨r,y,by omega⟩⟩)))).elim
  refine ⟨r,rp,alt.1,rx,dh,d,?_,alt.2⟩
  have sq := Nat.lt_succ_sqrt X
  have h := jumpBound size (by omega) hole early rp rb dh hi
  have large := alt.1
  have lo : X < r*(X.sqrt+1) := sq.trans_le
    (Nat.mul_le_mul_right _ (by omega : X.sqrt+1 ≤ r))
  calc
    _ ≤ X+2*r*(X.sqrt.primeCounting+3) := h
    _ < r*(X.sqrt+1)+2*r*(X.sqrt.primeCounting+3) := Nat.add_lt_add_right lo _
    _ = r*(X.sqrt+1+2*(X.sqrt.primeCounting+3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)


theorem mustThree {X r m : ℕ} (high : X < m) (odd : ¬2 ∣ m) (dr : r ∣ m)
    (low : m-r ≤ X) (rx : r ≤ X) (large : X < 4*r) : m=3*r := by
  obtain ⟨j,eq⟩ := dr
  have small : j < 5 := Nat.lt_of_mul_lt_mul_left
    (show r*j < r*5 by rw [←eq]; omega)
  interval_cases j <;> simp only [Nat.mul_comm r] at eq <;> omega

/-- Two consecutive high odd values cannot both escape the reserve set. -/
theorem noNearby {X N i : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) (early : i+1+1 ≤ N)
    (far : Away X N (i+1)) (nextFar : Away X N (i+1+1)) : False := by
  obtain ⟨r,rp,_,rx,_,d,lo,left⟩ := farEdge size hole (by omega : i+1 ≤ N) far
  obtain ⟨s,sp,big,_,dh,dn,_,right⟩ := farEdge size hole early nextFar
  have e : s=r := by
    obtain ⟨u,eu⟩ := d
    rcases sp.dvd_mul.mp (eu ▸ dh) with a | b
    · exact (Nat.prime_dvd_prime_iff_eq sp rp).mp a
    have vp := gtOne (i+1)
    have up : 0 < u := by
      by_contra! h
      rw [show u=0 by omega,Nat.mul_zero] at eu
      omega
    have us := Nat.le_of_dvd up b
    have low := Nat.lt_of_mul_lt_mul_left
      (show r*u < r*(2*X.sqrt) by rw [←eu]; exact lo)
    omega
  subst s
  have diff : V (i+1) ≠ V (i+1+1) := fun h => by have := uniqueV h; omega
  have pair : X < 4*r ∧ (V (i+1) = 3*r ∨ V (i+1+1) = 3*r) := by
    rcases left with a | ⟨high,eq⟩ <;> rcases right with b | ⟨high',eq'⟩
    · exact (diff ((nextMultiple rp d far.1 a).symm.trans
        (nextMultiple rp dn nextFar.1 b))).elim
    · exact ⟨high',.inl (mustThree far.1 far.2.1 d a rx high')⟩
    · exact ⟨high,.inr (mustThree nextFar.1 nextFar.2.1 dn b rx high)⟩
    · omega
  obtain ⟨_,j,ji,three,sr,_⟩ :=
    highPrimeArc size hole (by omega : i+1 ≤ N) rp pair.1 d
      (fun h => far.2.1 (h.symm ▸ dvd_mul_right _ _))
  rcases pair.2 with a | b
  · have eq := uniqueV (three.trans a.symm)
    have := nextFar.1
    rw [show j=i by omega] at sr
    change V (i+1+1)=r at sr
    omega
  have := uniqueV (three.trans b.symm)
  omega

noncomputable def highOdds (X N : ℕ) :=
  (range (N+1)).filter (fun i => X < V i ∧ ¬2 ∣ V i)

theorem oddCount {X N : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) :
    (highOdds X N).card ≤
      2*(2*X.sqrt+(X.sqrt.primeCounting+1)*(2*(Nat.log 2 X+1))) + X.sqrt.primeCounting := by
  classical
  let R := (highOdds X N).filter (fun i => V i ∈ reserve X N)
  let F := (highOdds X N).filter (fun i => V i ∉ reserve X N)
  let A := (up X (N+1)).filter (fun i => (V i).minFac ≤ X.sqrt)
  have span := sizeGap size
  have ar : A.card ≤ X.sqrt.primeCounting :=
    upCount A (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have rc : R.card ≤ (reserve X N).card :=
    card_le_card_of_injOn V (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ e => uniqueV e)
  have data (i : ℕ) (hi : i ∈ F) : 0 < i ∧ i ≤ N ∧ Away X N i := by
    obtain ⟨h,no⟩ := mem_filter.mp hi
    obtain ⟨m,gt,odd⟩ := mem_filter.mp h
    have nz : 0 < i := by
      by_contra! zero
      rw [show i=0 by omega,initV] at gt
      omega
    exact ⟨nz,Nat.le_of_lt_succ (mem_range.mp m),gt,odd,no⟩
  have sub : Set.MapsTo (fun i => i-1) (↑F) (↑(A ∪ R)) := by
    intro i hi
    obtain ⟨nz,le,far⟩ := data i hi
    cases i with
    | zero => omega
    | succ i =>
      change i ∈ A ∪ R
      by_cases low : V i ≤ X
      · have uc : i ∈ up X (N+1) := mem_filter.mpr
          ⟨mem_range.mpr (by omega),low,far.1⟩
        exact mem_union.mpr (.inl (mem_filter.mpr ⟨uc,oddEntry size hole
          (by omega) far.1 far.2.1 low⟩))
      have odd : ¬2 ∣ V i := fun h =>
        (not_lt_of_ge (landsLow (by omega) hole (by omega : i ≤ N) h)) far.1
      have got : V i ∈ reserve X N := by
        by_contra no
        cases i with
        | zero => rw [initV] at low; omega
        | succ i => exact noNearby size hole le ⟨lt_of_not_ge low,odd,no⟩ far
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (by omega),lt_of_not_ge low,odd⟩,got⟩))
  have inj : Set.InjOn (fun i => i-1) (↑F) := by
    intro i hi j hj eq
    have := (data _ hi).1
    have := (data _ hj).1
    change i-1=j-1 at eq
    omega
  have count := (card_le_card_of_injOn _ sub inj).trans (card_union_le _ _)
  have limit := reserveCard size hole
  have split : R.card+F.card=(highOdds X N).card :=
    card_filter_add_card_filter_not (s:=highOdds X N) (fun i => V i ∈ reserve X N)
  omega

end ShannonPacking

namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

def primeCut (X : ℕ) := X/3+2*(X.sqrt.primeCounting+3)

theorem cutEstimate (X : ℕ) :
    (primeCut X).primeCounting ≤ (X/3).primeCounting + 2*(X.sqrt.primeCounting+3) := by
  rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting]
  have sub : (primeCut X).primesLE ⊆ (X/3).primesLE ∪ Icc (X/3+1) (primeCut X) := by
    intro p hp
    obtain ⟨le,pp⟩ := Nat.mem_primesLE.mp hp
    rcases le_or_gt p (X/3) with h | h
    · exact mem_union.mpr (.inl (Nat.mem_primesLE.mpr ⟨h,pp⟩))
    exact mem_union.mpr (.inr (mem_Icc.mpr ⟨h,le⟩))
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at count
  unfold primeCut at *
  omega

theorem lowerPart {X N : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) :
    ((range (N+1)).filter (fun i => V i ≤ X)).card + X.primeCounting ≤
      X + (primeCut X).primeCounting := by
  classical
  let L := (range (N+1)).filter (fun i => V i ≤ X)
  let A := X.primesLE \ (primeCut X).primesLE
  have dis : Disjoint (L.image V) A := by
    apply Finset.disjoint_left.mpr
    intro z hz hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨m,no⟩ := mem_sdiff.mp hA
    have pp := Nat.prime_of_mem_primesLE m
    have early := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    have cap := primeBound size hole pp (earlier early (current i))
    exact no (Nat.mem_primesLE.mpr ⟨cap,pp⟩)
  have incl : L.image V ∪ A ⊆ Icc 1 X := by
    intro z hz
    rcases mem_union.mp hz with m | m
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      exact mem_Icc.mpr ⟨(gtOne i).le,(mem_filter.mp hi).2⟩
    obtain ⟨le,pp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp m).1
    exact mem_Icc.mpr ⟨pp.pos,le⟩
  have card := card_le_card incl
  rw [card_union_of_disjoint dis,card_image_of_injective _ uniqueV,Nat.card_Icc] at card
  have num : X.primeCounting ≤ A.card + (primeCut X).primeCounting := by
    rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting]
    have sub : X.primesLE ⊆ A ∪ (primeCut X).primesLE := by
      intro p hp
      by_cases h : p ∈ (primeCut X).primesLE
      · exact mem_union.mpr (.inr h)
      exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hp,h⟩))
    exact (card_le_card sub).trans (card_union_le _ _)
  change L.card + X.primeCounting ≤ _
  omega

theorem highEvenPart {X N : ℕ} (size : 2^27 ≤ X.sqrt)
    (hole : HasHole X N) :
    ((range (N+1)).filter (fun i => X < V i ∧ 2 ∣ V i)).card + (X/4).primeCounting ≤
      (primeCut X).primeCounting + X.sqrt.primeCounting + 1 := by
  classical
  let U := (range (N+1)).filter (fun i => X < V i ∧ 2 ∣ V i)
  let D := U.filter (fun i => Special X (V i))
  let R := U.filter (fun i => ¬Special X (V i))
  have span := sizeGap size
  have rc : R.card ≤ X.sqrt.primeCounting+1 := by
    refine le_trans ?_ (ordinaryCount size (by omega) hole)
    apply card_le_card_of_injOn V
    · intro i hi
      obtain ⟨u,n⟩ := mem_filter.mp hi
      obtain ⟨m,h,e⟩ := mem_filter.mp u
      exact ordinaryMem (by omega) hole
        (earlier (Nat.le_of_lt_succ (mem_range.mp m)) (current _)) h ⟨e,n⟩
    exact fun _ _ _ _ eq => uniqueV eq
  let T := (primeCut X).primesLE \ (X/4).primesLE
  have info (i : ℕ) (hi : i ∈ D) : V i / 4 ∈ T ∧ V i = 4*(V i/4) := by
    obtain ⟨u,s,_,sp,eq⟩ := mem_filter.mp hi
    obtain ⟨m,h,_⟩ := mem_filter.mp u
    have le := Nat.le_of_lt_succ (mem_range.mp m)
    have ds : s ∣ V i := eq.symm ▸ dvd_mul_left s 4
    have cap := (highPrimeArc size hole le sp (by omega) ds (by omega)).1
    rw [show V i/4 = s by omega]
    refine ⟨mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨cap,sp⟩,?_⟩,eq⟩
    intro got
    have := (Nat.mem_primesLE.mp got).1
    omega
  have dc : D.card ≤ T.card := by
    apply card_le_card_of_injOn (fun i => V i/4) (fun _ h => (info _ h).1)
    intro i hi j hj eq
    apply uniqueV
    have a := (info _ hi).2
    have b := (info _ hj).2
    change V i/4 = V j/4 at eq
    omega
  have sub : (X/4).primesLE ⊆ (primeCut X).primesLE := by
    intro p hp
    obtain ⟨le,pp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by unfold primeCut; omega,pp⟩
  have cnt : T.card = (primeCut X).primeCounting - (X/4).primeCounting := by
    unfold T
    rw [card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  have less := card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at less
  have split : D.card+R.card=U.card :=
    card_filter_add_card_filter_not (s:=U) (fun i => Special X (V i))
  change U.card + (X/4).primeCounting ≤ _
  omega

/-- A count of high terms gives a necessary prime-counting inequality at any even hole. -/
theorem deficit {X N : ℕ} (big : 2^54 ≤ X)
    (hole : HasHole X N) :
    N+4 + X.primeCounting + (X/4).primeCounting ≤
      X + 2*(X/3).primeCounting + 8*X.sqrt*(Nat.log 2 X+1) := by
  have size : 2^27 ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
  have lo := lowerPart size hole
  have evens := highEvenPart size hole
  have odds := oddCount size hole
  have ct := cutEstimate X
  have pi := piSmall size
  have rate : 55 ≤ Nat.log 2 X+1 := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 2) big)
  let hi := (range (N+1)).filter (fun i => X < V i)
  have total : ((range (N+1)).filter (fun i => V i ≤ X)).card + hi.card = N+1 := by
    have s := card_filter_add_card_filter_not (s:=range (N+1)) (fun i => V i ≤ X)
    simpa only [Nat.not_le,hi,card_range] using s
  have split := card_filter_add_card_filter_not (s:=hi) (fun i => 2 ∣ V i)
  simp only [hi,filter_filter] at split
  unfold highOdds at odds
  unfold hi at total
  let E := Nat.log 2 X+1
  have cross := Nat.mul_le_mul_right E (show X.sqrt.primeCounting+1 ≤ X.sqrt by omega)
  have extra := Nat.mul_le_mul_left X.sqrt (show 55 ≤ E from rate)
  rw [show (X.sqrt.primeCounting+1)*(2*(Nat.log 2 X+1)) =
    2*((X.sqrt.primeCounting+1)*E) by unfold E; ring] at odds
  rw [Nat.mul_assoc 8]
  change _ ≤ X + 2*(X/3).primeCounting + 8*(X.sqrt*E)
  omega

end ShannonPacking

namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

def weight (m k : ℕ) := 2^(3*m-k) * (3*m).choose k

theorem weightRatio {m k : ℕ} (lt : k < 3*m) :
    weight m (k+1) * (2*(k+1)) = weight m k * (3*m-k) := by
  unfold weight
  rw [show 3*m-k=3*m-(k+1)+1 by omega,pow_succ,
    ←show 3*m-k=3*m-(k+1)+1 by omega]
  have h := Nat.choose_succ_right_eq (3*m) k
  calc
    _ = (2^(3*m-(k+1))*2)*((3*m).choose (k+1)*(k+1)) := by ring
    _ = _ := by rw [h]; ring

theorem weightMax {m k : ℕ} (le : k ≤ 3*m) : weight m k ≤ weight m m := by
  rcases le_or_gt m k with ge | lt
  · induction k, ge using Nat.le_induction with
    | base => exact le_rfl
    | succ k mk ih =>
      have l : weight m (k+1) ≤ weight m k := by
        apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*(k+1))
        rw [weightRatio (by omega)]
        exact Nat.mul_le_mul_left _ (by omega)
      exact l.trans (ih (by omega))
  · have step (i : ℕ) (h : i < m) : weight m i ≤ weight m (i+1) := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*(i+1))
      rw [weightRatio (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)
    have all (j : ℕ) (low : k ≤ j) (high : j ≤ m) : weight m k ≤ weight m j := by
      induction j, low using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (step _ (by omega))
    exact all m lt.le le_rfl

theorem weightedBinomial (m : ℕ) :
    27^m ≤ (3*m+1)*(2^(2*m)*(3*m).choose m) := by
  have total : 27^m = ∑ k ∈ range (3*m+1), weight m k := by
    rw [show (27:ℕ)=(1+2)^3 by decide,←pow_mul,add_pow]
    simp only [one_pow,one_mul,Nat.cast_id,weight]
  have cap : (∑ k ∈ range (3*m+1),weight m k) ≤ ∑ _k ∈ range (3*m+1),weight m m :=
    sum_le_sum (fun _ hk => weightMax (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [sum_const_nat (fun _ _ => rfl),card_range] at cap
  rw [total]
  simpa only [weight,show 3*m-m = 2*m by omega] using cap

/-- A prime in the middle interval makes no carry in the weighted binomial coefficient. -/
theorem absentMiddle {X m p : ℕ} (mx : m=X/3) (mp : 0 < m)
    (pp : p.Prime) (upper : p ≤ m) (lower : X/4 < p) (large : X.sqrt < p) :
    ((3*m).choose m).factorization p = 0 := by
  have xlt := Nat.sqrt_lt'.mp large
  have b : Nat.log p (3*m) < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  rw [Nat.factorization_choose pp (by omega) b]
  simp only [card_eq_zero,filter_eq_empty_iff,mem_Ico,not_le,and_imp]
  intro j hj low
  rw [show j=1 by omega,pow_one,Nat.mod_eq_sub_mod upper,
      Nat.mod_eq_of_lt (by omega : m-p < p),
      Nat.mod_eq_sub_mod (by omega : 3*m-m ≥ p),
      Nat.mod_eq_sub_mod (by omega : 3*m-m-p ≥ p),
      Nat.mod_eq_of_lt (by omega : 3*m-m-p-p < p)]
  omega

theorem primeProduct {X m : ℕ} (le : 3*m ≤ X) :
    ∏ p ∈ X.primesLE, p ^ ((3*m).choose m).factorization p = (3*m).choose m := by
  let f (p : ℕ) := p ^ ((3*m).choose m).factorization p
  have sub : X.primesLE ⊆ range (X+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
  have rm : range (3*m+1) ⊆ range (X+1) := range_mono (by omega)
  have big : ∏ p ∈ range (3*m+1), f p = ∏ p ∈ range (X+1), f p := by
    apply prod_subset rm
    intro p _ h
    have lt : 3*m < p := by have := mt mem_range.mpr h; omega
    unfold f
    rw [Nat.factorization_choose_eq_zero_of_lt lt,pow_zero]
  have small : ∏ p ∈ X.primesLE, f p = ∏ p ∈ range (X+1), f p := by
    apply prod_subset sub
    intro p hp h
    have no : ¬p.Prime := fun pp => h (Nat.mem_primesLE.mpr
      ⟨Nat.le_of_lt_succ (mem_range.mp hp),pp⟩)
    unfold f
    rw [Nat.factorization_eq_zero_of_not_prime _ no,pow_zero]
  exact small.trans (big.symm.trans (Nat.prod_pow_factorization_choose _ _ (by omega)))

theorem splitPower {X m : ℕ} (mx : m=X/3) (mp : 0 < m) (small : X.sqrt ≤ X/4)
    (e : ℕ) (exp : X < 2^e) :
    (3*m).choose m * (∏ p ∈ m.primesLE \ (X/4).primesLE, p) ≤
      (2^e)^(X.sqrt.primeCounting + (X.primeCounting-m.primeCounting)) * 4^m := by
  classical
  let W := m.primesLE \ (X/4).primesLE
  let T := X.sqrt.primesLE ∪ (X.primesLE \ m.primesLE)
  have subM := Nat.primesLE_mono (show m ≤ X by omega)
  have subW : W ⊆ X.primesLE := fun p hp => subM (mem_sdiff.mp hp).1
  have subT : T ⊆ X.primesLE := by
    intro p hp
    rcases mem_union.mp hp with a | b
    · exact Nat.primesLE_mono (by omega : X.sqrt ≤ X) a
    exact (mem_sdiff.mp b).1
  have bound : T.card ≤ X.sqrt.primeCounting + (X.primeCounting-m.primeCounting) := by
    unfold T
    have h := card_union_le X.sqrt.primesLE (X.primesLE \ m.primesLE)
    rw [card_sdiff_of_subset subM,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at h
    exact h
  have prodRestrict (U : Finset ℕ) (sub : U ⊆ X.primesLE) (f : ℕ → ℕ) :
      (∏ p ∈ U, f p) = ∏ p ∈ X.primesLE, if p ∈ U then f p else 1 := by
    rw [←prod_filter]
    congr 1
    ext p
    simp only [mem_filter]
    exact ⟨fun h => ⟨sub h,h⟩,fun h => h.2⟩
  have prime : (∏ p ∈ m.primesLE,p) ≤ 4^m := by
    rw [←primorial_eq_prod_primesLE]
    exact primorial_le_four_pow m
  have cost : (∏ _p ∈ T, (2:ℕ)^e) ≤
      (2^e)^(X.sqrt.primeCounting + (X.primeCounting-m.primeCounting)) := by
    rw [prod_const]
    exact Nat.pow_le_pow_right (Nat.pow_pos (by decide)) bound
  refine le_trans ?_ (Nat.mul_le_mul cost prime)
  rw [←primeProduct (X:=X) (by omega : 3*m ≤ X),prodRestrict W subW (fun p => p),
      prodRestrict T subT (fun _ => 2^e),prodRestrict _ subM (fun p => p),
      ←prod_mul_distrib,←prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  have pp := Nat.prime_of_mem_primesLE hp
  have m1 := Nat.pow_factorization_choose_le (k:=m) (p:=p) (by omega : 0 < 3*m)
  by_cases win : p ∈ W
  · obtain ⟨pm,no⟩ := mem_sdiff.mp win
    have low : X/4 < p := by
      by_contra! h
      exact no (Nat.mem_primesLE.mpr ⟨h,pp⟩)
    have out : p ∉ T := by
      intro got
      rcases mem_union.mp got with a | b
      · have := (Nat.mem_primesLE.mp a).1; omega
      exact (mem_sdiff.mp b).2 pm
    rw [if_pos win,if_neg out,if_pos pm,absentMiddle mx mp pp
      (Nat.mem_primesLE.mp pm).1 low (by omega),pow_zero]
  rw [if_neg win,mul_one]
  by_cases tc : p ∈ T
  · rw [if_pos tc]
    have base : p ^ ((3*m).choose m).factorization p ≤ 2^e := by omega
    refine base.trans (Nat.le_mul_of_pos_right _ ?_)
    split <;> first | exact pp.pos | decide
  have pm : p ∈ m.primesLE := by
    by_contra no
    exact tc (mem_union.mpr (.inr (mem_sdiff.mpr ⟨hp,no⟩)))
  have large : X.sqrt < p := by
    by_contra! h
    exact tc (mem_union.mpr (.inl (Nat.mem_primesLE.mpr ⟨h,pp⟩)))
  have pow := Nat.sqrt_lt'.mp large
  rw [if_neg tc,if_pos pm,one_mul]
  exact (Nat.pow_le_pow_right pp.pos (Nat.factorization_choose_le_one (by omega))).trans
    (by rw [pow_one])

theorem windowPower {X m e : ℕ} (mx : m=X/3) (ep : 3 ≤ e) (lo : 2^(e-1) ≤ X) :
    2^((e-3)*(m.primeCounting-(X/4).primeCounting)) ≤
      (∏ p ∈ m.primesLE \ (X/4).primesLE, p) ∧
    (e-3)*(m.primeCounting-(X/4).primeCounting) ≤ 2*m := by
  let W := m.primesLE \ (X/4).primesLE
  have sub := Nat.primesLE_mono (by omega : X/4 ≤ m)
  have size : W.card = m.primeCounting-(X/4).primeCounting := by
    unfold W
    rw [card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  have low : 2^((e-3)*W.card) ≤ ∏ p ∈ W, p := by
    rw [pow_mul,←prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    obtain ⟨pm,no⟩ := mem_sdiff.mp hp
    have big : X/4 < p := by
      by_contra! h
      exact no (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primesLE pm⟩)
    rw [show e-1=e-3+2 by omega,pow_add] at lo
    omega
  have high : (∏ p ∈ W,p) ≤ 2^(2*m) := by
    rw [pow_mul]
    refine le_trans ?_ (primorial_le_four_pow m)
    rw [primorial_eq_prod_primesLE]
    exact prod_le_prod_of_subset_of_one_le' (fun _ hp => (mem_sdiff.mp hp).1)
      (fun p hp _ => (Nat.prime_of_mem_primesLE hp).pos)
  rw [←size]
  exact ⟨low,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (low.trans high)⟩

theorem weightedExponents {m e a u B P : ℕ} (small : 3*m+1 ≤ 2^e)
    (base : 27^m ≤ (3*m+1)*(2^(2*m)*B))
    (window : 2^u ≤ P) (product : B*P ≤ (2^e)^a*4^m) :
    6*m + 8*u ≤ 8*e + 8*(e*a) := by
  have h : 27^m*2^u ≤ (2:ℕ)^(e+2*m+e*a+2*m) := by
    calc
      _ ≤ ((3*m+1)*(2^(2*m)*B))*P := Nat.mul_le_mul base window
      _ = (3*m+1)*2^(2*m)*(B*P) := by ring
      _ ≤ 2^e*2^(2*m)*((2^e)^a*4^m) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ small) product
      _ = _ := by
        rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
        congr 1; omega
  have lower : (2:ℕ)^(38*m) ≤ (27^m)^8 := by
    rw [pow_mul,←pow_mul 27,Nat.mul_comm m,pow_mul 27]
    exact Nat.pow_le_pow_left (by decide) m
  have large := Nat.pow_le_pow_left h 8
  rw [Nat.mul_pow,←pow_mul 2,←pow_mul 2] at large
  have final := (Nat.mul_le_mul_right _ lower).trans large
  rw [←pow_add] at final
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp final
  omega

theorem piInequality {X : ℕ} (big : 2^54 ≤ X) :
    let m := X/3
    let e := Nat.log 2 X+1
    let w := m.primeCounting - (X/4).primeCounting
    26*w ≤ m ∧
    6*m + 8*(e*w) ≤ 8*e+8*(e*(X.sqrt.primeCounting + (X.primeCounting-m.primeCounting))) + 24*w := by
  let m := X/3
  let e := Nat.log 2 X+1
  let w := m.primeCounting - (X/4).primeCounting
  have ep : 55 ≤ e := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 2) big)
  have size : 2^27 ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
  have span := sizeGap size
  have hi : X < 2^e := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have lo : 2^(e-1) ≤ X := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have slow := splitPower (rfl : m=X/3) (by unfold m; omega) (by omega) e hi
  obtain ⟨pow,limit⟩ := windowPower (rfl : m=X/3) (by omega : 3 ≤ e) lo
  have data := weightedExponents (by unfold m; omega : 3*m+1 ≤ 2^e) (weightedBinomial m) pow slow
  change (e-3)*w ≤ 2*m at limit
  have div := (Nat.mul_le_mul_right w (by omega : 52 ≤ e-3)).trans limit
  have le := Nat.mul_le_mul_right w (by omega : 3 ≤ e)
  change 6*m + 8*((e-3)*w) ≤ _ at data
  rw [Nat.sub_mul] at data
  change 26*w ≤ m ∧ 6*m + 8*(e*w) ≤
    8*e+8*(e*(X.sqrt.primeCounting + (X.primeCounting-m.primeCounting))) + 24*w
  exact ⟨by omega,by omega⟩

theorem reserveError {X : ℕ} (big : 2^54 ≤ X) :
    let e := Nat.log 2 X+1
    1000*(X.sqrt*e*e) ≤ X := by
  let e := Nat.log 2 X+1
  have ep : 55 ≤ e := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 2) big)
  have growth : 800*e^3 ≤ X.sqrt := Nat.le_sqrt.mpr (by
    have lg := (cubicGrowth (Nat.log 2 X) (by omega)).trans
      (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
    simpa only [e,pow_two] using lg)
  have rate : 1000*e^2 ≤ X.sqrt := by
    have h := Nat.mul_le_mul_right (e^2) (by omega : 2 ≤ e)
    rw [show e*e^2=e^3 by ring] at h
    omega
  change 1000*(X.sqrt*e*e) ≤ X
  rw [show 1000*(X.sqrt*e*e)=X.sqrt*(1000*e^2) by ring]
  exact (Nat.mul_le_mul_left X.sqrt rate).trans (Nat.sqrt_le X)

/-- Every missing even below a large threshold forces a quantitative deficit. -/
theorem deficitRate {X N : ℕ} (big : 2^54 ≤ X)
    (hole : HasHole X N) :
    N+4 < X ∧ X < 5*(Nat.log 2 X+1)*(X-(N+4)) := by
  let e := Nat.log 2 X+1
  let m := X/3
  let w := m.primeCounting-(X/4).primeCounting
  have ep : 55 ≤ e := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 2) big)
  have size : 2^27 ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
  have pi := piSmall size
  have er : 1000*(X.sqrt*e*e) ≤ X := reserveError big
  obtain ⟨wm,ic⟩ := piInequality big
  have delta := deficit big hole
  have a := Nat.monotone_primeCounting (show m ≤ X by unfold m; omega)
  have b := Nat.monotone_primeCounting (show X/4 ≤ m by unfold m; omega)
  have combined : (N+4) + (X.sqrt.primeCounting+(X.primeCounting-m.primeCounting)) ≤
      X + w + 9*X.sqrt*e := by
    have se := Nat.le_mul_of_pos_right X.sqrt (by omega : 0 < e)
    rw [Nat.mul_assoc 8] at delta
    rw [Nat.mul_assoc 9]
    unfold w m e at *
    omega
  have scaled := Nat.mul_le_mul_left e combined
  rw [Nat.mul_add e (N+4),Nat.mul_add e (X+w),Nat.mul_add e X,
    show e*(9*X.sqrt*e)=9*(X.sqrt*e*e) by ring] at scaled
  have eSmall : e ≤ X.sqrt*e*e := by
    have se := Nat.le_mul_of_pos_left e (by omega : 0 < X.sqrt)
    exact se.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < e))
  have win : 5*(e*(N+4))+X < 5*(e*X) := by
    change 26*w ≤ m at wm
    change 6*m+8*(e*w) ≤ 8*e + 8*(e*(X.sqrt.primeCounting+
      (X.primeCounting-m.primeCounting))) +24*w at ic
    have : X ≤ 3*m+2 := by unfold m; omega
    omega
  have lt : N+4 < X := Nat.lt_of_mul_lt_mul_left (show e*(N+4) < e*X by omega)
  refine ⟨lt,?_⟩
  change X < 5*e*(X-(N+4))
  rw [Nat.mul_assoc,Nat.mul_sub]
  have := Nat.mul_le_mul_left e lt.le
  omega

end ShannonPacking

namespace ShannonPacking
open OMA.S_oeis_a384275 Finset

theorem leastAbsentEven (t : ℕ) :
    ∃ X, 0 < X ∧ 2 ∣ X ∧ X ∉ terms t ∧
      ∀ z, 0 < z → z < X → 2 ∣ z → z ∈ terms t := by
  classical
  let bound := (terms t).toFinset.sup id
  have large : 2*(bound+1) ∉ terms t := by
    intro m
    have le : 2*(bound+1) ≤ bound :=
      Finset.le_sup (f:=id) (List.mem_toFinset.mpr m)
    omega
  have someX : ∃ X, 0 < X ∧ 2 ∣ X ∧ X ∉ terms t :=
    ⟨2*(bound+1),by omega,dvd_mul_right 2 _,large⟩
  obtain ⟨p,e,n⟩ := Nat.find_spec someX
  refine ⟨Nat.find someX,p,e,n,?_⟩
  intro z zp lt ev
  by_contra no
  exact Nat.find_min someX lt ⟨zp,ev,no⟩

theorem boundedFixed {n : ℕ} (hn : 4 ≤ n) (fixed : a n=n) :
    n < 2^54 ∧ ∃ X, 0 < X ∧ X < 2^54 ∧ 2 ∣ X ∧ X ∉ terms (n-4) ∧
      ∀ z, 0 < z → z < X → 2 ∣ z → z ∈ terms (n-4) := by
  obtain ⟨X,pos,ev,miss,full⟩ := leastAbsentEven (n-4)
  have nx : X < 2^54 := by
    by_contra! big
    obtain ⟨lo,rate⟩ := deficitRate big (N:=n-4) ⟨X,pos,le_rfl,ev,miss⟩
    rw [show n-4+4=n by omega] at lo rate
    have comp : ¬n.Prime := fun p => ShannonPrimeIndex.odd_prime_not_fixed p (by omega) fixed
    exact tailObstruction hn comp lo big full rate fixed
  have above := (deficitRate (le_rfl : 2^54 ≤ (2:ℕ)^54)
    (N:=n-4) ⟨X,pos,nx.le,ev,miss⟩).1
  exact ⟨by omega,X,pos,nx,ev,miss,full⟩

/-- An unconditional finite bound for all fixed points of A384275. -/
theorem noLargeFixed {n : ℕ} (big : 2^54 ≤ n) : a n ≠ n := by
  intro fixed
  exact (not_lt_of_ge big) (boundedFixed (by omega) fixed).1

end ShannonPacking

theorem OMA.solution : OMA.R_oeis_a384275_R1_H2_R1_H1_R2.H1 := by
  intro n hn fixed
  exact ShannonPacking.boundedFixed hn fixed
