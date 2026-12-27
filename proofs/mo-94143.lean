import OMAStatements.S_mo_94143

/-!
# Sharp uniform bounds for the MathOverflow product series

Hedonist's question https://mathoverflow.net/q/94143 asks for a lower bound.
A comment by fedja suggested the logarithmic scale. The statement formalized
in Open Math Agents covers the example s = 1. Here we also treat every
positive integer s and identify both extrema of S(s) - log₂(s+1).

The main results are `bounds` and `sharp`. More generally, `minimizers` gives
the complete list of indices minimizing S(s) - log₂(s+x) for every x ≥ 9/10.
The proof uses Bernoulli's inequality to compare intervals of inputs and
integer arithmetic to enclose a finite number of restarted sums.

For prior work on the distinct offset S(s) - log₂(s), see Chen Yanxi,
"Sharp logarithmic bounds and oscillations in a dyadic product series",
https://github.com/yxchen-leo/dyadic-series. The proof here is independent.
The original s = 1 example is included to match the catalogue declaration.
Local proof for @dataventurex.
-/

namespace DyadicSeries

open Finset

/-- The sum in the question, with the empty product contributing 1. -/
noncomputable def series (s : ℕ) : ℝ :=
  ∑' k : ℕ, ∏ i ∈ Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ i) ^ s)

/-- Offset from the shifted logarithm. -/
noncomputable def deviation (s : ℕ) : ℝ :=
  series s - Real.logb 2 ((s : ℝ) + 1)

noncomputable def factor (s i : ℕ) : ℝ := 1 - (1 - 1 / (2 : ℝ)^i)^s

noncomputable def term (s b n : ℕ) : ℝ :=
  ∏ i ∈ range n, factor s (b + (i + 1))

/-- The sum restarted just after level b, with its own empty product. -/
noncomputable def tail (s b : ℕ) : ℝ := ∑' n, term s b n

lemma unit_mem (i : ℕ) :
    0 ≤ 1 - 1 / (2 : ℝ)^i ∧ 1 - 1 / (2 : ℝ)^i ≤ 1 := by
  have h : (1 : ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ h (by positivity)),
    sub_le_self _ (by positivity)⟩

lemma factor_nn (s i : ℕ) : 0 ≤ factor s i :=
  sub_nonneg.mpr (pow_le_one₀ (unit_mem i).1 (unit_mem i).2)

lemma factor_le (s i : ℕ) : factor s i ≤ 1 :=
  sub_le_self _ (pow_nonneg (unit_mem i).1 s)

lemma factor_bound (s i : ℕ) : factor s i ≤ (s : ℝ) / 2^i := by
  have h := (unit_mem i).1
  have a := one_add_mul_le_pow (a := -(1 / (2 : ℝ)^i)) (by linarith) s
  rw [← sub_eq_add_neg] at a
  unfold factor
  simp only [div_eq_mul_inv, one_mul] at a ⊢
  linarith

lemma term_next (s b n : ℕ) : term s b (n+1) = term s b n * factor s (b+(n+1)) :=
  prod_range_succ _ _

lemma term_nn (s b n : ℕ) : 0 ≤ term s b n :=
  prod_nonneg (fun _ _ => factor_nn _ _)

lemma term_le (s b n : ℕ) : term s b n ≤ 1 :=
  prod_le_one (fun _ _ => factor_nn _ _) (fun _ _ => factor_le _ _)

lemma summable_term (s b : ℕ) : Summable (term s b) := by
  have h := (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹)
    (by norm_num) (by norm_num)).mul_left ((s : ℝ) + 1)
  apply Summable.of_nonneg_of_le (term_nn s b) _ h
  intro n
  cases n with
  | zero => simp [term]
  | succ n =>
    calc
      term s b (n+1) ≤ 1 * factor s (b+(n+1)) :=
        (term_next s b n).trans_le (mul_le_mul_of_nonneg_right (term_le _ _ _)
          (factor_nn _ _))
      _ ≤ (s : ℝ) / 2^(b+(n+1)) := by rw [one_mul]; exact factor_bound _ _
      _ ≤ ((s : ℝ) + 1) / 2^(n+1) := by
        gcongr ?_ / 2 ^ (?_ : ℕ) <;> norm_num
      _ = ((s : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (n+1) := by rw [inv_pow, div_eq_mul_inv]

lemma tail_nn (s b : ℕ) : 0 ≤ tail s b := tsum_nonneg (term_nn s b)

lemma tail_step (s b : ℕ) : tail s b = 1 + factor s (b+1) * tail s (b+1) := by
  unfold tail
  rw [(summable_term s b).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · apply tsum_congr
    intro n
    unfold term
    rw [prod_range_succ', mul_comm]
    simp [Nat.add_left_comm, Nat.add_comm]

lemma term_eq (s n : ℕ) :
    term s 0 n = ∏ i ∈ Icc 1 n, (1 - (1 - (2 : ℝ)⁻¹ ^ i) ^ s) := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term_next, ih, prod_Icc_succ_top (by omega : 1 ≤ n+1)]
    simp [factor, inv_pow]

theorem summable (s : ℕ) :
    Summable (fun k : ℕ => ∏ i ∈ Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ i) ^ s)) := by
  simp_rw [← term_eq]
  exact summable_term s 0

lemma series_eq (s : ℕ) : series s = tail s 0 :=
  tsum_congr (fun n => (term_eq s n).symm)

lemma triangular (n : ℕ) :
    ∏ i ∈ Icc 1 n, (1 - (1 - (2 : ℝ)⁻¹ ^ i) ^ (1 : ℕ)) =
      (2 : ℝ)⁻¹ ^ (n * (n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (n+1) * (n+1+1) = n * (n+1) + 2 * (n+1) := by ring
    rw [prod_Icc_succ_top (by omega : 1 ≤ n+1), ih, pow_one, sub_sub_cancel,
      show (n+1) * (n+1+1) / 2 = n * (n+1) / 2 + (n+1) by omega, ← pow_add]

/-! Bounds at and before the restart level. -/

lemma tail_le_add (s b n : ℕ) : tail s b ≤ n + tail s (b+n) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [tail_step s b]
    have h := mul_le_mul_of_nonneg_right (factor_le s (b+1)) (tail_nn s (b+1))
    have h' := ih (b+1)
    rw [show b + 1 + n = b + (n+1) by omega] at h'
    push_cast
    linarith

lemma tail_deep {s b : ℕ} (hs : s ≤ 512 * 2^b) : tail s (b+16) ≤ 2 := by
  have h : (s : ℝ) ≤ 512 * (2 : ℝ)^b := by exact_mod_cast hs
  have half (i : ℕ) : factor s (b + 16 + (i+1)) ≤ 1 / 2 := by
    refine (factor_bound _ _).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    calc
      (s : ℝ) ≤ 512 * 2^b := h
      _ ≤ 1 / 2 * 2^(b+16) := by rw [pow_add]; linarith [show (0:ℝ) ≤ 2^b by positivity]
      _ ≤ 1 / 2 * 2^(b+16+(i+1)) := by gcongr ?_ * 2^(?_ : ℕ) <;> norm_num
  have major (n : ℕ) : term s (b+16) n ≤ (1/2 : ℝ)^n := by
    induction n with
    | zero => simp [term]
    | succ n ih =>
      rw [term_next, pow_succ]
      exact mul_le_mul ih (half n) (factor_nn _ _) (by positivity)
  have gs := summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  refine ((summable_term s (b+16)).tsum_le_tsum major gs).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
  norm_num

lemma tail_le_eighteen {s b : ℕ} (hs : s ≤ 512 * 2^b) : tail s b ≤ 18 := by
  have h := tail_le_add s b 16
  norm_num at h
  linarith [tail_deep hs]

/-- Raising the single-level failure probability to a power of two.
Both sides follow from Bernoulli's inequality. -/
lemma scale_failure (i b : ℕ) :
    1 - (2 : ℝ)^b / 2^i ≤ (1 - 1 / (2 : ℝ)^i)^(2^b : ℕ) ∧
    (1 - 1 / (2 : ℝ)^i)^(2^b : ℕ) * (1 + 2^b / 2^i) ≤ 1 := by
  have h := (unit_mem i).1
  constructor
  · have a := one_add_mul_le_pow (a := -(1 / (2 : ℝ)^i)) (by linarith) (2^b : ℕ)
    rw [← sub_eq_add_neg] at a
    push_cast at a
    simp only [div_eq_mul_inv, one_mul] at a ⊢
    linarith
  · have a := one_add_mul_le_pow (a := 1 / (2 : ℝ)^i) (by linarith [show (0:ℝ) ≤ 1/2^i by positivity])
      (2^b : ℕ)
    push_cast at a
    rw [← mul_div_assoc, mul_one] at a
    refine (mul_le_mul_of_nonneg_left a (pow_nonneg h (2^b : ℕ))).trans ?_
    rw [← mul_pow]
    apply pow_le_one₀ (mul_nonneg h (by positivity))
    nlinarith [sq_nonneg (1 / (2 : ℝ)^i)]

/-- Far to the left of the restart, the accumulated loss will be geometric. -/
lemma early_failure {s b i j : ℕ} (hs : 256 * 2^b ≤ s) (hb : b = i+j) :
    (1 - 1 / (2 : ℝ)^i)^s ≤ 1 / (1000000 * (2^j)^2) := by
  have h := (scale_failure i b).2
  rw [show (2 : ℝ)^b / 2^i = 2^j by rw [hb, pow_add]; field_simp] at h
  have u : (1 - 1 / (2 : ℝ)^i)^(2^b : ℕ) ≤ 1 / (1 + 2^j) :=
    (le_div_iff₀ (by positivity)).mpr h
  calc
    (1 - 1 / (2 : ℝ)^i)^s ≤ (1 - 1 / (2 : ℝ)^i)^(2^b * 256 : ℕ) :=
      pow_le_pow_of_le_one (unit_mem i).1 (unit_mem i).2 (by simpa [Nat.mul_comm] using hs)
    _ ≤ (1 / (1 + (2 : ℝ)^j))^256 := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (unit_mem i).1 _) u 256
    _ ≤ 1 / (1000000 * ((2 : ℝ)^j)^2) := by
      rw [one_div, inv_pow, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      have hj : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      calc
        (1000000 : ℝ) * (2^j)^2 ≤ 2^20 * (2^j)^2 := by gcongr; norm_num
        _ ≤ (1+2^j)^20 * (1+2^j)^2 := by
          apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) _)
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
        _ ≤ (1+2^j)^256 := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by linarith) (by norm_num)

lemma early_loss {s b : ℕ} (hlo : 256 * 2^b ≤ s) (hhi : s ≤ 512 * 2^b)
    (i j : ℕ) (hb : b = i+j) :
    (j : ℝ) + tail s b - tail s i ≤ (1 - 1 / (2 : ℝ)^j) / 10000 := by
  induction j generalizing i with
  | zero => simp [hb]
  | succ j ih =>
    have hbj : b = i + 1 + j := by omega
    have ind := ih (i+1) hbj
    have hj : (j : ℝ) + 1 ≤ 2^j := by
      simpa [add_comm, one_add_one_eq_two] using one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) j
    have t : tail s (i+1) ≤ 18 * (2 : ℝ)^j := by
      have u := tail_le_add s (i+1) j
      rw [← hbj] at u
      linarith [tail_le_eighteen hhi, Nat.cast_nonneg (α := ℝ) j]
    have loss := mul_le_mul (early_failure hlo hbj) t (tail_nn _ _) (by positivity)
    rw [show (1 : ℝ) / (1000000 * (2^j)^2) * (18 * 2^j) =
        18 / 1000000 * (1 / 2^j) by field_simp] at loss
    rw [tail_step s i, factor, Nat.cast_succ, pow_succ (2 : ℝ) j,
        show (1 : ℝ) / (2^j * 2) = 1 / 2 * (1 / 2^j) by field_simp]
    linarith [show (0 : ℝ) ≤ 1 / 2^j by positivity]

lemma restart_lower {s b : ℕ} (hlo : 256 * 2^b ≤ s) (hhi : s ≤ 512 * 2^b) :
    (b : ℝ) + tail s b - 1/10000 ≤ series s := by
  rw [series_eq]
  have h := early_loss hlo hhi 0 b (by omega)
  linarith [show (0 : ℝ) ≤ 1 / 2^b by positivity]

lemma restart_upper (s b : ℕ) : series s ≤ (b : ℝ) + tail s b := by
  rw [series_eq]
  simpa using tail_le_add s 0 b

/-!
Use an exact input for s < 256. For larger s choose b so that
256 ≤ k = ⌊s / 2^b⌋ ≤ 511. Use m = 0 for an exact
input and m = 1 for an interval of inputs.
-/

def Window (s b k m : ℕ) : Prop :=
  (m = 0 ∧ b = 0 ∧ s = k ∧ 0 < k ∧ k < 256) ∨
  (m = 1 ∧ 256 ≤ k ∧ k < 512 ∧ k * 2^b ≤ s ∧ s < (k+1) * 2^b)

variable {s b k m : ℕ}

lemma Window.bound (w : Window s b k m) : s ≤ 512 * 2^b := by
  rcases w with ⟨_, rfl, rfl, _, h⟩ | ⟨_, _, h, _, hu⟩
  · simp; omega
  · exact hu.le.trans (Nat.mul_le_mul_right _ h)

lemma Window.ceiling (w : Window s b k m) : s ≤ (k+m) * 2^b := by
  rcases w with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, _, _, _, h⟩
  · simp
  · exact h.le

lemma window_exists {s : ℕ} (h : 256 ≤ s) :
    ∃ b k : ℕ, Window s b k 1 := by
  let b := s.log2 - 8
  have hn : s ≠ 0 := by omega
  have he : s.log2 = b + 8 := by
    have hl := (Nat.le_log2 hn).mpr (show 2^8 ≤ s by omega)
    unfold b
    omega
  have hb : 0 < (2 : ℕ)^b := by positivity
  have lower : 256 * 2^b ≤ s := by
    have p := Nat.log2_self_le hn
    rw [he, pow_add, Nat.mul_comm] at p
    exact p
  have upper : s < 512 * 2^b := by
    have p := Nat.lt_log2_self (n := s)
    rw [he, Nat.add_assoc, pow_add, Nat.mul_comm] at p
    exact p
  exact ⟨b, s / 2^b, Or.inr ⟨rfl, (Nat.le_div_iff_mul_le hb).mpr lower,
    (Nat.div_lt_iff_lt_mul hb).mpr upper, Nat.div_mul_le_self _ _,
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)⟩⟩

noncomputable def model (k d : ℕ) : ℝ := 1 - (1 - 1 / (d : ℝ))^k

lemma Window.floor_factor (w : Window s b k m) (i : ℕ) :
    model k (2^i + m) ≤ factor s (b+i) := by
  rcases w with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, _, _, h, _⟩
  · simp [model, factor]
  have hscale := (scale_failure (b+i) b).2
  rw [show (2 : ℝ)^b / 2^(b+i) = 1 / 2^i by rw [pow_add]; field_simp] at hscale
  have up : (1 - 1 / (2 : ℝ)^(b+i))^(2^b : ℕ) ≤ 1 - 1 / (2^i + 1) := by
    rw [show (1 : ℝ) - 1 / (2^i + 1) = 1 / (1 + 1 / 2^i) by field_simp; ring]
    exact (le_div_iff₀ (by positivity)).mpr hscale
  unfold model factor
  push_cast
  apply sub_le_sub_left
  calc
    _ ≤ (1 - 1 / (2 : ℝ)^(b+i))^(2^b * k : ℕ) :=
      pow_le_pow_of_le_one (unit_mem _).1 (unit_mem _).2 (by rwa [Nat.mul_comm])
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (unit_mem _).1 _) up _

lemma Window.ceiling_factor (w : Window s b k m) (i : ℕ) :
    factor s (b+i) ≤ model (k+m) (2^i) := by
  have h := (scale_failure (b+i) b).1
  rw [show (2 : ℝ)^b / 2^(b+i) = 1 / 2^i by rw [pow_add]; field_simp] at h
  unfold factor model
  push_cast
  apply sub_le_sub_left
  calc
    _ ≤ (1 - 1 / (2 : ℝ)^(b+i))^(2^b * (k+m) : ℕ) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (unit_mem i).1 h _
    _ ≤ _ := pow_le_pow_of_le_one (unit_mem _).1 (unit_mem _).2
      (by rw [Nat.mul_comm]; exact w.ceiling)

/-!
Compute lower and upper estimates from the last level backwards. All quantities
are scaled by `precision`. A step of the upper estimate adds one unit after
integer division, so its roundoff is in the safe direction.
-/

def precision : ℕ := 100000000

def iterateBound (k δ top : ℕ) : ℕ → ℕ
  | 0 => 2 * precision * top
  | j+1 =>
    let d := 2 ^ (16-j) + δ
    precision + iterateBound k δ top j * (d ^ k - (d-1)^k) / (d ^ k) + top

lemma model_ratio (k d : ℕ) (hd : 0 < d) :
    model k d = ((d^k - (d-1)^k : ℕ) : ℝ) / (d^k : ℕ) := by
  have hn : (d-1)^k ≤ d^k := Nat.pow_le_pow_left (Nat.sub_le d 1) k
  rw [Nat.cast_sub hn, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hd, Nat.cast_one]
  unfold model
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show (1 : ℝ) - 1 / d = (d - 1 : ℝ) / d by field_simp, div_pow]
  field_simp

lemma round_step (k d r : ℕ) (hd : 0 < d) :
    ((r * (d^k - (d-1)^k) / d^k : ℕ) : ℝ) ≤ r * model k d ∧
    (r : ℝ) * model k d ≤ ((r * (d^k - (d-1)^k) / d^k : ℕ) : ℝ) + 1 := by
  rw [model_ratio k d hd, ← mul_div_assoc, ← Nat.cast_mul]
  have h : 0 < d^k := pow_pos hd k
  refine ⟨Nat.cast_div_le, (div_le_iff₀ (by exact_mod_cast h : (0 : ℝ) < (d^k : ℕ))).mpr ?_⟩
  exact_mod_cast ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self
    (r * (d^k - (d-1)^k) / d^k))).le

lemma bound_tail (w : Window s b k m) (j : ℕ) (hj : j ≤ 16) :
    (iterateBound k m 0 j : ℝ) ≤ (precision : ℝ) * tail s (b+(16-j)) ∧
    (precision : ℝ) * tail s (b+(16-j)) ≤ iterateBound (k+m) 0 1 j := by
  induction j with
  | zero =>
    simp only [Nat.sub_zero, iterateBound, mul_zero, mul_one, Nat.cast_zero,
      Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨mul_nonneg (by positivity) (tail_nn _ _),
      (mul_le_mul_of_nonneg_left (tail_deep w.bound) (Nat.cast_nonneg precision)).trans_eq
        (mul_comm _ _)⟩
  | succ j ih =>
    obtain ⟨low, high⟩ := ih (by omega)
    rw [tail_step s (b + (16 - (j+1))),
      show b + (16 - (j+1)) + 1 = b + (16 - j) by omega]
    constructor
    · have h := (round_step k (2^(16-j)+m) (iterateBound k m 0 j) (by positivity)).1
      have h' := mul_le_mul_of_nonneg_left (w.floor_factor (16-j))
        (Nat.cast_nonneg (α := ℝ) (iterateBound k m 0 j))
      have h'' := mul_le_mul_of_nonneg_right low (factor_nn s (b+(16-j)))
      rw [iterateBound]
      simp only [Nat.cast_add, Nat.cast_zero]
      linarith
    · have h := (round_step (k+m) (2^(16-j)) (iterateBound (k+m) 0 1 j) (by positivity)).2
      have h' := mul_le_mul_of_nonneg_left (w.ceiling_factor (16-j))
        (Nat.cast_nonneg (α := ℝ) (iterateBound (k+m) 0 1 j))
      have h'' := mul_le_mul_of_nonneg_right high (factor_nn s (b+(16-j)))
      rw [iterateBound]
      simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one]
      linarith

/-! Compare logarithms by exponentiating natural numbers. -/

variable {q a L H : ℕ}

lemma log_upper {n : ℕ} (hn : 0 < n) (h : n^q ≤ 2^a) :
    (q : ℝ) * Real.logb 2 n ≤ a := by
  have hn' : 0 < (n : ℝ)^q := by positivity
  have h' : (n : ℝ)^q ≤ 2^a := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hn' h'
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl

lemma log_lower {n : ℕ} (h : 2^a ≤ n^q) :
    (a : ℝ) ≤ q * Real.logb 2 n := by
  have h' : (2 : ℝ)^a ≤ (n : ℝ)^q := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h'
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl

lemma log_shift (b n : ℕ) (hn : 0 < n) :
    Real.logb 2 ((n * 2^b : ℕ) : ℝ) = b + Real.logb 2 n := by
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, add_comm]

lemma Window.log_bounds (w : Window s b k m) :
    (b : ℝ) + Real.logb 2 (k+1-m : ℕ) ≤ Real.logb 2 ((s : ℝ) + 1) ∧
    Real.logb 2 ((s : ℝ) + 1) ≤ (b : ℝ) + Real.logb 2 (k+1 : ℕ) := by
  have h : 0 < k+1-m ∧ (k+1-m)*2^b ≤ s+1 ∧ s+1 ≤ (k+1)*2^b := by
    rcases w with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, _, _, h, h'⟩
    · simp
    · simp only [Nat.add_sub_cancel]
      omega
  rw [← log_shift _ _ h.1, ← log_shift _ _ (Nat.succ_pos k)]
  obtain ⟨hp, hl, hu⟩ := h
  constructor
  · apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast hl
  · apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast hu

/--
The log witnesses a and c need not be trusted. The four integer comparisons
check that the witnesses suffice for each endpoint, in units of 1/precision.
-/
def cert (k m q L H : ℕ) : Bool :=
  let lo := iterateBound k m 0 16
  let hi := iterateBound (k+m) 0 1 16
  let a := q * (lo - L) / precision
  let c := (q * (hi - H) + precision - 1) / precision
  decide (precision * a + q * L ≤ q * lo ∧ (k+1)^q ≤ 2^a ∧
    2^c ≤ (k+1-m)^q ∧ q * hi ≤ precision * c + q * H)

lemma cert_sound (w : Window s b k m) (hq : 0 < q) (hc : cert k m q L H = true) :
    (L : ℝ) / precision ≤ (b : ℝ) + tail s b - Real.logb 2 ((s : ℝ) + 1) ∧
    (b : ℝ) + tail s b - Real.logb 2 ((s : ℝ) + 1) ≤ (H : ℝ) / precision := by
  let lo := iterateBound k m 0 16
  let hi := iterateBound (k+m) 0 1 16
  let a := q * (lo - L) / precision
  let c := (q * (hi - H) + precision - 1) / precision
  have checks : precision * a + q * L ≤ q * lo ∧ (k+1)^q ≤ 2^a ∧
      2^c ≤ (k+1-m)^q ∧ q * hi ≤ precision * c + q * H := of_decide_eq_true hc
  obtain ⟨h₁, h₂, h₃, h₄⟩ := checks
  have low : (precision : ℝ)*a + q*L ≤ (q : ℝ)*lo := by exact_mod_cast h₁
  have high : (q : ℝ)*hi ≤ (precision : ℝ)*c + q*H := by exact_mod_cast h₄
  have hP : (0 : ℝ) < precision := by norm_num [precision]
  have hQ : (0 : ℝ) < q := by positivity
  have ht : (lo : ℝ) ≤ (precision : ℝ) * tail s b ∧
      (precision : ℝ) * tail s b ≤ hi := by simpa [lo, hi] using bound_tail w 16 le_rfl
  obtain ⟨ll, ul⟩ := w.log_bounds
  constructor
  · rw [div_le_iff₀ hP]
    apply (mul_le_mul_iff_right₀ hQ).mp
    linarith only [low, mul_le_mul_of_nonneg_left ht.1 hQ.le,
      mul_le_mul_of_nonneg_left (log_upper (Nat.succ_pos _) h₂) hP.le,
      mul_le_mul_of_nonneg_left ul (mul_pos hP hQ).le]
  · rw [le_div_iff₀ hP]
    apply (mul_le_mul_iff_right₀ hQ).mp
    linarith only [high, mul_le_mul_of_nonneg_left ht.2 hQ.le,
      mul_le_mul_of_nonneg_left (log_lower h₃) hP.le,
      mul_le_mul_of_nonneg_left ll (mul_pos hP hQ).le]

/-! Each test uses only natural-number arithmetic reduced by the Lean kernel. -/

set_option maxHeartbeats 4000000 in
lemma exact_checks :
    (List.range' 4 252).all (fun k => cert k 0 1000 (61710000 - 14000000 / (k+1)) 63100000) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma scaled_checks :
    (List.range' 256 256).all (fun k => cert k 1 1000 61800000 64100000) = true := by
  decide +kernel

lemma unscaled {s : ℕ} (hs : 0 < s) (h : s < 256)
    (hq : 0 < q) (hc : cert s 0 q L H = true) :
    (L : ℝ) / precision ≤ deviation s ∧ deviation s ≤ (H : ℝ) / precision := by
  have w : Window s 0 s 0 := Or.inl ⟨rfl, rfl, rfl, hs, h⟩
  simpa only [deviation, series_eq, Nat.cast_zero, zero_add] using cert_sound w hq hc

lemma at_one :
    64163 / 100000 ≤ deviation 1 ∧ deviation 1 ≤ 64164 / 100000 := by
  have h := unscaled (s := 1) (by decide) (by decide) (q := 1000000)
    (L := 64163000) (H := 64164000) (by decide) (by decide +kernel)
  norm_num [precision] at h ⊢
  exact h

lemma at_two :
    579969 / 1000000 ≤ deviation 2 ∧ deviation 2 ≤ 579971 / 1000000 := by
  have h := unscaled (s := 2) (by decide) (by decide) (q := 1000000)
    (L := 57996900) (H := 57997100) (by decide) (by decide +kernel)
  norm_num [precision] at h ⊢
  exact h

lemma at_three :
    580019 / 1000000 ≤ deviation 3 ∧ deviation 3 ≤ 580021 / 1000000 := by
  have h := unscaled (s := 3) (by decide) (by decide) (q := 1000000)
    (L := 58001900) (H := 58002100) (by decide) (by decide +kernel)
  norm_num [precision] at h ⊢
  exact h

lemma from_four {s : ℕ} (hs : 4 ≤ s) :
    6171 / 10000 - (14 / 100) / ((s : ℝ) + 1) ≤ deviation s ∧
      deviation s ≤ 641 / 1000 := by
  by_cases h : s < 256
  · have hm : s ∈ List.range' 4 252 :=
      List.mem_range'.mpr ⟨s-4, by omega, by omega⟩
    have hc := List.all_eq_true.mp exact_checks s hm
    have e := unscaled (by omega : 0 < s) h (by decide) hc
    have div : ((14000000 / (s+1) : ℕ) : ℝ) ≤ 14000000 / ((s : ℝ)+1) := by
      exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := 14000000) (n := s+1))
    have low : (61710000 : ℝ) - ((14000000 / (s+1) : ℕ) : ℝ) ≤
        ((61710000 - 14000000 / (s+1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub ((Nat.div_le_self _ _).trans (by decide)), Nat.cast_ofNat]
    have hdiv : (14000000 : ℝ) / ((s : ℝ)+1) =
        100000000 * ((14 / 100) / ((s : ℝ)+1)) := by ring
    unfold precision at e
    rw [Nat.cast_ofNat] at e
    constructor <;> linarith
  obtain ⟨b, k, w⟩ := window_exists (show 256 ≤ s by omega)
  have hw : 256 ≤ k ∧ k < 512 ∧ k * 2^b ≤ s := by
    rcases w with ⟨h0, _⟩ | ⟨_, h1, h2, h3, _⟩
    · contradiction
    · exact ⟨h1,h2,h3⟩
  obtain ⟨h1, h2, h3⟩ := hw
  have hm : k ∈ List.range' 256 256 :=
    List.mem_range'.mpr ⟨k-256, by omega, by omega⟩
  have hc := List.all_eq_true.mp scaled_checks k hm
  have e := cert_sound w (by decide) hc
  norm_num [precision] at e
  have r := restart_lower ((Nat.mul_le_mul_right _ h1).trans h3) w.bound
  have u := restart_upper s b
  unfold deviation
  have dp : (0 : ℝ) ≤ (14 / 100) / ((s : ℝ) + 1) := by positivity
  constructor <;> linarith

/-- The gap at 3 is small, so that input was certified separately. -/
lemma remaining {s : ℕ} (hs : 3 ≤ s) :
    58 / 100 ≤ deviation s ∧ deviation s ≤ 641 / 1000 := by
  by_cases h : s = 3
  · subst s
    constructor <;> linarith [at_three]
  obtain ⟨hl,hu⟩ := from_four (s := s) (by omega)
  have f : (4 : ℝ) ≤ s := by exact_mod_cast (show 4 ≤ s by omega)
  have g : (14 / 100 : ℝ) / ((s : ℝ)+1) ≤ 28/1000 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨by linarith, hu⟩

/-- Best possible additive constants for the shifted logarithm, with all equalities. -/
theorem sharp (s : ℕ) (hs : 1 ≤ s) :
    deviation 2 ≤ deviation s ∧ deviation s ≤ deviation 1 ∧
    (deviation s = deviation 2 ↔ s = 2) ∧ (deviation s = deviation 1 ↔ s = 1) := by
  have cmp : deviation 2 < deviation 1 := by linarith [at_one, at_two]
  by_cases h₁ : s = 1
  · subst s
    simp [cmp.le, cmp.ne']
  by_cases h₂ : s = 2
  · subst s
    simp [cmp.le, cmp.ne]
  have h := remaining (s := s) (by omega)
  have l : deviation 2 < deviation s := by linarith [at_two]
  have u : deviation s < deviation 1 := by linarith [at_one]
  simp [l.le, u.le, l.ne', u.ne, h₁, h₂]

/-- A closed form with only a logarithm and rational constants. -/
theorem bounds (s : ℕ) (hs : 1 ≤ s) :
    Real.logb 2 ((s : ℝ)+1) + 579969 / 1000000 ≤ series s ∧
    series s ≤ Real.logb 2 ((s : ℝ)+1) + 64164 / 100000 := by
  have l := at_two.1.trans (sharp s hs).1
  have u := (sharp s hs).2.1.trans at_one.2
  unfold deviation at l u
  constructor <;> linarith

/-!
## A family of sharp lower bounds

For every real shift x ≥ 9/10, the minimum of S(s) - log₂(s+x)
over positive integer s is attained among the first three indices.
The comparison of two indices is monotone in x.
-/

noncomputable def shifted (x : ℝ) (s : ℕ) : ℝ :=
  series s - Real.logb 2 ((s : ℝ) + x)

lemma shift_mono {i j : ℕ} (hij : i ≤ j) {x y : ℝ} (hi : 0 < (i : ℝ) + x)
    (hxy : x ≤ y) :
    shifted x j - shifted x i ≤ shifted y j - shifted y i := by
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hj : 0 < (j : ℝ) + x := by linarith
  have hi' : 0 < (i : ℝ) + y := by linarith
  have hj' : 0 < (j : ℝ) + y := by linarith
  have hdiv : ((i : ℝ) + x) / ((j : ℝ) + x) ≤ ((i : ℝ) + y) / ((j : ℝ) + y) := by
    rw [div_le_div_iff₀ hj hj']
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxy)]
  have l := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (div_pos hi hj) hdiv
  rw [Real.logb_div hi.ne' hj.ne', Real.logb_div hi'.ne' hj'.ne'] at l
  unfold shifted
  linarith

lemma shift_anchor_large {s : ℕ} (hs : 4 ≤ s) :
    6171/10000 ≤ shifted (9/10) s := by
  have h := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < ((s : ℝ)+9/10)/((s : ℝ)+1) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    show ((s : ℝ)+9/10)/((s : ℝ)+1) - 1 = -(1/10) / ((s : ℝ)+1) by field_simp; ring] at h
  have lt : (14/100) * Real.log 2 ≤ 1/10 := by linarith [Real.log_two_lt_d9]
  have dh := div_le_div_of_nonneg_right lt (show (0:ℝ) ≤ s+1 by positivity)
  have diff : (14/100 : ℝ) / ((s : ℝ)+1) ≤
      Real.logb 2 ((s : ℝ)+1) - Real.logb 2 ((s : ℝ)+9/10) := by
    unfold Real.logb
    rw [← sub_div, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), div_mul_eq_mul_div]
    rw [neg_div] at h
    linarith
  have e := (from_four hs).1
  unfold deviation at e
  unfold shifted
  linarith

lemma shift_anchor_three : shifted (9/10) 3 < 6171/10000 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / (3 + 9/10) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  have diff : Real.logb 2 4 - Real.logb 2 (3 + 9/10) < 37/1000 := by
    unfold Real.logb
    rw [← sub_div, div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    linarith [Real.log_two_gt_d9]
  have e := at_three.2
  unfold deviation at e
  unfold shifted
  norm_num at e ⊢
  norm_num at diff
  linarith

lemma after_three {s : ℕ} (hs : 4 ≤ s) {x : ℝ} (hx : 9/10 ≤ x) :
    shifted x 3 < shifted x s := by
  have h := shift_mono (by omega : 3 ≤ s) (by norm_num) hx
  linarith [shift_anchor_three, shift_anchor_large hs]

/-- The optimal constant for any shift at least 0.9 is an explicit minimum. -/
theorem best_lower (x : ℝ) (hx : 9/10 ≤ x) :
    IsLeast (shifted x '' Set.Ici 1)
      (min (shifted x 1) (min (shifted x 2) (shifted x 3))) := by
  constructor
  · rcases min_choice (shifted x 1) (min (shifted x 2) (shifted x 3)) with h | h
    · exact ⟨1, by simp, h.symm⟩
    rw [h]
    rcases min_choice (shifted x 2) (shifted x 3) with e | e
    · exact ⟨2, by simp, e.symm⟩
    · exact ⟨3, by simp, e.symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    change 1 ≤ s at hs
    rcases show s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s by omega with rfl | rfl | rfl | hs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (after_three hs hx).le)

/-- The upper constant is attained only at s=1 for every shift in (-1,1]. -/
theorem best_upper (x : ℝ) (hx : -1 < x) (hx' : x ≤ 1) (s : ℕ) (hs : 1 < s) :
    shifted x s < shifted x 1 := by
  have h := shift_mono hs.le (by push_cast; linarith) hx'
  have p := sharp s hs.le
  have u := lt_of_le_of_ne p.2.1 (mt p.2.2.2.mp hs.ne')
  change shifted 1 s < shifted 1 1 at u
  linarith

theorem series_strictMono : StrictMono series := by
  apply strictMono_nat_of_lt_succ
  intro s
  rw [series_eq, series_eq]
  apply Summable.tsum_lt_tsum (i := 1) _ _ (summable_term s 0) (summable_term (s+1) 0)
  · intro j
    apply prod_le_prod (fun _ _ => factor_nn _ _)
    intro i hi
    apply sub_le_sub_left
    exact pow_le_pow_of_le_one (unit_mem _).1 (unit_mem _).2 (Nat.le_succ s)
  · simp only [term, prod_range_one, Nat.zero_add, factor, pow_succ]
    have hn : (0 : ℝ) < (1 - 1 / 2)^s := pow_pos (by norm_num) _
    linarith

/-- Shift at which adjacent offsets agree. -/
noncomputable def crossover (n : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ (series (n+1) - series n) - 1) - n

lemma adjacent (n : ℕ) {x : ℝ} (hx : 0 < (n : ℝ) + x) :
    (shifted x n ≤ shifted x (n+1) ↔ crossover n ≤ x) ∧
    (shifted x (n+1) ≤ shifted x n ↔ x ≤ crossover n) := by
  have ha := sub_pos.mpr (series_strictMono (Nat.lt_succ_self n))
  have hd := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha)
  have hy : 0 < (n : ℝ)+1+x := by linarith
  have he : shifted x (n+1) - shifted x n =
      series (n+1) - series n - Real.logb 2 (((n : ℝ)+1+x) / (n+x)) := by
    rw [Real.logb_div hy.ne' hx.ne']
    unfold shifted
    push_cast
    ring
  constructor
  · rw [← sub_nonneg, he, sub_nonneg,
      Real.logb_le_iff_le_rpow (by norm_num) (div_pos hy hx), div_le_iff₀ hx,
      crossover, sub_le_iff_le_add, div_le_iff₀ hd]
    constructor <;> intro h <;> linarith
  · rw [← sub_nonpos, he, sub_nonpos,
      Real.le_logb_iff_rpow_le (by norm_num) (div_pos hy hx), le_div_iff₀ hx,
      crossover, le_sub_iff_add_le, le_div_iff₀ hd]
    constructor <;> intro h <;> linarith

lemma shift_difference (i j : ℕ) {x : ℝ} (hx : 0 < x) :
    shifted x j - shifted x i = deviation j - deviation i -
      Real.logb 2 ((((j : ℝ)+x) * ((i : ℝ)+1)) / (((i : ℝ)+x) * ((j : ℝ)+1))) := by
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity)]
  unfold shifted deviation
  ring

lemma before_cross {n : ℕ} {x : ℝ} (hx : 0 < x)
    (h : (deviation (n+1) - deviation n) * Real.log 2 <
      1 - ((((n : ℝ)+1+x) * ((n : ℝ)+1)) / (((n : ℝ)+x) * ((n : ℝ)+1+1)))⁻¹) :
    x < crossover n := by
  have he := shift_difference n (n+1) hx
  push_cast at he
  apply lt_of_not_ge
  intro h'
  have k := sub_nonneg.mpr ((adjacent n (show (0:ℝ) < n+x by positivity)).1.mpr h')
  rw [he, sub_nonneg, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))] at k
  exact h.not_ge ((Real.one_sub_inv_le_log_of_pos (by positivity)).trans k)

lemma after_cross {n : ℕ} {x : ℝ} (hx : 0 < x)
    (h : (((n : ℝ)+1+x) * ((n : ℝ)+1)) / (((n : ℝ)+x) * ((n : ℝ)+1+1)) - 1 <
      (deviation (n+1) - deviation n) * Real.log 2) :
    crossover n < x := by
  have he := shift_difference n (n+1) hx
  push_cast at he
  apply lt_of_not_ge
  intro h'
  have k := sub_nonpos.mpr ((adjacent n (show (0:ℝ) < n+x by positivity)).2.mpr h')
  rw [he, sub_nonpos, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))] at k
  exact h.not_ge (k.trans (Real.log_le_sub_one_of_pos (by positivity)))

theorem crossover_bounds :
    9995/10000 < crossover 2 ∧ crossover 2 < 9997/10000 ∧
    128/100 < crossover 1 ∧ crossover 1 < 130/100 := by
  have h₁ := at_one
  have h₂ := at_two
  have h₃ := at_three
  have lo := Real.log_two_gt_d9
  have hi := Real.log_two_lt_d9
  refine ⟨before_cross (by norm_num) ?_, after_cross (by norm_num) ?_,
    before_cross (by norm_num) ?_, after_cross (by norm_num) ?_⟩
  all_goals norm_num
  · nlinarith [mul_nonneg (sub_nonneg.mpr (show deviation 3 - deviation 2 ≤ 52/1000000
      by linarith)) (show (0:ℝ) ≤ Real.log 2 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (show 48/1000000 ≤ deviation 3 - deviation 2
      by linarith)) (show (0:ℝ) ≤ Real.log 2 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (show deviation 2 - deviation 1 ≤ -61659/1000000
      by linarith)) (show (0:ℝ) ≤ Real.log 2 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (show -61671/1000000 ≤ deviation 2 - deviation 1
      by linarith)) (show (0:ℝ) ≤ Real.log 2 by linarith)]

/-- The adjacent indices tie exactly at the two crossover values. -/
theorem minimizers (x : ℝ) (hx : 9/10 ≤ x) (s : ℕ) (hs : 1 ≤ s) :
    (∀ t : ℕ, 1 ≤ t → shifted x s ≤ shifted x t) ↔
      (s = 1 ∧ crossover 1 ≤ x) ∨
      (s = 2 ∧ crossover 2 ≤ x ∧ x ≤ crossover 1) ∨
      (s = 3 ∧ x ≤ crossover 2) := by
  have a := adjacent 1 (x := x) (by push_cast; linarith)
  have b := adjacent 2 (x := x) (by push_cast; linarith)
  have order : crossover 2 ≤ crossover 1 := by linarith [crossover_bounds]
  constructor
  · intro h
    rcases show s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s by omega with rfl | rfl | rfl | h₄
    · exact Or.inl ⟨rfl, a.1.mp (h 2 (by decide))⟩
    · exact Or.inr (Or.inl ⟨rfl, b.1.mp (h 3 (by decide)), a.2.mp (h 1 le_rfl)⟩)
    · exact Or.inr (Or.inr ⟨rfl, b.2.mp (h 2 (by decide))⟩)
    · exact ((after_three h₄ hx).not_ge (h 3 (by decide))).elim
  · intro cases
    have low : shifted x s ≤ min (shifted x 1) (min (shifted x 2) (shifted x 3)) := by
      rcases cases with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h⟩
      · have u := a.1.mpr h
        exact le_min le_rfl (le_min u (u.trans (b.1.mpr (order.trans h))))
      · exact le_min (a.2.mpr h') (le_min le_rfl (b.1.mpr h))
      · have u := b.2.mpr h
        exact le_min (u.trans (a.2.mpr (h.trans order))) (le_min u le_rfl)
    exact fun t ht => low.trans ((best_lower x hx).2 ⟨t, ht, rfl⟩)

end DyadicSeries

theorem OMA.solution : type_of% @OMA.S_mo_94143.main :=
  ⟨DyadicSeries.triangular, DyadicSeries.summable 1⟩
