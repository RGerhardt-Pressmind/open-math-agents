import OMAStatements.S_mo_304151

namespace Sums304151

open OMA.S_mo_304151 Finset Polynomial

lemma choose_two (x : ℝ) : Ring.choose x 2 = x * (x - 1) / 2 := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose x 2
  norm_num [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_one, nsmul_eq_mul] at h
  linarith

lemma first_one (n : ℕ) : firstSum n 1 = 4 * n - 1 / 2 := by
  norm_num [firstSum, sum_range_succ, Ring.choose_one_right, Ring.choose_zero_right]
  ring

lemma second_one (n : ℕ) : secondSum n 1 = 4 * n - 1 := by
  norm_num [secondSum, sum_range_succ, Ring.choose_one_right, Ring.choose_zero_right]
  ring

lemma first_two (n : ℕ) : firstSum n 2 = 8 * (n : ℝ)^2 - 8*n + 7/4 := by
  norm_num [firstSum, sum_range_succ, Ring.choose_one_right, Ring.choose_zero_right, choose_two]
  ring

/-- Testing k = 1 determines the only candidate for a uniform shift. -/
lemma shift_at_one {S : ℕ → ℕ → ℝ} {a c : ℝ} (hc : ∀ n, S n 1 = 4*n-c)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ n, bounds S a ε n k) : a = c := by
  have near (e : ℝ) (he : 0 < e) : a-e ≤ c ∧ c ≤ a+e := by
    obtain ⟨N, hN⟩ := h e he
    obtain ⟨lo, hi⟩ := hN (N+1) (by omega) 1 (by omega)
    rw [hc, Ring.choose_one_right] at lo hi
    norm_num only [Nat.cast_one, mul_one] at lo hi
    constructor <;> linarith
  rcases lt_trichotomy a c with hl | he | hg
  · have h' := (near ((c-a)/2) (by linarith)).2
    linarith
  · exact he
  · have h' := (near ((a-c)/2) (by linarith)).1
    linarith

theorem first_fails : ¬ hasUniformShift firstSum := by
  rintro ⟨a, h⟩
  have ha := shift_at_one first_one h
  subst a
  obtain ⟨N, hN⟩ := h (1/8) (by norm_num)
  obtain ⟨lo, _⟩ := hN (N+2) (by omega) 2 (by omega)
  rw [choose_two, first_two] at lo
  push_cast at lo
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

end Sums304151

namespace Sums304151

open OMA.S_mo_304151 Finset

private lemma choose_pair (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun t : ℕ × ℕ => a.choose t.1 * b.choose t.2)
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ antidiagonal (i+j) from mem_antidiagonal.mpr rfl)

private lemma block_lower (a i m : ℕ) : (a.choose i)^m ≤ (a*m).choose (i*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (choose_pair _ _ _ _)

private lemma weighted_upper (n k : ℕ) (hk : k ≤ n) :
    n.choose k * 2^(n-k) ≤ 3^n := by
  have h := single_le_sum (f := fun i : ℕ => (1 : ℕ)^i * 2^(n-i) * n.choose i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show k < n+1 by omega))
  have he := add_pow (1 : ℕ) 2 n
  simp only [Nat.cast_id] at he
  rw [← he] at h
  simpa [Nat.mul_comm] using h

/-- A single exact integer comparison supplies an exponential gap for every scale. -/
private lemma block_constant : 3^361 < (Nat.choose 195 45 * Nat.choose 195 75) * 2^241 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma block_gap {m : ℕ} (hm : 0 < m) :
    (361*m).choose (120*m) < (195*m).choose (45*m) * (195*m).choose (75*m) := by
  have ub := weighted_upper (361*m) (120*m) (by omega)
  rw [show 361*m - 120*m = 241*m by omega] at ub
  have gap : 3^(361*m) <
      (Nat.choose 195 45)^m * (Nat.choose 195 75)^m * 2^(241*m) := by
    simpa only [pow_mul, mul_pow] using (Nat.pow_lt_pow_left block_constant (by omega : m ≠ 0))
  have lb := Nat.mul_le_mul (block_lower 195 45 m) (block_lower 195 75 m)
  have := ub.trans_lt (gap.trans_le (Nat.mul_le_mul_right _ lb))
  exact Nat.lt_of_mul_lt_mul_right this

lemma second_nat (n k : ℕ) (hk : k ≤ n) :
    secondSum n k = ((∑ s ∈ range (k + 1), (2*n-s).choose s * (2*n-s).choose (k-s) : ℕ) : ℝ) := by
  unfold secondSum
  push_cast
  apply sum_congr rfl
  intro s hs
  have h : s ≤ 2*n := by have := mem_range.mp hs; omega
  have e : 2*(n : ℝ) - s = ((2*n-s : ℕ) : ℝ) := by
    rw [Nat.cast_sub h]
    push_cast
    ring
  simp only [e, Ring.choose_natCast]

lemma exceeds (m : ℕ) (hm : 0 < m) :
    ↑((361*m).choose (120*m)) < secondSum (120*m) (120*m) := by
  rw [second_nat _ _ le_rfl]
  exact_mod_cast (block_gap hm).trans_le (by
    have h := single_le_sum
      (f := fun s : ℕ => (2*(120*m)-s).choose s * (2*(120*m)-s).choose (120*m-s))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 45*m < 120*m+1 by omega))
    rwa [show 2*(120*m)-45*m = 195*m by omega, show 120*m-45*m = 75*m by omega] at h)

end Sums304151

namespace Sums304151

open OMA.S_mo_304151

theorem second_fails : ¬ hasUniformShift secondSum := by
  rintro ⟨a, h⟩
  have ha := shift_at_one second_one h
  subst a
  obtain ⟨N, hN⟩ := h (1/120) (by norm_num)
  let m := N + 1
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨_, hi⟩ := hN (120*m) (by dsimp [m]; omega) (120*m) le_rfl
  have e : 4*((120*m : ℕ):ℝ) - (1-1/120) * ((120*m : ℕ):ℝ) = ((361*m : ℕ):ℝ) := by
    push_cast
    ring
  rw [e, Ring.choose_natCast] at hi
  exact (not_lt_of_ge hi) (exceeds m hm)

theorem both_fail : ¬ hasUniformShift firstSum ∧ ¬ hasUniformShift secondSum :=
  ⟨first_fails, second_fails⟩

end Sums304151

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304151.main) := fun h => Sums304151.both_fail.2 h.2
