import OMAStatements.S_mo_420866

namespace OMA.P_mo_420866

open PowerSeries OMA.S_mo_420866
open scoped PowerSeries

private abbrev S := ℚ⟦X⟧
private noncomputable def step (z : S) : S :=
  X + z ^ 2 - C (1 / 120 : ℚ) * z ^ 5

private theorem step_zero {f : S} (h : constantCoeff f = 0) :
    constantCoeff (step f) = 0 := by simp [step, h]

private theorem fixed_iff (f : S) : g f = X ↔ f = step f := by
  unfold g step
  constructor <;> intro h <;> linear_combination h

private theorem product_vanish {n : ℕ} {f h : S}
    (hl : ∀ i < n, coeff i f = 0) (hr : constantCoeff h = 0) :
    coeff n (f * h) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases hj : p.2 = 0
  · simp [hj, coeff_zero_eq_constantCoeff, hr]
  · simp [hl p.1 (by omega)]

private theorem step_agree {n : ℕ} {f h : S}
    (hf : constantCoeff f = 0) (hh : constantCoeff h = 0)
    (ha : ∀ i < n, coeff i f = coeff i h) :
    coeff n (step f) = coeff n (step h) := by
  let d : S := (f + h) - C (1 / 120 : ℚ) *
    (f ^ 4 + f ^ 3 * h + f ^ 2 * h ^ 2 + f * h ^ 3 + h ^ 4)
  have hd : constantCoeff d = 0 := by simp [d, hf, hh]
  have hfactor : step f - step h = (f - h) * d := by unfold step d; ring
  apply sub_eq_zero.mp
  rw [← map_sub, hfactor]
  exact product_vanish (fun i hi => by rw [map_sub, ha i hi, sub_self]) hd

private noncomputable def approx : ℕ → S
  | 0 => 0
  | n+1 => step (approx n)

private theorem approx_zero (n : ℕ) : constantCoeff (approx n) = 0 := by
  induction n with
  | zero => simp [approx]
  | succ n ih => exact step_zero ih

private theorem stable (n : ℕ) : ∀ r s : ℕ, n < r → n < s →
    coeff n (approx r) = coeff n (approx s) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r s hr hs
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    exact step_agree (approx_zero r) (approx_zero s)
      (fun i hi => ih i hi r s (by omega) (by omega))

private noncomputable def inverse : S :=
  mk (fun n => coeff n (approx (n+1)))

private theorem inverse_zero : constantCoeff inverse = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, inverse, coeff_mk,
    coeff_zero_eq_constantCoeff_apply, approx_zero]

private theorem inverse_fixed : inverse = step inverse := by
  ext n
  change coeff n (mk _) = _
  rw [coeff_mk]
  change coeff n (step (approx n)) = _
  apply step_agree (approx_zero n) inverse_zero
  intro i hi
  change coeff i (approx n) = coeff i (mk _)
  rw [coeff_mk]
  exact stable i n (i+1) hi (by omega)

theorem existsUnique_inverse : ∃! f : S, constantCoeff f = 0 ∧ g f = X := by
  refine ⟨inverse, ⟨inverse_zero, (fixed_iff _).2 inverse_fixed⟩, ?_⟩
  intro f hf
  have heq := (fixed_iff f).mp hf.2
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    calc coeff n f = coeff n (step f) := congrArg _ heq
         _ = coeff n (step inverse) := step_agree hf.1 inverse_zero ih
         _ = coeff n inverse := congrArg _ inverse_fixed.symm

end OMA.P_mo_420866


namespace OMA.P_mo_420866

open PowerSeries OMA.S_mo_420866
open scoped PowerSeries

private abbrev R := ℚ⟦X⟧
private def Pos (f : R) : Prop := ∀ n, 0 ≤ coeff n f
private def Below (n : ℕ) (f : R) : Prop := ∀ i < n, 0 ≤ coeff i f

private theorem coeff_natmul (n k : ℕ) (f : R) :
    coeff n ((k : R) * f) = (k : ℚ) * coeff n f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

private theorem coeff_litmul (n k : ℕ) [k.AtLeastTwo] (f : R) :
    coeff n ((OfNat.ofNat k : R) * f) = (OfNat.ofNat k : ℚ) * coeff n f :=
  coeff_natmul n k f

private theorem pos_X : Pos X := by
  intro n
  rw [coeff_X]
  split <;> norm_num

private theorem pos_nat (k : ℕ) : Pos (k : R) := by
  intro n
  have h : 0 ≤ coeff n ((k : R) * 1) := by
    rw [coeff_natmul, coeff_one]
    split <;> positivity
  simpa using h

private theorem pos_add {f h : R} (hf : Pos f) (hh : Pos h) : Pos (f + h) := by
  intro n
  rw [map_add]
  exact add_nonneg (hf n) (hh n)

private theorem pos_mul {f h : R} (hf : Pos f) (hh : Pos h) : Pos (f * h) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hh p.2)

private theorem pos_pow {f : R} (hf : Pos f) : ∀ k : ℕ, Pos (f ^ k)
  | 0 => by simpa using pos_nat 1
  | k+1 => by rw [pow_succ]; exact pos_mul (pos_pow hf k) hf

private theorem below_add {n : ℕ} {f h : R} (hf : Below n f) (hh : Below n h) :
    Below n (f + h) := by
  intro i hi
  rw [map_add]
  exact add_nonneg (hf i hi) (hh i hi)

private theorem below_mul {n : ℕ} {f h : R} (hf : Below n f) (hh : Below n h) :
    Below n (f * h) := by
  intro i hi
  rw [coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  have hsum : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact mul_nonneg (hf p.1 (by omega)) (hh p.2 (by omega))

private theorem below_pow {n : ℕ} {f : R} (hf : Below n f) : ∀ k : ℕ, Below n (f ^ k)
  | 0 => by simpa using (show Below n (1 : R) from fun i _ => pos_nat 1 i)
  | k+1 => by rw [pow_succ]; exact below_mul (below_pow hf k) hf

private theorem mul_next {n : ℕ} {f h : R} (hf : Below n f) (hh : Below n h)
    (hf0 : constantCoeff f = 0) (hh0 : constantCoeff h = 0) :
    0 ≤ coeff n (f * h) := by
  rw [coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases hi : p.1 = 0
  · simp [hi, coeff_zero_eq_constantCoeff, hf0]
  by_cases hj : p.2 = 0
  · simp [hj, coeff_zero_eq_constantCoeff, hh0]
  exact mul_nonneg (hf p.1 (by omega)) (hh p.2 (by omega))

private theorem scaled_g (z : R) :
    120 * g z = 120 * z - 120 * z ^ 2 + z ^ 5 := by
  have hc : (120 : R) * C (1 / 120 : ℚ) = 1 := by
    calc (120 : R) * C (1 / 120 : ℚ) = C ((120 : ℚ) * (1 / 120)) := by
           rw [map_mul, map_ofNat]
         _ = 1 := by norm_num
  unfold g
  rw [mul_add, mul_sub, ← mul_assoc, hc, one_mul]

theorem positive_inverse_difference (f : R) (hf0 : constantCoeff f = 0) (hf : g f = X) :
    ∀ n : ℕ, 0 ≤ coeff n (g (f - X)) := by
  let u : R := 2 * f - f ^ 2
  let b : R := 4 * f + 2 * f ^ 2 + f ^ 3
  let w : R := f - X
  have hb : 120 * f - 120 * f ^ 2 + f ^ 5 = 120 * X := by rw [← scaled_g, hf]
  have cu : 60 * u = 120 * X + 52 * f ^ 2 + u * b := by
    unfold u b
    linear_combination hb
  have cf : 120 * f = 120 * X + 112 * f ^ 2 + u * b := by
    unfold u b
    linear_combination hb
  have u0 : constantCoeff u = 0 := by simp [u, hf0]
  have b0 : constantCoeff b = 0 := by simp [b, hf0]
  have good : ∀ n, 0 ≤ coeff n f ∧ 0 ≤ coeff n u := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have pf : Below n f := fun i hi => (ih i hi).1
      have pu : Below n u := fun i hi => (ih i hi).2
      have pb : Below n b :=
        below_add (below_add (below_mul (fun i _ => pos_nat 4 i) pf)
          (below_mul (fun i _ => pos_nat 2 i) (below_pow pf 2))) (below_pow pf 3)
      have hsq : 0 ≤ coeff n (f ^ 2) := by
        rw [pow_two]
        exact mul_next pf pf hf0 hf0
      have hub := mul_next pu pb u0 b0
      have hx := pos_X n
      have ef := congrArg (coeff n) cf
      have eu := congrArg (coeff n) cu
      simp only [map_add] at ef eu
      rw [coeff_litmul n 120 f, coeff_litmul n 120 X, coeff_litmul n 112 (f ^ 2)] at ef
      rw [coeff_litmul n 60 u, coeff_litmul n 120 X, coeff_litmul n 52 (f ^ 2)] at eu
      constructor <;> linarith
  have pf : Pos f := fun n => (good n).1
  have pu : Pos u := fun n => (good n).2
  have pb : Pos b := pos_add (pos_add (pos_mul (pos_nat 4) pf)
    (pos_mul (pos_nat 2) (pos_pow pf 2))) (pos_pow pf 3)
  have pw : Pos w := by
    intro n
    have ef := congrArg (coeff n) cf
    simp only [map_add] at ef
    rw [coeff_litmul n 120 f, coeff_litmul n 120 X, coeff_litmul n 112 (f ^ 2)] at ef
    have hsq := pos_pow pf 2 n
    have hub := pos_mul pu pb n
    change 0 ≤ coeff n (f - X)
    rw [map_sub]
    linarith
  have cert : 120 * g w = X *
      (80 * f + 120 * w + 5 * u * (4 + 2 * f + f ^ 2) +
        X * (4 * f ^ 3 + 3 * f ^ 2 * w + 2 * f * w ^ 2 + w ^ 3)) := by
    rw [scaled_g]
    unfold w u
    linear_combination hb
  have hR : Pos (120 * g w) := by
    rw [cert]
    apply pos_mul pos_X
    apply pos_add
    · apply pos_add (pos_add (pos_mul (pos_nat 80) pf) (pos_mul (pos_nat 120) pw))
      exact pos_mul (pos_mul (pos_nat 5) pu)
        (pos_add (pos_add (pos_nat 4) (pos_mul (pos_nat 2) pf)) (pos_pow pf 2))
    · apply pos_mul pos_X
      exact pos_add (pos_add (pos_add (pos_mul (pos_nat 4) (pos_pow pf 3))
        (pos_mul (pos_mul (pos_nat 3) (pos_pow pf 2)) pw))
        (pos_mul (pos_mul (pos_nat 2) pf) (pos_pow pw 2))) (pos_pow pw 3)
  intro n
  have h := hR n
  rw [coeff_litmul] at h
  change 0 ≤ coeff n (g w)
  norm_num at h
  linarith

end OMA.P_mo_420866

/-- The constructive reversion and the nonnegative tree decomposition together establish property S. -/
theorem OMA.solution : type_of% @OMA.S_mo_420866.main := by
  exact ⟨OMA.P_mo_420866.existsUnique_inverse, OMA.P_mo_420866.positive_inverse_difference⟩
