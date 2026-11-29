import OMAStatements.S_mo_346628

/-!
# A finite exponential-moment bound for simultaneous occupancy

Weight each bin in an outcome by one half to the power of its load.
For a fixed bin the sum of these weights over all outcomes factors over
the independent throws. Each unsuccessful outcome has at least `m-k+1`
bins of load less than `r`; summing their weights bounds the failure count.
-/

namespace Occupancy346628

open Finset OMA.S_mo_346628

private theorem weight_product {m N : ℕ} (a : Fin N → Fin m) (b : Fin m) :
    ((1/2 : ℝ) ^ load a b) =
      ∏ i, (if a i = b then (1/2 : ℝ) else 1) := by
  simp [load, Finset.prod_ite]

private theorem weight_sum (m N : ℕ) (b : Fin m) :
    ∑ a : Fin N → Fin m, (1/2 : ℝ) ^ load a b = ((m : ℝ) - 1/2) ^ N := by
  simp_rw [weight_product]
  rw [← Fintype.sum_pow (fun j : Fin m => if j = b then (1/2 : ℝ) else 1)]
  congr 1
  calc
    _ = ∑ j : Fin m, (1 - if j = b then (1/2 : ℝ) else 0) := by
      apply sum_congr rfl
      intro j _
      split <;> norm_num
    _ = _ := by simp [sum_sub_distrib]

private theorem low_indicator_le_weight {m N : ℕ} (r : ℕ) (a : Fin N → Fin m)
    (b : Fin m) :
    (if load a b < r then (1 : ℝ) else 0) ≤
      2 ^ (r-1) * (1/2 : ℝ) ^ load a b := by
  split_ifs with h
  · rw [one_div_pow, ← div_eq_mul_one_div, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · positivity

private theorem pointwise {m N k r : ℕ} (hk : k ≤ m) (a : Fin N → Fin m) :
    (if occupied r a < k then (↑(m - k + 1) : ℝ) else 0) ≤
      ∑ b : Fin m, (2:ℝ) ^ (r-1) * (1/2 : ℝ) ^ load a b := by
  classical
  calc
    _ ≤ ∑ b : Fin m, (if load a b < r then (1 : ℝ) else 0) := by
      rw [sum_boole]
      split_ifs with h
      · have hd := (univ : Finset (Fin m)).card_filter_add_card_filter_not
          (fun b => r ≤ load a b)
        simp only [not_le, card_univ, Fintype.card_fin] at hd
        unfold occupied at h
        exact_mod_cast (show m - k + 1 ≤ _ by omega)
      · positivity
    _ ≤ _ := sum_le_sum (fun b _ => low_indicator_le_weight r a b)

/-- The expected number of underfilled bins, together with Markov's
inequality for their number, gives this finite bound on the failure count. -/
theorem failure_count {m N k r : ℕ} (hk : k ≤ m) :
    ((univ.filter fun a : Fin N → Fin m => occupied r a < k).card : ℝ) *
      (↑(m-k+1) : ℝ) ≤ (m:ℝ) * 2 ^ (r-1) * ((m : ℝ) - 1/2) ^ N := by
  classical
  calc
    _ = ∑ a : Fin N → Fin m, (if occupied r a < k then (↑(m - k + 1) : ℝ) else 0) := by
      simp [sum_ite]
      ring
    _ ≤ _ := sum_le_sum (fun a _ => pointwise hk a)
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum, weight_sum]
      simp [mul_assoc, mul_left_comm]

/-- The one-bin exponential decay and the loss of at least `m-k+1` bins
on failure hold simultaneously for every number of throws. -/
theorem failure_probability {m k r N : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    1 - successProbability m k r N ≤
      ((m : ℝ) * 2 ^ (r-1) / (↑(m-k+1) : ℝ)) *
        (1 - 1 / (2 * (m : ℝ))) ^ N := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : (0 : ℝ) < (↑(m-k+1) : ℝ) := by positivity
  let good := (univ.filter fun a : Fin N → Fin m => k ≤ occupied r a).card
  let bad := (univ.filter fun a : Fin N → Fin m => occupied r a < k).card
  have ht : good + bad = m ^ N := by
    simpa [good, bad, not_le] using
      (univ : Finset (Fin N → Fin m)).card_filter_add_card_filter_not (fun a => k ≤ occupied r a)
  have ht' : (good : ℝ) + (bad : ℝ) = (m : ℝ)^N := by exact_mod_cast ht
  have hcount := failure_count (N := N) (r := r) hk
  change (bad : ℝ) * _ ≤ _ at hcount
  have hp : 0 < (m : ℝ)^N := pow_pos hm' _
  have hratio : 1 - 1 / (2 * (m : ℝ)) = ((m : ℝ) - 1/2) / m := by
    field_simp
  change 1 - (good : ℝ) / (m : ℝ)^N ≤ _
  rw [hratio, div_pow]
  calc
    1 - (good : ℝ)/(m : ℝ)^N = (bad : ℝ)/(m : ℝ)^N := by
      field_simp
      linarith
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp, div_mul_eq_mul_div, le_div_iff₀ hb]
      exact hcount

private theorem decay {m N : ℕ} (hm : 0 < m) :
    (1 - 1/(2*(m:ℝ)))^N ≤ Real.exp (-((N:ℝ)/(2*m))) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 0 < 2 * (m:ℝ) := by linarith
  have hnonneg : 0 ≤ 1 - 1/(2*(m:ℝ)) := by
    rw [sub_nonneg, div_le_one h2]
    linarith
  calc
    _ ≤ (Real.exp (-(1/(2*(m:ℝ)))))^N := by
      apply pow_le_pow_left₀ hnonneg _ N
      linarith [Real.add_one_le_exp (-(1/(2*(m:ℝ))))]
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end Occupancy346628

open OMA.S_mo_346628

theorem OMA.solution : type_of% @OMA.S_mo_346628.main := by
  intro m k r δ hm hk hδ _ N hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : (0 : ℝ) < (↑(m-k+1) : ℝ) := by positivity
  let A := (m : ℝ) * 2^(r-1)
  let B := (↑(m-k+1) : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := hb
  have hbound : 2 * (m:ℝ) * Real.log (A/(B*δ)) ≤ (N:ℝ) := calc
    _ ≤ (sufficientThrows m k r δ : ℝ) := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast hN
  have hlog : Real.log (A/(B*δ)) ≤ (N:ℝ)/(2*(m:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hsmall : Real.exp (-((N:ℝ)/(2*(m:ℝ)))) ≤ (A/(B*δ))⁻¹ := by
    rw [← Real.exp_log (show 0 < A/(B*δ) by positivity), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hlog)
  have htail := Occupancy346628.failure_probability (r := r) (N := N) hm hk
  have h : 1 - successProbability m k r N ≤ δ := calc
    _ ≤ A/B * (1-1/(2*(m:ℝ)))^N := htail
    _ ≤ A/B * (A/(B*δ))⁻¹ := by
      gcongr
      exact (Occupancy346628.decay (N := N) hm).trans hsmall
    _ = δ := by field_simp
  linarith
