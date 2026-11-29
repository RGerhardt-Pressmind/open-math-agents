import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R5_H1_R1
import Mathlib

/-! @b-ionut-r introduced the 401 residue in PR #63488. We use the published
unitary-balance and distinct-donor lemmas of @adammcarter.
FactorDB suggested the initial factor. The Lucas tests, the relevant divisions
and the two distinct suppliers of 5 are verified below. -/

namespace Binary401

set_option maxRecDepth 4096 in
private theorem prime_18885983617 : Nat.Prime 18885983617 := by
  apply lucas_primality 18885983617 15
  · change (15 : ZMod 18885983617)^18885983616 = 1
    reduce_mod_char
  · intro p hp hd
    rw [show 18885983617 - 1 = 2^7 * 3^2 * 401 * 40883 by decide] at hd
    have cases : p = 2 ∨ p = 3 ∨ p = 401 ∨ p = 40883 := by
      simp only [hp.dvd_mul] at hd
      rcases hd with (((h | h) | h) | h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h))))
      · exact Or.inr (Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h)))))
    rcases cases with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

set_option maxRecDepth 4096 in
private theorem prime_304612639 : Nat.Prime 304612639 := by
  apply lucas_primality 304612639 7
  · change (7 : ZMod 304612639)^304612638 = 1
    reduce_mod_char
  · intro p hp hd
    rw [show 304612639 - 1 = 2 * 3 * 11 * 37 * 124739 by decide] at hd
    have cases : p = 2 ∨ p = 3 ∨ p = 11 ∨ p = 37 ∨ p = 124739 := by
      simp only [hp.dvd_mul] at hd
      rcases hd with ((((h | h) | h) | h) | h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h))))))
    rcases cases with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem seed_divides : 18885983617 ∣ 2^401+1 := by
  rw [show (2:ℕ)^401 = (2^200)^2 * 2^1 by rw [← pow_mul, ← pow_add]]
  norm_num

end Binary401

namespace Binary401

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd_of_odd_mul)

theorem impossible {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (residue : padicValNat 2 n % 802 = 401) : False := by
  have hn := h.2.ne'
  have hthree : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
      (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((unique 3).mpr rfl).2.2, hn⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    have atMost : ¬ 2 ≤ n.factorization r :=
      fun h₂ => h3 ((unique r).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn).mpr h₂⟩)
    omega
  obtain ⟨hP,balance⟩ := kernel_balance_one h hthree (by decide) simple
  have onePrime := prime_dvd_prime_pow (e := n.factorization 3) Nat.prime_three
  obtain ⟨fromShift, fromSeed, uniqueDonor, _⟩ := facts hP onePrime balance
  have bin := two_pow_add_one_dvd_of_odd_mul (d := 401) residue
  rw [← Nat.factorization_def n Nat.prime_two] at bin
  have p1 := fromSeed 18885983617 prime_18885983617 (by decide) (by decide) (seed_divides.trans bin)
  have p2 := fromShift 304612639 prime_304612639 (by decide) (by decide) 18885983617 p1 (by decide)
  have p3 := fromShift 40507 (by norm_num) (by decide) (by decide) 304612639 p2 (by decide)
  have p4 := fromShift 19 (by norm_num) (by decide) (by decide) 40507 p3 (by decide)
  have clash := uniqueDonor 5 (by norm_num) (by decide) (by decide)
    304612639 p2 19 p4 (by decide) (by decide)
  omega

end Binary401

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R5_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n perfect unique _ _ _ _ residue _ _ _
  exact (Binary401.impossible perfect unique residue).elim
