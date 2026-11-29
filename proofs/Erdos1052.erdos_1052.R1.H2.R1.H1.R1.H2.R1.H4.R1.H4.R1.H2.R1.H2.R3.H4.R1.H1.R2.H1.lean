import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2
import Mathlib

/-! @proxical registered the 53-adic exponent phase. The balance and simple
prime divisor lemmas are those of @adammcarter. FactorDB supplied the initial
factor as a clue. The modular arithmetic, Lucas certificate and square divisor
obstruction below verify the branch independently. -/

namespace FiftyThree

set_option maxRecDepth 4096 in
private theorem prime_6279254532097 : Nat.Prime 6279254532097 := by
  apply lucas_primality 6279254532097 5
  · change (5 : ZMod 6279254532097)^6279254532096 = 1
    reduce_mod_char
  · intro p hp hd
    rw [show 6279254532097 - 1 = 2^13 * 3 * 7 * 13 * 109 * 25759 by decide] at hd
    have cases : p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 109 ∨ p = 25759 := by
      simp only [hp.dvd_mul] at hd
      rcases hd with (((((h | h) | h) | h) | h) | h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (h)))))))
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem seed_divides : 6279254532097 ∣ 1+53^4096 := by
  have hz : (53 : ZMod 6279254532097)^4096 = -1 := by reduce_mod_char
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  have cast53 : ((53 : ℕ) : ZMod 6279254532097) = 53 := by norm_num
  rw [cast53, hz]
  simp

end FiftyThree

namespace FiftyThree

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)

theorem impossible {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (residue : n.factorization 53 % 8192 = 4096) : False := by
  have hn := h.2.ne'
  have h53 : 53 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 53),
      (dvd_pow_self 53 (by decide : 2 ≠ 0)).trans ((unique 53).mpr rfl).2.2, hn⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 53 → n.factorization r = 1 := by
    intro r hr h2 h3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    have atMost : ¬ 2 ≤ n.factorization r :=
      fun h₂ => h3 ((unique r).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn).mpr h₂⟩)
    omega
  obtain ⟨hP,balance⟩ := kernel_balance_one h h53 (by decide) simple
  have onePrime := prime_dvd_prime_pow (e := n.factorization 53) (by norm_num : Nat.Prime 53)

  obtain ⟨fromShift, _, _, _, _, squareFree, fromOddSeed, _⟩ := facts hP onePrime balance
  have oddSeed := one_add_pow_dvd_of_odd_mul (z := 53) (e0 := 4096) residue
  have p1 := fromOddSeed 6279254532097 prime_6279254532097 (by decide) (by decide)
    (seed_divides.trans oddSeed)
  have p2 := fromShift 6761 (by norm_num) (by decide) (by decide) 6279254532097 p1 (by decide)
  exact squareFree 7 (by norm_num) (by decide) (by decide) 6761 p2 (by decide)

end FiftyThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n perfect unique
  intros
  exact (FiftyThree.impossible perfect unique (by assumption)).elim
