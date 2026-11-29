import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1

/-!
# Successor chains and the remaining ternary supplier at q = 53

The balance is the H1 statement of the q = 53 reduction by @RGerhardt-Pressmind.
The normalized balances for exponent eleven originate in @kaleidoKurt's
research/erdos1052-e11 (d2b15779c116fcfd970663586039ca67860f14ee).
The following divisibility proof and uniqueness calculation use only that
balance, the primality of the residual support and the total valuation.
-/

namespace OMA.ElevenQ53Chain
open Finset

theorem successor_mem {a : ℕ} {R : Finset ℕ}
    (prime : ∀ r ∈ R, Nat.Prime r)
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    {q r : ℕ} (hq : Nat.Prime q) (odd : q ≠ 2)
    (new : ¬ q ∣ 3^5*257*37*31*53) (mem : r ∈ R) (edge : q ∣ r+1) : q ∈ R := by
  have all : q ∣ ∏ p ∈ R, (p+1) :=
    dvd_trans edge (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) mem)
  have rhs : q ∣ 2^(a+1)*(3^5*257*37*31*53)*(∏ p ∈ R, p) :=
    bal ▸ (dvd_mul_of_dvd_right all _)
  rcases hq.dvd_mul.mp rhs with early | factor
  · rcases hq.dvd_mul.mp early with pow | fixed
    · have small : q ∣ 2 := hq.dvd_of_dvd_pow pow
      exact ((Nat.dvd_prime Nat.prime_two).mp small).elim
        (fun one => (hq.ne_one one).elim) (fun two => (odd two).elim)
    · exact (new fixed).elim
  · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp factor
    rcases (Nat.dvd_prime (prime p hp)).mp dv with one | eq
    · exact (hq.ne_one one).elim
    · exact eq ▸ hp

set_option maxRecDepth 50000 in
theorem both_chains {a : ℕ} {R : Finset ℕ}
    (prime : ∀ r ∈ R, Nat.Prime r)
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r)) :
    (6121 ∈ R → 3061 ∈ R ∧ 1531 ∈ R ∧ 383 ∈ R) ∧
    (1531 ∈ R → 383 ∈ R) ∧ (16381 ∈ R → 8191 ∈ R) := by
  have e1 (h : 6121 ∈ R) : 3061 ∈ R := successor_mem (q := 3061) (r := 6121) prime bal (by norm_num1)
      (by decide) (by norm_num1) h (by norm_num1)
  have e2 (h : 3061 ∈ R) : 1531 ∈ R := successor_mem (q := 1531) (r := 3061) prime bal (by norm_num1)
      (by decide) (by norm_num1) h (by norm_num1)
  have e3 (h : 1531 ∈ R) : 383 ∈ R := successor_mem (q := 383) (r := 1531) prime bal (by norm_num1)
      (by decide) (by norm_num1) h (by norm_num1)
  have e4 (h : 16381 ∈ R) : 8191 ∈ R := successor_mem (q := 8191) (r := 16381) prime bal (by norm_num1)
      (by decide) (by norm_num1) h (by norm_num1)
  exact ⟨fun h => ⟨e1 h,e2 (e1 h),e3 (e2 (e1 h))⟩,e3,e4⟩

theorem sum_one_indicator {T : Finset ℕ} {f : ℕ → ℕ} (one : ∑ p ∈ T, f p = 1) :
    ∃ q ∈ T, f q = 1 ∧ ∀ r ∈ T, r ≠ q → f r = 0 := by
  have nonzero : ∃ q ∈ T, f q ≠ 0 := by
    by_contra! neg
    have zero : ∑ p ∈ T, f p = 0 := Finset.sum_eq_zero (fun p hp => neg p hp)
    omega
  obtain ⟨q,hq,nz⟩ := nonzero
  have total := Finset.sum_erase_add T f hq
  have head : f q = 1 := by omega
  have rem : ∑ p ∈ T.erase q, f p = 0 := by omega
  refine ⟨q,hq,head,?_⟩
  intro r hr ne
  have le : f r ≤ ∑ p ∈ T.erase q, f p :=
    Finset.single_le_sum (fun p _ => Nat.zero_le (f p)) (Finset.mem_erase.mpr ⟨ne,hr⟩)
  omega

theorem unique_other_supplier {a : ℕ} {R : Finset ℕ}
    (prime : ∀ r ∈ R, Nat.Prime r)
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5)
    (supplier : 6121 ∈ R ∨ 1531 ∈ R) :
    383 ∈ R ∧ ∃ q ∈ R, q ≠ 383 ∧ (q+1).factorization 3 = 1 ∧
      ∀ r ∈ R, r ≠ 383 → r ≠ q → (r+1).factorization 3 = 0 := by
  let f (r : ℕ) := (r+1).factorization 3
  obtain ⟨big,mid,_⟩ := both_chains prime bal
  have c383 : 383 ∈ R := supplier.elim (fun h => (big h).2.2) mid
  have v53 : (53+1 : ℕ).factorization 3 = 3 := by decide +kernel
  have v383 : f 383 = 1 := by decide +kernel
  have total := Finset.sum_erase_add R f c383
  change (∑ r ∈ R, f r) + (53+1 : ℕ).factorization 3 = 5 at budget
  have one : ∑ r ∈ R.erase 383, f r = 1 := by omega
  obtain ⟨q,hq,hit,rest⟩ := sum_one_indicator one
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
  exact ⟨c383,q,mem,ne,hit,fun r hr nr => rest r (Finset.mem_erase.mpr ⟨nr,hr⟩)⟩

#print axioms unique_other_supplier
end OMA.ElevenQ53Chain
