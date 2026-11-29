import Weight257Profile

/-! Restrictions on the possible two-adic valuation of the exponent at 257. -/
namespace OMA.Weight257High
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open Weight257Sieve (double_index)

private def squareRemainder (b m : ℕ) : ℕ → ℕ
  | 0 => b%m
  | k+1 => let z := squareRemainder b m k; (z*z)%m

private theorem squareRemainder_eq (b m k : ℕ) :
    b^(2^k)%m=squareRemainder b m k := by
  induction k with
  | zero => simp [squareRemainder]
  | succ k ih =>
    rw [pow_succ 2, pow_mul, pow_two, Nat.mul_mod, ih]
    rfl

private theorem witness {q k : ℕ} (h : (squareRemainder 257 q k + 1)%q=0) :
    q∣257^(2^k)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod, squareRemainder_eq]
  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
/-- If the even exponent is divisible by 2048, its next possible two-adic
valuation is at least 19. The independent alternative starts at valuation 10. -/
theorem lift {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (m5 : 5∈P)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (start : 2048∣e) : 524288∣e := by
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,_,uniq,_,_,_,seed,_⟩ := facts pr hK bal
  have off (p : ℕ) (h5 : p≠5) (edge : 3∣p+1) : p∉P := by
    intro mem
    exact h5 (uniq 3 (by decide) (by decide) (by decide) p mem 5 m5 edge (by decide))
  have direct (p : ℕ) (prime : p.Prime) (h2 : p≠2) (hz : p∉({257}:Finset ℕ))
      (h5 : p≠5) (edge : 3∣p+1) : ¬p∣257^e+1 :=
    fun div => off p h5 edge (seed p prime h2 hz div)
  have indirect (p c : ℕ) (pp : p.Prime) (p2 : p≠2) (pz : p∉({257}:Finset ℕ))
      (pc : c.Prime) (c2 : c≠2) (cz : c∉({257}:Finset ℕ)) (c5 : c≠5)
      (bad : 3∣c+1) (edge : c∣p+1) : ¬p∣257^e+1 :=
    fun div => off c c5 bad (child c pc c2 cz p (seed p pp p2 pz div) edge)
  have h12 : 4096∣e := double_index start
    (witness (k:=11) (q:=114689) (by decide +kernel))
    (direct 114689 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have h13 : 8192∣e := double_index h12
    (witness (k:=12) (q:=319489) (by decide +kernel))
    (indirect 319489 743 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h14 : 16384∣e := double_index h13
    (witness (k:=13) (q:=124665857) (by decide +kernel))
    (direct 124665857 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have h15 : 32768∣e := double_index h14
    (witness (k:=14) (q:=163841) (by decide +kernel))
    (direct 163841 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have h16 : 65536∣e := double_index h15
    (witness (k:=15) (q:=11272193) (by decide +kernel))
    (direct 11272193 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have h17 : 131072∣e := double_index h16
    (witness (k:=16) (q:=786433) (by decide +kernel))
    (indirect 786433 11 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h18 : 262144∣e := double_index h17
    (witness (k:=17) (q:=409993217) (by decide +kernel))
    (direct 409993217 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have h19 : 524288∣e := double_index h18
    (witness (k:=18) (q:=26214401) (by decide +kernel))
    (direct 26214401 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  exact h19

/-- Across all unitary balances with unique repeated odd prime 257 and a
simple factor five, the even exponent at 257 has either exact two-adic
valuation ten or is divisible by 524288. -/
theorem actual_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (even : Even (n.factorization 257)) (five : 5∣n) :
    (n.factorization 257)%2048=1024 ∨ 524288∣n.factorization 257 := by
  obtain ⟨pr,m5,_,bal⟩ := Weight257.original_balance h unique five
  have prime := fun p hp => And.intro (pr p hp).1 (pr p hp).2.1
  have low := Weight257Sieve.thousand_twenty_four prime m5 even bal
  by_cases next : 2048∣n.factorization 257
  · exact Or.inr (lift prime m5 bal next)
  · left; omega

end OMA.Weight257High
#print axioms OMA.Weight257High.lift
#print axioms OMA.Weight257High.actual_exponent
