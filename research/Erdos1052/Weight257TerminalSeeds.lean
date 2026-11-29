import Weight257Profile

/-! Terminal primes in the two sources of the repeated-257 branch. -/
namespace OMA.Weight257Terminals
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq prime_dvd_prime_pow)

private theorem one_257 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2) (five : 5∈P) (ha : a%16=8)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    (2^a+1).factorization 257=1 := by
  have off := Weight257Sieve.seed_has_one_copy pr five ha bal
  have sub : a/8∣a := ⟨8,by omega⟩
  have zero := Nat.factorization_eq_zero_of_not_dvd (fun h => off (dvd_trans h sub))
  simp only [Weight257.seed_valuation ha,zero,Nat.add_zero]

private theorem not_odd_source {e : ℕ} (ep : 0<e) : ¬257∣257^e+1 :=
  fun d => (by decide : ¬257∣1) ((Nat.dvd_add_right (dvd_pow_self 257 ep.ne')).mp d)

/-- No odd prime can occur in both sources, and each seed is squarefree. -/
theorem squarefree_seeds {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (five : 5∈P) (ha : a%16=8) (ep : 0<e)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    Nat.Coprime (2^a+1) (257^e+1) ∧ Squarefree (2^a+1) ∧ Squarefree (257^e+1) := by
  apply Nat.squarefree_mul_iff.mp
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q prime dup
  by_cases two : q=2
  · subst q
    have div4 : 4∣2^a := pow_dvd_pow 2 (show 2≤a by omega)
    have left : 2^a+1 ≡ 1 [MOD 4] := (Nat.modEq_zero_iff_dvd.mpr div4).add_right 1
    have right : 257^e+1 ≡ 2 [MOD 4] := by
      simpa only [one_pow] using ((show 257 ≡ 1 [MOD 4] by decide).pow e).add_right 1
    have res : ((2^a+1)*(257^e+1))%4=2 := left.mul right
    have zero := Nat.mod_eq_zero_of_dvd dup
    omega
  by_cases qz : q=257
  · subst q
    have val := (prime.pow_dvd_iff_le_factorization (n:=(2^a+1)*(257^e+1)) (by positivity)).mp
      (show 257^2∣(2^a+1)*(257^e+1) by simpa only [pow_two] using dup)
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,one_257 pr five ha bal,
      Nat.factorization_eq_zero_of_not_dvd (not_odd_source ep)] at val
    omega
  have hk : ∀ p : ℕ,p.Prime → p∣257^e → p∈({257}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  exact S_sq pr hk bal prime two (by simpa using qz) (dup.mul_right _)

set_option maxRecDepth 4096 in
private theorem from_seed {E k j p : ℕ} {S : Finset ℕ}
    (prime : p.Prime) (off2 : p≠2) (off257 : p≠257) (pr : ∀r∈S,r.Prime)
    (dv : p∣E) (bal : E*(∏r∈S,(r+1))=2^k*257^j*(∏r∈S,r)) : p∈S := by
  have hits := dv.mul_right (∏r∈S,(r+1))
  rw [bal] at hits
  rcases prime.dvd_mul.mp hits with base|members
  · rcases prime.dvd_mul.mp base with two|heavy
    · exact (off2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow two))).elim
    · exact (off257 ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 257)).mp
        (prime.dvd_of_dvd_pow heavy))).elim
  · obtain ⟨r,hr,edge⟩ := prime.prime.exists_mem_finset_dvd members
    exact ((Nat.prime_dvd_prime_iff_eq prime (pr r hr)).mp edge) ▸ hr

set_option maxRecDepth 4096 in
/-- Each ordinary prime of a seed is a distinct prime in its own component.
Removing its single exceptional factor gives the exact product of those primes. -/
theorem terminal_products {a e i j i' j' : ℕ} {P X Y : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (five : 5∈P) (ha : a%16=8) (ep : 0<e)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (xp : ∀p∈X,p.Prime) (yp : ∀p∈Y,p.Prime)
    (left : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (right : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)) :
    let T := (2^a+1).primeFactors.erase 257
    let W := (257^e+1).primeFactors.erase 2
    T⊆X ∧ W⊆Y ∧ 2^a+1=257*∏p∈T,p ∧ 257^e+1=2*∏p∈W,p := by
  dsimp only
  obtain ⟨_,sq1,sq2⟩ := squarefree_seeds pr five ha ep bal
  have base : 257∈(2^a+1).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨by decide,?_,by positivity⟩
    have val := one_257 pr five ha bal
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at val
    omega
  have two : 2∈(257^e+1).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨by decide,?_,by positivity⟩
    obtain ⟨q,hq⟩ := (show Odd (257^e : ℕ) from (show Odd (257:ℕ) by decide).pow)
    exact ⟨q+1,by omega⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨off,mem⟩ := mem_erase.mp hp
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have no : p≠2 := by
      rintro rfl
      exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (show a≠0 by omega))).mp dv)
    exact from_seed prime no off xp dv left
  · intro p hp
    obtain ⟨off,mem⟩ := mem_erase.mp hp
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp mem
    exact from_seed prime off (fun z => not_odd_source ep (z ▸ dv)) yp dv right
  · rw [Finset.mul_prod_erase _ (fun p : ℕ => p) base,Nat.prod_primeFactors_of_squarefree sq1]
  · rw [Finset.mul_prod_erase _ (fun p : ℕ => p) two,Nat.prod_primeFactors_of_squarefree sq2]

/-- Each prime assigned to the companion excludes all odd multiples of a
binary index at which that prime would divide the other seed. -/
theorem forbidden_index {a i j k p : ℕ} {X Y : Finset ℕ} (ha : a%16=8)
    (xp : ∀r∈X,r.Prime) (yp : ∀r∈Y,r.Prime ∧ r≠2 ∧ r≠257)
    (dis : Disjoint X Y) (mem : p∈Y)
    (dyadic : (2^a+1)*(∏r∈X,(r+1))=2^i*257^j*(∏r∈X,r))
    (atK : p∣2^(8*k)+1) : ¬k∣a/8 := by
  rintro ⟨t,mt⟩
  have odd : Odd (a/8) := ⟨a/16,by omega⟩
  rw [mt,Nat.odd_mul] at odd
  have mult : a=(8*k)*t := calc
    a=8*(a/8) := by omega
    _=(8*k)*t := by rw [mt,Nat.mul_assoc]
  have sub : 2^(8*k)+1∣2^a+1 := by
    rw [mult, pow_mul 2 (8*k) t]
    simpa only [one_pow] using odd.2.nat_add_dvd_pow_add_pow (2^(8*k)) 1
  have prime := yp p mem
  exact (disjoint_left.mp dis) (from_seed prime.1 prime.2.1 prime.2.2 xp (atK.trans sub) dyadic) mem

end OMA.Weight257Terminals
#print axioms OMA.Weight257Terminals.terminal_products
#print axioms OMA.Weight257Terminals.forbidden_index
