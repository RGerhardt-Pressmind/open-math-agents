import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# The dyadic exponent in the normalized 3¹¹ branch of Erdős 1052

In the residual identity introduced in @npnelson’s reduction #41536 the dyadic
exponent is at least 1096. Every prime divisor of its odd part is at least 137.
See `ElevenIndex.normalized_exponent` at the end for the complete hypotheses.

The proof first counts prime valuations. If an odd index divides `a/8`, every
prime of `2^(8*index)+1` is a compulsory seed. Primes dividing a successor `p+1`
are compulsory as well, except for 2, 3 and 257. A chain reaching a forbidden
prime, a repeated prime or two distinct suppliers for a single 5 is impossible.
All finite modular powers and Lucas primality certificates are checked by Lean.

Credits for the underlying balance and earlier results on the stronger originating
problem appear with the certificates below. The public reduction and prior results
are available at https://github.com/lefttosolve2/open-math-agents/pull/41536 .
-/

/- Valuations for the branch with simple factor 257 and repeated factor 3. -/
namespace Seed257

lemma valuation_at {R : Finset ℕ} {a : ℕ} (hr : ∀ p∈R, p.Prime)
    (bal : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p)) (r : ℕ) :
    (2^a+1).factorization r + (if r=2 then 18 else 0) + (∑ p∈R,(p+1).factorization r) =
    (if r=2 then a+1 else 0) + (if r=3 then 6 else 0) + (if r=257 then 1 else 0) +
    (if r∈R then 1 else 0) := by
  have den : (∏ p∈R,p) ≠ 0 := (Finset.prod_pos fun p h => (hr p h).pos).ne'
  have num : (∏ p∈R,(p+1)) ≠ 0 := (Finset.prod_pos fun p _ => Nat.succ_pos p).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul (a:=(2^a+1)*2^18) (by positivity) num,
      Nat.factorization_mul (a:=2^(a+1)*(3^6*257)) (by positivity) den,
      Nat.factorization_mul (a:=2^a+1) (by positivity) (by positivity),
      Nat.factorization_mul (a:=2^(a+1)) (by positivity) (by positivity),
      Nat.factorization_mul (a:=3^6) (by decide) (by decide),
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (hr p h).ne_zero),
      Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow,
      Nat.prime_three.factorization_pow,(by norm_num : Nat.Prime 257).factorization] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑ p∈R, p.factorization r) = if r∈R then 1 else 0 := by
    calc (∑ p∈R, p.factorization r) = ∑ p∈R, (if p=r then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(hr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,add_assoc,eq_comm] using values

lemma exponent_mod_sixteen {a : ℕ} (hd : 257∣2^a+1) : a%16=8 := by
  have cycle : 2^a ≡ 2^(a%16) [MOD 257] := by
    calc 2^a = (2^16)^(a/16)*2^(a%16) := by
              rw [← pow_mul,← pow_add]; congr 1; omega
         _ ≡ 1^(a/16)*2^(a%16) [MOD 257] :=
              ((show 2^16 ≡ 1 [MOD 257] by decide).pow _).mul_right _
         _ = _ := by simp
  have small := Nat.modEq_zero_iff_dvd.mp ((cycle.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have table : ∀ t : Fin 16, 257 ∣ 2 ^ t.val + 1 → t.val = 8 := by
    intro ⟨t,ht⟩; dsimp; interval_cases t <;> norm_num
  exact table ⟨a%16,by omega⟩ small

lemma index_coprime {a : ℕ} (hmod : a%16=8) (v : (2^a+1).factorization 257=1) : ¬257∣a := by
  rintro ⟨u,hu⟩
  have umod : u%16=8 := by omega
  let k := u/16
  have idx : a=(8*257)*(2*k+1) := by dsimp [k]; omega
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  have lift : 257^2 ∣ 2^(8*257)+1 := by
    rw [show 8*257 = (8*128)*2+8 by decide, pow_add, pow_mul, pow_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    reduce_mod_char
  have hd : 257^2 ∣ 2^a+1 := by
    rw [idx,pow_mul]
    exact lift.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^(8*257)) 1)
  have two := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization
    (by positivity : 2^a+1 ≠ 0)).mp hd
  omega

theorem ledger {R : Finset ℕ} {a : ℕ} (ha : 8≤a)
    (hr : ∀ p∈R, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠257)
    (no : ∀ p∈R, ¬257∣p+1)
    (bal : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p)) :
    (2^a+1).factorization 257=1 ∧ a%16=8 ∧ ¬257∣a ∧
    (∑ p∈R,(p+1).factorization 3)=6 ∧ a=17+(∑ p∈R,(p+1).factorization 2) ∧
    Squarefree (2^a+1) := by
  have V := valuation_at (fun p h => (hr p h).1) bal
  have h257 : 257∉R := fun h => (hr 257 h).2.2.2 rfl
  have h2 : 2∉R := fun h => (hr 2 h).2.1 rfl
  have h3 : 3∉R := fun h => (hr 3 h).2.2.1 rfl
  have none : (∑ p∈R,(p+1).factorization 257)=0 :=
    Finset.sum_eq_zero (fun p h => Nat.factorization_eq_zero_of_not_dvd (no p h))
  have vz := V 257
  norm_num [h257,none] at vz
  have hz : Nat.Prime 257 := by norm_num
  have hd : 257 ∣ 2^a+1 := by
    simpa only [pow_one] using (hz.pow_dvd_iff_le_factorization (by positivity : 2^a+1 ≠ 0)).mpr vz.ge
  have mod := exponent_mod_sixteen hd
  have v2 : (2^a+1).factorization 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    have p : 2∣2^a := dvd_pow_self 2 (Nat.ne_of_gt ((by decide : 0<8).trans_le ha))
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right p).mp d)
  have v3 : (2^a+1).factorization 3=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    obtain ⟨k,hk⟩ : 2∣a := by omega
    have one : 2^a ≡ 1 [MOD 3] := by
      rw [hk,pow_mul]
      simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow k
    exact (by decide : ¬(1+1:ℕ) ≡ 0 [MOD 3]) ((one.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  have th := V 3
  have tw := V 2
  norm_num [h3,v3] at th
  norm_num [h2,v2] at tw
  refine ⟨vz,mod,index_coprime mod vz,th,by omega,?_⟩
  apply (Nat.squarefree_iff_factorization_le_one (by positivity)).mpr
  intro p
  by_cases is2 : p=2
  · simp [is2,v2]
  by_cases is3 : p=3
  · simp [is3,v3]
  by_cases is257 : p=257
  · simp [is257,vz]
  have rest := V p
  simp only [is2,is3,is257,if_false,add_zero,zero_add] at rest
  split at rest <;> omega

end Seed257

/- Consequences of the normalized 3^11 residual balance in reduction #41536. -/
namespace ElevenIndex
open Finset
set_option maxRecDepth 8192

def excluded : Finset ℕ := insert 3 {7,17,67,83,331,661,257,43,11}

structure Graph (R : Finset ℕ) (a : ℕ) : Prop where
  absent : ∀ p ∈ excluded, p ∉ R
  root : ∀ p : ℕ, p.Prime → p≠2 → p≠3 → p≠257 → p∣2^a+1 → p∈R
  next : ∀ c q : ℕ, c.Prime → c≠2 → c≠3 → c≠257 → q∈R → c∣q+1 → c∈R
  square : ∀ c q : ℕ, c.Prime → c≠2 → c≠3 → c≠257 → q∈R → ¬c*c∣q+1
  budget : ∀ q∈R, (q+1).factorization 3 ≤ 6

theorem graph_of_balance {R : Finset ℕ} {a : ℕ}
    (pr : ∀ p∈R, p.Prime ∧ p≠2 ∧ p∉excluded)
    (bal : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p))
    (six : (∑ p ∈ R,(p+1).factorization 3) ≤ 6) : Graph R a := by
  have k : ∀ c : ℕ, c.Prime → c∣3^6*257 → c∈({3,257}:Finset ℕ) := by
    intro c hc h
    rw [mem_insert,mem_singleton]
    rcases hc.dvd_mul.mp h with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h)
  have out {c : ℕ} (h : c≠3) (z : c≠257) : c ∉ ({3,257} : Finset ℕ) := by simp [h,z]
  obtain ⟨nxt,root,_,_,_,sq,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun p h => ⟨(pr p h).1,(pr p h).2.1⟩) k bal
  refine ⟨fun p hp h => (pr p h).2.2 hp, fun _ hc h2 h3 hz => root _ hc h2 (out h3 hz),
    fun c q hc h2 h3 hz => nxt c hc h2 (out h3 hz) q,
    fun c q hc h2 h3 hz => sq c hc h2 (out h3 hz) q,?_⟩
  intro q hq
  exact (single_le_sum (f:=fun p : ℕ => (p+1).factorization 3) (fun _ _ => Nat.zero_le _) hq).trans six

lemma root_from_index {a k p : ℕ} (residue : a%16=8) (divides : k∣a/8)
    (witness : p∣2^(8*k)+1) : p∣2^a+1 := by
  obtain ⟨m,hm⟩ := divides
  have odd : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  rw [hm] at odd
  have om : Odd m := (Nat.odd_mul.mp odd).2
  have form : a = (8*k)*m := calc
    a = 8*(a/8) := by omega
    _ = _ := by rw [hm, Nat.mul_assoc]
  rw [form,pow_mul]
  exact witness.trans (by simpa only [one_pow] using (om.nat_add_dvd_pow_add_pow (2^(8*k)) 1))

end ElevenIndex

/- Finite factor-chain certificates for divisors of a/8. -/
namespace ElevenIndex
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime97 : Nat.Prime 97 := by norm_num
private theorem prime101 : Nat.Prime 101 := by norm_num
private theorem prime103 : Nat.Prime 103 := by norm_num
private theorem prime109 : Nat.Prime 109 := by norm_num
private theorem prime167 : Nat.Prime 167 := by norm_num
private theorem prime181 : Nat.Prime 181 := by norm_num
private theorem prime349 : Nat.Prime 349 := by norm_num
private theorem prime389 : Nat.Prime 389 := by norm_num
private theorem prime439 : Nat.Prime 439 := by norm_num
private theorem prime859 : Nat.Prime 859 := by norm_num
private theorem prime983 : Nat.Prime 983 := by norm_num
private theorem prime1019 : Nat.Prime 1019 := by norm_num
private theorem prime1087 : Nat.Prime 1087 := by norm_num
private theorem prime1091 : Nat.Prime 1091 := by norm_num
private theorem prime1217 : Nat.Prime 1217 := by norm_num
private theorem prime1609 : Nat.Prime 1609 := by norm_num
private theorem prime1669 : Nat.Prime 1669 := by norm_num
private theorem prime1721 : Nat.Prime 1721 := by norm_num
private theorem prime2089 : Nat.Prime 2089 := by norm_num
private theorem prime2683 : Nat.Prime 2683 := by norm_num
private theorem prime2699 : Nat.Prime 2699 := by norm_num
private theorem prime2791 : Nat.Prime 2791 := by norm_num
private theorem prime3067 : Nat.Prime 3067 := by norm_num
private theorem prime3617 : Nat.Prime 3617 := by norm_num
private theorem prime3739 : Nat.Prime 3739 := by norm_num
private theorem prime3931 : Nat.Prime 3931 := by norm_num
private theorem prime4129 : Nat.Prime 4129 := by norm_num
private theorem prime4177 : Nat.Prime 4177 := by norm_num
private theorem prime4289 : Nat.Prime 4289 := by norm_num
private theorem prime5153 : Nat.Prime 5153 := by norm_num
private theorem prime6113 : Nat.Prime 6113 := by norm_num
private theorem prime6277 : Nat.Prime 6277 := by norm_num
private theorem prime6841 : Nat.Prime 6841 := by norm_num
private theorem prime7457 : Nat.Prime 7457 := by norm_num
private theorem prime7649 : Nat.Prime 7649 := by norm_num
private theorem prime8353 : Nat.Prime 8353 := by norm_num
private theorem prime11681 : Nat.Prime 11681 := by norm_num
private theorem prime11969 : Nat.Prime 11969 := by norm_num
private theorem prime13681 : Nat.Prime 13681 := by norm_num
private theorem prime14177 : Nat.Prime 14177 := by norm_num
private theorem prime15329 : Nat.Prime 15329 := by norm_num
private theorem prime16097 : Nat.Prime 16097 := by norm_num
private theorem prime16193 : Nat.Prime 16193 := by norm_num
private theorem prime18401 : Nat.Prime 18401 := by norm_num
private theorem prime19777 : Nat.Prime 19777 := by norm_num
private theorem prime22433 : Nat.Prime 22433 := by norm_num
private theorem prime22721 : Nat.Prime 22721 := by norm_num
private theorem prime23689 : Nat.Prime 23689 := by norm_num
private theorem prime23761 : Nat.Prime 23761 := by norm_num
private theorem prime25601 : Nat.Prime 25601 := by norm_num
private theorem prime27361 : Nat.Prime 27361 := by norm_num
private theorem prime28961 : Nat.Prime 28961 := by norm_num
private theorem prime30113 : Nat.Prime 30113 := by norm_num
private theorem prime30497 : Nat.Prime 30497 := by norm_num
private theorem prime30977 : Nat.Prime 30977 := by norm_num
private theorem prime32143 : Nat.Prime 32143 := by norm_num
private theorem prime32609 : Nat.Prime 32609 := by norm_num
private theorem prime32801 : Nat.Prime 32801 := by norm_num
private theorem prime34913 : Nat.Prime 34913 := by norm_num
private theorem prime37057 : Nat.Prime 37057 := by norm_num
private theorem prime38113 : Nat.Prime 38113 := by norm_num
private theorem prime38177 : Nat.Prime 38177 := by norm_num
private theorem prime39233 : Nat.Prime 39233 := by norm_num
private theorem prime40357 : Nat.Prime 40357 := by norm_num
private theorem prime41729 : Nat.Prime 41729 := by norm_num
private theorem prime43609 : Nat.Prime 43609 := by norm_num
private theorem prime43627 : Nat.Prime 43627 := by norm_num
private theorem prime47521 : Nat.Prime 47521 := by norm_num
private theorem prime50849 : Nat.Prime 50849 := by norm_num
private theorem prime58049 : Nat.Prime 58049 := by norm_num
private theorem prime58913 : Nat.Prime 58913 := by norm_num
private theorem prime60353 : Nat.Prime 60353 := by norm_num
private theorem prime64609 : Nat.Prime 64609 := by norm_num
private theorem prime65729 : Nat.Prime 65729 := by norm_num
private theorem prime69761 : Nat.Prime 69761 := by norm_num
private theorem prime72673 : Nat.Prime 72673 := by norm_num
private theorem prime75323 : Nat.Prime 75323 := by norm_num
private theorem prime79393 : Nat.Prime 79393 := by norm_num
private theorem prime80449 : Nat.Prime 80449 := by norm_num
private theorem prime80513 : Nat.Prime 80513 := by norm_num
private theorem prime80713 : Nat.Prime 80713 := by norm_num
private theorem prime87649 : Nat.Prime 87649 := by norm_num
private theorem prime102031 : Nat.Prime 102031 := by norm_num
private theorem prime118529 : Nat.Prime 118529 := by norm_num
private theorem prime122561 : Nat.Prime 122561 := by norm_num
private theorem prime124097 : Nat.Prime 124097 := by norm_num
private theorem prime129313 : Nat.Prime 129313 := by norm_num
private theorem prime149249 : Nat.Prime 149249 := by norm_num
private theorem prime149377 : Nat.Prime 149377 := by norm_num
private theorem prime153089 : Nat.Prime 153089 := by norm_num
private theorem prime164449 : Nat.Prime 164449 := by norm_num
private theorem prime166081 : Nat.Prime 166081 := by norm_num
private theorem prime203617 : Nat.Prime 203617 := by norm_num
private theorem prime211441 : Nat.Prime 211441 := by norm_num
private theorem prime261761 : Nat.Prime 261761 := by norm_num
private theorem prime275393 : Nat.Prime 275393 := by norm_num
private theorem prime279121 : Nat.Prime 279121 := by norm_num
private theorem prime290497 : Nat.Prime 290497 := by norm_num
private theorem prime422881 : Nat.Prime 422881 := by norm_num
private theorem prime426401 : Nat.Prime 426401 := by norm_num
private theorem prime446081 : Nat.Prime 446081 := by norm_num
private theorem prime451937 : Nat.Prime 451937 := by norm_num
private theorem prime457057 : Nat.Prime 457057 := by norm_num
private theorem prime558241 : Nat.Prime 558241 := by norm_num
private theorem prime643681 : Nat.Prime 643681 := by norm_num
private theorem prime720961 : Nat.Prime 720961 := by norm_num
private theorem prime730049 : Nat.Prime 730049 := by norm_num
private theorem prime744721 : Nat.Prime 744721 := by norm_num
private theorem prime782209 : Nat.Prime 782209 := by norm_num
private theorem prime784961 : Nat.Prime 784961 := by norm_num
private theorem prime828673 : Nat.Prime 828673 := by norm_num
private theorem prime964289 : Nat.Prime 964289 := by norm_num
private theorem prime1211489 : Nat.Prime 1211489 := by norm_num
private theorem prime1261489 : Nat.Prime 1261489 := by norm_num
private theorem prime1287329 : Nat.Prime 1287329 := by norm_num
private theorem prime1452833 : Nat.Prime 1452833 := by norm_num
private theorem prime1489441 : Nat.Prime 1489441 := by norm_num
private theorem prime1599137 : Nat.Prime 1599137 := by norm_num
private theorem prime1615499 : Nat.Prime 1615499 := by norm_num
private theorem prime1644001 : Nat.Prime 1644001 := by norm_num
private theorem prime1739233 : Nat.Prime 1739233 := by norm_num
private theorem prime2199521 : Nat.Prime 2199521 := by norm_num
private theorem prime2522977 : Nat.Prime 2522977 := by norm_num
private theorem prime2696699 : Nat.Prime 2696699 := by norm_num
private theorem prime3013697 : Nat.Prime 3013697 := by norm_num
private theorem prime3060929 : Nat.Prime 3060929 := by norm_num
private theorem prime3647393 : Nat.Prime 3647393 := by norm_num
private theorem prime3792673 : Nat.Prime 3792673 := by norm_num
private theorem prime3853249 : Nat.Prime 3853249 := by norm_num
private theorem prime3968801 : Nat.Prime 3968801 := by norm_num
private theorem prime5648449 : Nat.Prime 5648449 := by norm_num
private theorem prime6925153 : Nat.Prime 6925153 := by norm_num
private theorem prime9692993 : Nat.Prime 9692993 := by norm_num
private theorem prime12486049 : Nat.Prime 12486049 := by norm_num
private theorem prime13329889 : Nat.Prime 13329889 := by norm_num
private theorem prime13777601 : Nat.Prime 13777601 := by norm_num
private theorem prime14565217 : Nat.Prime 14565217 := by norm_num
private theorem prime16180193 : Nat.Prime 16180193 := by norm_num
private theorem prime16451489 : Nat.Prime 16451489 := by norm_num

/-- Each listed index has a forbidden seed or a compulsory successor violating the balance. -/
theorem finite_sieve {a : ℕ} {R : Finset ℕ} (g : Graph R a) (residue : a%16=8) :
    ∀ d ∈ ([3,7,19,25,29,37,43,47,55,67,89,97,101,103,107,113,115,121,131,163,169,173,179,187,191,193,205,223,227,233,239,253,263,277,295,299,331,355,365,383,389,395,397,409,419,443,449,451,463,479,487,503,523,529,533,545,547,571,583,607,613,641,649,671,673,685,697,701,745,751,757,793,821,827,857,877,881,905,907,913,941,943,949,953,961,971,1003,1013,1019,1027,1037,1079,1091,1151,1163,1193] : List ℕ), ¬d∣a/8 := by
  have b7 : 7 ∉ R := g.absent 7 (by decide +kernel)
  have b11 : 11 ∉ R := g.absent 11 (by decide +kernel)
  have b13 : 13 ∉ R := fun h => b7 (g.next 7 13 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b17 : 17 ∉ R := g.absent 17 (by decide +kernel)
  have b41 : 41 ∉ R := fun h => b7 (g.next 7 41 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b43 : 43 ∉ R := g.absent 43 (by decide +kernel)
  have b67 : 67 ∉ R := g.absent 67 (by decide +kernel)
  have b97 : 97 ∉ R := fun h => (g.square 7 97 prime7 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b101 : 101 ∉ R := fun h => b17 (g.next 17 101 prime17 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b103 : 103 ∉ R := fun h => b13 (g.next 13 103 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b167 : 167 ∉ R := fun h => b7 (g.next 7 167 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b181 : 181 ∉ R := fun h => b7 (g.next 7 181 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b349 : 349 ∉ R := fun h => (g.square 5 349 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b389 : 389 ∉ R := fun h => b13 (g.next 13 389 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b439 : 439 ∉ R := fun h => b11 (g.next 11 439 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b859 : 859 ∉ R := fun h => b43 (g.next 43 859 prime43 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b983 : 983 ∉ R := fun h => b41 (g.next 41 983 prime41 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1019 : 1019 ∉ R := fun h => b17 (g.next 17 1019 prime17 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1087 : 1087 ∉ R := fun h => b17 (g.next 17 1087 prime17 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1091 : 1091 ∉ R := fun h => b7 (g.next 7 1091 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1217 : 1217 ∉ R := fun h => b7 (g.next 7 1217 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1609 : 1609 ∉ R := fun h => b7 (g.next 7 1609 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1669 : 1669 ∉ R := fun h => b167 (g.next 167 1669 prime167 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1721 : 1721 ∉ R := fun h => b7 (g.next 7 1721 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b2089 : 2089 ∉ R := fun h => b11 (g.next 11 2089 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b2683 : 2683 ∉ R := fun h => b11 (g.next 11 2683 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b2699 : 2699 ∉ R := fun h => (g.square 5 2699 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b2791 : 2791 ∉ R := fun h => b349 (g.next 349 2791 prime349 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b3067 : 3067 ∉ R := fun h => b13 (g.next 13 3067 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b3617 : 3617 ∉ R := fun h => b67 (g.next 67 3617 prime67 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b3739 : 3739 ∉ R := fun h => b11 (g.next 11 3739 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b3931 : 3931 ∉ R := fun h => b983 (g.next 983 3931 prime983 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b4129 : 4129 ∉ R := fun h => b7 (g.next 7 4129 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b4177 : 4177 ∉ R := fun h => b2089 (g.next 2089 4177 prime2089 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b4289 : 4289 ∉ R := fun h => b11 (g.next 11 4289 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b5153 : 5153 ∉ R := fun h => b859 (g.next 859 5153 prime859 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b6113 : 6113 ∉ R := fun h => b1019 (g.next 1019 6113 prime1019 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b6277 : 6277 ∉ R := fun h => b43 (g.next 43 6277 prime43 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b6841 : 6841 ∉ R := fun h => b11 (g.next 11 6841 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b7457 : 7457 ∉ R := fun h => b11 (g.next 11 7457 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b7649 : 7649 ∉ R := fun h => (g.square 5 7649 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b8353 : 8353 ∉ R := fun h => b4177 (g.next 4177 8353 prime4177 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b11681 : 11681 ∉ R := fun h => b11 (g.next 11 11681 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b11969 : 11969 ∉ R := fun h => b7 (g.next 7 11969 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b13681 : 13681 ∉ R := fun h => b6841 (g.next 6841 13681 prime6841 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b14177 : 14177 ∉ R := fun h => b17 (g.next 17 14177 prime17 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b15329 : 15329 ∉ R := fun h => b7 (g.next 7 15329 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b16097 : 16097 ∉ R := fun h => b2683 (g.next 2683 16097 prime2683 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b16193 : 16193 ∉ R := fun h => b2699 (g.next 2699 16193 prime2699 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b18401 : 18401 ∉ R := fun h => b3067 (g.next 3067 18401 prime3067 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b19777 : 19777 ∉ R := fun h => b11 (g.next 11 19777 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b22433 : 22433 ∉ R := fun h => b3739 (g.next 3739 22433 prime3739 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b22721 : 22721 ∉ R := fun h => b7 (g.next 7 22721 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b23689 : 23689 ∉ R := fun h => b103 (g.next 103 23689 prime103 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b23761 : 23761 ∉ R := fun h => (g.square 109 23761 prime109 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b25601 : 25601 ∉ R := fun h => b17 (g.next 17 25601 prime17 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b27361 : 27361 ∉ R := fun h => b13681 (g.next 13681 27361 prime13681 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b28961 : 28961 ∉ R := fun h => b1609 (g.next 1609 28961 prime1609 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b30113 : 30113 ∉ R := fun h => b7 (g.next 7 30113 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b30497 : 30497 ∉ R := fun h => b13 (g.next 13 30497 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b30977 : 30977 ∉ R := fun h => b1721 (g.next 1721 30977 prime1721 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b32143 : 32143 ∉ R := fun h => (g.square 7 32143 prime7 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b32609 : 32609 ∉ R := fun h => b1087 (g.next 1087 32609 prime1087 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b32801 : 32801 ∉ R := fun h => b7 (g.next 7 32801 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b34913 : 34913 ∉ R := fun h => b11 (g.next 11 34913 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b37057 : 37057 ∉ R := fun h => b7 (g.next 7 37057 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b38113 : 38113 ∉ R := fun h => b17 (g.next 17 38113 prime17 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b38177 : 38177 ∉ R := fun h => b7 (g.next 7 38177 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b39233 : 39233 ∉ R := fun h => b13 (g.next 13 39233 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b40357 : 40357 ∉ R := fun h => b17 (g.next 17 40357 prime17 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b41729 : 41729 ∉ R := fun h => b13 (g.next 13 41729 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b43609 : 43609 ∉ R := fun h => (g.square 7 43609 prime7 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b43627 : 43627 ∉ R := fun h => b13 (g.next 13 43627 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b47521 : 47521 ∉ R := fun h => b23761 (g.next 23761 47521 prime23761 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b50849 : 50849 ∉ R := fun h => (g.square 5 50849 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b58049 : 58049 ∉ R := fun h => (g.square 5 58049 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b58913 : 58913 ∉ R := fun h => b1091 (g.next 1091 58913 prime1091 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b60353 : 60353 ∉ R := fun h => b7 (g.next 7 60353 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b64609 : 64609 ∉ R := fun h => b7 (g.next 7 64609 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b65729 : 65729 ∉ R := fun h => b7 (g.next 7 65729 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b69761 : 69761 ∉ R := fun h => b7 (g.next 7 69761 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b72673 : 72673 ∉ R := fun h => b7 (g.next 7 72673 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b75323 : 75323 ∉ R := fun h => b6277 (g.next 6277 75323 prime6277 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b79393 : 79393 ∉ R := fun h => b7 (g.next 7 79393 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b80449 : 80449 ∉ R := fun h => (g.square 5 80449 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b80513 : 80513 ∉ R := fun h => b7 (g.next 7 80513 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b80713 : 80713 ∉ R := fun h => b40357 (g.next 40357 80713 prime40357 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b87649 : 87649 ∉ R := fun h => (g.square 5 87649 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b102031 : 102031 ∉ R := fun h => b7 (g.next 7 102031 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b118529 : 118529 ∉ R := fun h => b439 (g.next 439 118529 prime439 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b122561 : 122561 ∉ R := fun h => b11 (g.next 11 122561 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b124097 : 124097 ∉ R := fun h => b13 (g.next 13 124097 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b129313 : 129313 ∉ R := fun h => b41 (g.next 41 129313 prime41 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b149249 : 149249 ∉ R := fun h => (g.square 5 149249 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b149377 : 149377 ∉ R := fun h => b3931 (g.next 3931 149377 prime3931 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b153089 : 153089 ∉ R := fun h => (by decide +kernel : ¬(153089+1).factorization 3 ≤ 6) (g.budget 153089 h)
  have b164449 : 164449 ∉ R := fun h => (g.square 5 164449 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b166081 : 166081 ∉ R := fun h => b7 (g.next 7 166081 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b203617 : 203617 ∉ R := fun h => b1669 (g.next 1669 203617 prime1669 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b211441 : 211441 ∉ R := fun h => b7 (g.next 7 211441 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b261761 : 261761 ∉ R := fun h => b43627 (g.next 43627 261761 prime43627 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b275393 : 275393 ∉ R := fun h => b7 (g.next 7 275393 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b279121 : 279121 ∉ R := fun h => b67 (g.next 67 279121 prime67 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b290497 : 290497 ∉ R := fun h => b13 (g.next 13 290497 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b422881 : 422881 ∉ R := fun h => b211441 (g.next 211441 422881 prime211441 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b426401 : 426401 ∉ R := fun h => b23689 (g.next 23689 426401 prime23689 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b446081 : 446081 ∉ R := fun h => b7 (g.next 7 446081 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b451937 : 451937 ∉ R := fun h => b75323 (g.next 75323 451937 prime75323 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b457057 : 457057 ∉ R := fun h => b7 (g.next 7 457057 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b558241 : 558241 ∉ R := fun h => b279121 (g.next 279121 558241 prime279121 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b643681 : 643681 ∉ R := fun h => b13 (g.next 13 643681 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b720961 : 720961 ∉ R := fun h => b11 (g.next 11 720961 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b730049 : 730049 ∉ R := fun h => (g.square 5 730049 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b744721 : 744721 ∉ R := fun h => b11 (g.next 11 744721 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b782209 : 782209 ∉ R := fun h => b11 (g.next 11 782209 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b784961 : 784961 ∉ R := fun h => b43609 (g.next 43609 784961 prime43609 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b828673 : 828673 ∉ R := fun h => b7 (g.next 7 828673 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b964289 : 964289 ∉ R := fun h => b32143 (g.next 32143 964289 prime32143 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1211489 : 1211489 ∉ R := fun h => b7 (g.next 7 1211489 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1261489 : 1261489 ∉ R := fun h => b101 (g.next 101 1261489 prime101 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1287329 : 1287329 ∉ R := fun h => b11 (g.next 11 1287329 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1452833 : 1452833 ∉ R := fun h => b80713 (g.next 80713 1452833 prime80713 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1489441 : 1489441 ∉ R := fun h => b744721 (g.next 744721 1489441 prime744721 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1599137 : 1599137 ∉ R := fun h => b1217 (g.next 1217 1599137 prime1217 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1615499 : 1615499 ∉ R := fun h => (g.square 5 1615499 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b1644001 : 1644001 ∉ R := fun h => b17 (g.next 17 1644001 prime17 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b1739233 : 1739233 ∉ R := fun h => b7 (g.next 7 1739233 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b2199521 : 2199521 ∉ R := fun h => b13 (g.next 13 2199521 prime13 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b2522977 : 2522977 ∉ R := fun h => b1261489 (g.next 1261489 2522977 prime1261489 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b2696699 : 2696699 ∉ R := fun h => (g.square 5 2696699 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b3013697 : 3013697 ∉ R := fun h => b43 (g.next 43 3013697 prime43 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b3060929 : 3060929 ∉ R := fun h => b102031 (g.next 102031 3060929 prime102031 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b3647393 : 3647393 ∉ R := fun h => b97 (g.next 97 3647393 prime97 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b3792673 : 3792673 ∉ R := fun h => b181 (g.next 181 3792673 prime181 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b3853249 : 3853249 ∉ R := fun h => (g.square 5 3853249 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b3968801 : 3968801 ∉ R := fun h => b2791 (g.next 2791 3968801 prime2791 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b5648449 : 5648449 ∉ R := fun h => (g.square 5 5648449 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b6925153 : 6925153 ∉ R := fun h => b17 (g.next 17 6925153 prime17 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b9692993 : 9692993 ∉ R := fun h => b1615499 (g.next 1615499 9692993 prime1615499 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b12486049 : 12486049 ∉ R := fun h => (g.square 5 12486049 prime5 (by decide) (by decide) (by decide) h) (by decide +kernel)
  have b13329889 : 13329889 ∉ R := fun h => b7 (g.next 7 13329889 prime7 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b13777601 : 13777601 ∉ R := fun h => b389 (g.next 389 13777601 prime389 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b14565217 : 14565217 ∉ R := fun h => b43 (g.next 43 14565217 prime43 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b16180193 : 16180193 ∉ R := fun h => b2696699 (g.next 2696699 16180193 prime2696699 (by decide) (by decide) (by decide) h (by decide +kernel))
  have b16451489 : 16451489 ∉ R := fun h => b11 (g.next 11 16451489 prime11 (by decide) (by decide) (by decide) h (by decide +kernel))
  have i3 : ¬ 3 ∣ a/8 := fun h => b97 (g.root 97 prime97 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i7 : ¬ 7 ∣ a/8 := fun h => b5153 (g.root 5153 prime5153 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i19 : ¬ 19 ∣ a/8 := fun h => b27361 (g.root 27361 prime27361 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i25 : ¬ 25 ∣ a/8 := fun h => b25601 (g.root 25601 prime25601 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i29 : ¬ 29 ∣ a/8 := fun h => b8353 (g.root 8353 prime8353 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i37 : ¬ 37 ∣ a/8 := fun h => b80513 (g.root 80513 prime80513 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i43 : ¬ 43 ∣ a/8 := fun h => b4129 (g.root 4129 prime4129 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i47 : ¬ 47 ∣ a/8 := fun h => b3853249 (g.root 3853249 prime3853249 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i55 : ¬ 55 ∣ a/8 := fun h => b47521 (g.root 47521 prime47521 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i67 : ¬ 67 ∣ a/8 := fun h => b4289 (g.root 4289 prime4289 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i89 : ¬ 89 ∣ a/8 := fun h => b290497 (g.root 290497 prime290497 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i97 : ¬ 97 ∣ a/8 := fun h => b782209 (g.root 782209 prime782209 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i101 : ¬ 101 ∣ a/8 := fun h => b203617 (g.root 203617 prime203617 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i103 : ¬ 103 ∣ a/8 := fun h => b19777 (g.root 19777 prime19777 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i107 : ¬ 107 ∣ a/8 := fun h => b1489441 (g.root 1489441 prime1489441 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i113 : ¬ 113 ∣ a/8 := fun h => b3617 (g.root 3617 prime3617 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i115 : ¬ 115 ∣ a/8 := fun h => b18401 (g.root 18401 prime18401 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i121 : ¬ 121 ∣ a/8 := fun h => b30977 (g.root 30977 prime30977 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i131 : ¬ 131 ∣ a/8 := fun h => b1211489 (g.root 1211489 prime1211489 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i163 : ¬ 163 ∣ a/8 := fun h => b41729 (g.root 41729 prime41729 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i169 : ¬ 169 ∣ a/8 := fun h => b3060929 (g.root 3060929 prime3060929 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i173 : ¬ 173 ∣ a/8 := fun h => b166081 (g.root 166081 prime166081 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i179 : ¬ 179 ∣ a/8 := fun h => b6925153 (g.root 6925153 prime6925153 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i187 : ¬ 187 ∣ a/8 := fun h => b11969 (g.root 11969 prime11969 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i191 : ¬ 191 ∣ a/8 := fun h => b6113 (g.root 6113 prime6113 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i193 : ¬ 193 ∣ a/8 := fun h => b37057 (g.root 37057 prime37057 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i205 : ¬ 205 ∣ a/8 := fun h => b32801 (g.root 32801 prime32801 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i223 : ¬ 223 ∣ a/8 := fun h => b784961 (g.root 784961 prime784961 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i227 : ¬ 227 ∣ a/8 := fun h => b50849 (g.root 50849 prime50849 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i233 : ¬ 233 ∣ a/8 := fun h => b7457 (g.root 7457 prime7457 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i239 : ¬ 239 ∣ a/8 := fun h => b7649 (g.root 7649 prime7649 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i253 : ¬ 253 ∣ a/8 := fun h => b16193 (g.root 16193 prime16193 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i263 : ¬ 263 ∣ a/8 := fun h => b58913 (g.root 58913 prime58913 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i277 : ¬ 277 ∣ a/8 := fun h => b124097 (g.root 124097 prime124097 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i295 : ¬ 295 ∣ a/8 := fun h => b2199521 (g.root 2199521 prime2199521 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i299 : ¬ 299 ∣ a/8 := fun h => b153089 (g.root 153089 prime153089 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i331 : ¬ 331 ∣ a/8 := fun h => b275393 (g.root 275393 prime275393 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i355 : ¬ 355 ∣ a/8 := fun h => b22721 (g.root 22721 prime22721 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i365 : ¬ 365 ∣ a/8 := fun h => b11681 (g.root 11681 prime11681 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i383 : ¬ 383 ∣ a/8 := fun h => b122561 (g.root 122561 prime122561 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i389 : ¬ 389 ∣ a/8 := fun h => b149377 (g.root 149377 prime149377 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i395 : ¬ 395 ∣ a/8 := fun h => b13777601 (g.root 13777601 prime13777601 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i397 : ¬ 397 ∣ a/8 := fun h => b38113 (g.root 38113 prime38113 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i409 : ¬ 409 ∣ a/8 := fun h => b261761 (g.root 261761 prime261761 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i419 : ¬ 419 ∣ a/8 := fun h => b80449 (g.root 80449 prime80449 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i443 : ¬ 443 ∣ a/8 := fun h => b14177 (g.root 14177 prime14177 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i449 : ¬ 449 ∣ a/8 := fun h => b129313 (g.root 129313 prime129313 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i451 : ¬ 451 ∣ a/8 := fun h => b3968801 (g.root 3968801 prime3968801 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i463 : ¬ 463 ∣ a/8 := fun h => b118529 (g.root 118529 prime118529 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i479 : ¬ 479 ∣ a/8 := fun h => b15329 (g.root 15329 prime15329 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i487 : ¬ 487 ∣ a/8 := fun h => b451937 (g.root 451937 prime451937 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i503 : ¬ 503 ∣ a/8 := fun h => b16097 (g.root 16097 prime16097 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i523 : ¬ 523 ∣ a/8 := fun h => b16451489 (g.root 16451489 prime16451489 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i529 : ¬ 529 ∣ a/8 := fun h => b457057 (g.root 457057 prime457057 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i533 : ¬ 533 ∣ a/8 := fun h => b426401 (g.root 426401 prime426401 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i545 : ¬ 545 ∣ a/8 := fun h => b69761 (g.root 69761 prime69761 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i547 : ¬ 547 ∣ a/8 := fun h => b1452833 (g.root 1452833 prime1452833 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i571 : ¬ 571 ∣ a/8 := fun h => b164449 (g.root 164449 prime164449 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i583 : ¬ 583 ∣ a/8 := fun h => b149249 (g.root 149249 prime149249 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i607 : ¬ 607 ∣ a/8 := fun h => b16180193 (g.root 16180193 prime16180193 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i613 : ¬ 613 ∣ a/8 := fun h => b39233 (g.root 39233 prime39233 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i641 : ¬ 641 ∣ a/8 := fun h => b2522977 (g.root 2522977 prime2522977 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i649 : ¬ 649 ∣ a/8 := fun h => b1599137 (g.root 1599137 prime1599137 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i671 : ¬ 671 ∣ a/8 := fun h => b1739233 (g.root 1739233 prime1739233 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i673 : ¬ 673 ∣ a/8 := fun h => b64609 (g.root 64609 prime64609 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i685 : ¬ 685 ∣ a/8 := fun h => b1644001 (g.root 1644001 prime1644001 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i697 : ¬ 697 ∣ a/8 := fun h => b446081 (g.root 446081 prime446081 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i701 : ¬ 701 ∣ a/8 := fun h => b22433 (g.root 22433 prime22433 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i745 : ¬ 745 ∣ a/8 := fun h => b643681 (g.root 643681 prime643681 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i751 : ¬ 751 ∣ a/8 := fun h => b720961 (g.root 720961 prime720961 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i757 : ¬ 757 ∣ a/8 := fun h => b72673 (g.root 72673 prime72673 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i793 : ¬ 793 ∣ a/8 := fun h => b964289 (g.root 964289 prime964289 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i821 : ¬ 821 ∣ a/8 := fun h => b1287329 (g.root 1287329 prime1287329 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i827 : ¬ 827 ∣ a/8 := fun h => b79393 (g.root 79393 prime79393 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i857 : ¬ 857 ∣ a/8 := fun h => b3647393 (g.root 3647393 prime3647393 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i877 : ¬ 877 ∣ a/8 := fun h => b14565217 (g.root 14565217 prime14565217 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i881 : ¬ 881 ∣ a/8 := fun h => b422881 (g.root 422881 prime422881 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i905 : ¬ 905 ∣ a/8 := fun h => b28961 (g.root 28961 prime28961 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i907 : ¬ 907 ∣ a/8 := fun h => b58049 (g.root 58049 prime58049 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i913 : ¬ 913 ∣ a/8 := fun h => b87649 (g.root 87649 prime87649 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i941 : ¬ 941 ∣ a/8 := fun h => b30113 (g.root 30113 prime30113 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i943 : ¬ 943 ∣ a/8 := fun h => b60353 (g.root 60353 prime60353 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i949 : ¬ 949 ∣ a/8 := fun h => b5648449 (g.root 5648449 prime5648449 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i953 : ¬ 953 ∣ a/8 := fun h => b30497 (g.root 30497 prime30497 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i961 : ¬ 961 ∣ a/8 := fun h => b3013697 (g.root 3013697 prime3013697 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i971 : ¬ 971 ∣ a/8 := fun h => b13329889 (g.root 13329889 prime13329889 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i1003 : ¬ 1003 ∣ a/8 := fun h => b9692993 (g.root 9692993 prime9692993 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i1013 : ¬ 1013 ∣ a/8 := fun h => b3792673 (g.root 3792673 prime3792673 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i1019 : ¬ 1019 ∣ a/8 := fun h => b32609 (g.root 32609 prime32609 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i1027 : ¬ 1027 ∣ a/8 := fun h => b65729 (g.root 65729 prime65729 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i1037 : ¬ 1037 ∣ a/8 := fun h => b730049 (g.root 730049 prime730049 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i1079 : ¬ 1079 ∣ a/8 := fun h => b828673 (g.root 828673 prime828673 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i1091 : ¬ 1091 ∣ a/8 := fun h => b34913 (g.root 34913 prime34913 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i1151 : ¬ 1151 ∣ a/8 := fun h => b12486049 (g.root 12486049 prime12486049 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i1163 : ¬ 1163 ∣ a/8 := fun h => b558241 (g.root 558241 prime558241 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  have i1193 : ¬ 1193 ∣ a/8 := fun h => b38177 (g.root 38177 prime38177 (by decide) (by decide) (by decide) (root_from_index residue h (by decide +kernel)))
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
end ElevenIndex

/- A Lucas certificate using binary exponents and residue arithmetic in ℕ. -/
namespace ElevenPratt

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end ElevenPratt

/- Verified Lucas certificates for the numerical primes in the low-index chains. -/
namespace ElevenLowPrimes
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
theorem p2 : Nat.Prime 2 := by norm_num
theorem p3 : Nat.Prime 3 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num
theorem p7 : Nat.Prime 7 := by norm_num
theorem p11 : Nat.Prime 11 := by norm_num
theorem p13 : Nat.Prime 13 := by norm_num
theorem p17 : Nat.Prime 17 := by norm_num
theorem p19 : Nat.Prime 19 := by norm_num
theorem p23 : Nat.Prime 23 := by norm_num
theorem p29 : Nat.Prime 29 := by norm_num
theorem p31 : Nat.Prime 31 := by norm_num
theorem p37 : Nat.Prime 37 := by norm_num
theorem p41 : Nat.Prime 41 := by norm_num
theorem p43 : Nat.Prime 43 := by norm_num
theorem p47 : Nat.Prime 47 := by norm_num
theorem p53 : Nat.Prime 53 := by norm_num
theorem p59 : Nat.Prime 59 := by norm_num
theorem p61 : Nat.Prime 61 := by norm_num
theorem p71 : Nat.Prime 71 := by norm_num
theorem p73 : Nat.Prime 73 := by norm_num
theorem p79 : Nat.Prime 79 := by norm_num
theorem p83 : Nat.Prime 83 := by norm_num
theorem p97 : Nat.Prime 97 := by norm_num
theorem p101 : Nat.Prime 101 := by norm_num
theorem p113 : Nat.Prime 113 := by norm_num
theorem p127 : Nat.Prime 127 := by norm_num
theorem p137 : Nat.Prime 137 := by norm_num
theorem p163 : Nat.Prime 163 := by norm_num
theorem p173 : Nat.Prime 173 := by norm_num
theorem p193 : Nat.Prime 193 := by norm_num
theorem p197 : Nat.Prime 197 := by norm_num
theorem p241 : Nat.Prime 241 := by norm_num
theorem p281 : Nat.Prime 281 := by norm_num
theorem p421 : Nat.Prime 421 := by norm_num
theorem p431 : Nat.Prime 431 := by norm_num
theorem p659 : Nat.Prime 659 := by norm_num
theorem p673 : Nat.Prime 673 := by norm_num
theorem p773 : Nat.Prime 773 := by norm_num
theorem p1049 : Nat.Prime 1049 := by norm_num
theorem p1129 : Nat.Prime 1129 := by norm_num
theorem p1783 : Nat.Prime 1783 := by norm_num
theorem p2437 : Nat.Prime 2437 := by norm_num
theorem p2711 : Nat.Prime 2711 := by norm_num
theorem p3109 : Nat.Prime 3109 := by norm_num
theorem p3373 : Nat.Prime 3373 := by norm_num
theorem p3919 : Nat.Prime 3919 := by norm_num
theorem p4177 : Nat.Prime 4177 := by norm_num
theorem p5527 : Nat.Prime 5527 := by norm_num
theorem p7151 : Nat.Prime 7151 := by norm_num
theorem p7321 : Nat.Prime 7321 := by norm_num
theorem p8929 : Nat.Prime 8929 := by norm_num
theorem p12437 : Nat.Prime 12437 := by
  let fs : List ℕ := [2,2,3109]
  refine ElevenPratt.certify (p:=12437) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=12437) (g:=2) (r:=1) 14 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3109 := by decide +kernel
    rcases discr q hq with rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=12437) (g:=2) (r:=12436) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3109,?_⟩
      rw [ElevenPratt.binary_pow (p:=12437) (g:=2) (r:=16) 3 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p14303 : Nat.Prime 14303 := by
  let fs : List ℕ := [2,7151]
  refine ElevenPratt.certify (p:=14303) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=14303) (g:=5) (r:=1) 14 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=7151 := by decide +kernel
    rcases discr q hq with rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=14303) (g:=5) (r:=14302) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7151,?_⟩
      rw [ElevenPratt.binary_pow (p:=14303) (g:=5) (r:=25) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p15809 : Nat.Prime 15809 := by
  let fs : List ℕ := [2,2,2,2,2,2,13,19]
  refine ElevenPratt.certify (p:=15809) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=15809) (g:=3) (r:=1) 14 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=13 ∨ q=19 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=15809) (g:=3) (r:=15808) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [ElevenPratt.binary_pow (p:=15809) (g:=3) (r:=5877) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p19,?_⟩
      rw [ElevenPratt.binary_pow (p:=15809) (g:=3) (r:=5893) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p19267 : Nat.Prime 19267 := by
  let fs : List ℕ := [2,3,13,13,19]
  refine ElevenPratt.certify (p:=19267) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=19267) (g:=3) (r:=1) 15 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=13 ∨ q=19 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=19267) (g:=3) (r:=19266) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=19267) (g:=3) (r:=7149) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [ElevenPratt.binary_pow (p:=19267) (g:=3) (r:=17399) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p19,?_⟩
      rw [ElevenPratt.binary_pow (p:=19267) (g:=3) (r:=11161) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p21397 : Nat.Prime 21397 := by
  let fs : List ℕ := [2,2,3,1783]
  refine ElevenPratt.certify (p:=21397) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=21397) (g:=2) (r:=1) 15 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=1783 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=21397) (g:=2) (r:=21396) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=21397) (g:=2) (r:=913) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p1783,?_⟩
      rw [ElevenPratt.binary_pow (p:=21397) (g:=2) (r:=4096) 4 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p28607 : Nat.Prime 28607 := by
  let fs : List ℕ := [2,14303]
  refine ElevenPratt.certify (p:=28607) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=28607) (g:=5) (r:=1) 15 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=14303 := by decide +kernel
    rcases discr q hq with rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=28607) (g:=5) (r:=28606) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p14303,?_⟩
      rw [ElevenPratt.binary_pow (p:=28607) (g:=5) (r:=25) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p41771 : Nat.Prime 41771 := by
  let fs : List ℕ := [2,5,4177]
  refine ElevenPratt.certify (p:=41771) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=41771) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=5 ∨ q=4177 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=41771) (g:=2) (r:=41770) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=41771) (g:=2) (r:=32796) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p4177,?_⟩
      rw [ElevenPratt.binary_pow (p:=41771) (g:=2) (r:=1024) 4 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p65537 : Nat.Prime 65537 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  refine ElevenPratt.certify (p:=65537) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=65537) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 := by decide +kernel
    rcases discr q hq with rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=65537) (g:=3) (r:=65536) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p69439 : Nat.Prime 69439 := by
  let fs : List ℕ := [2,3,71,163]
  refine ElevenPratt.certify (p:=69439) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=69439) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=71 ∨ q=163 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=69439) (g:=3) (r:=69438) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=69439) (g:=3) (r:=23058) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p71,?_⟩
      rw [ElevenPratt.binary_pow (p:=69439) (g:=3) (r:=43300) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p163,?_⟩
      rw [ElevenPratt.binary_pow (p:=69439) (g:=3) (r:=1967) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p70313 : Nat.Prime 70313 := by
  let fs : List ℕ := [2,2,2,11,17,47]
  refine ElevenPratt.certify (p:=70313) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=70313) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=11 ∨ q=17 ∨ q=47 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=70313) (g:=3) (r:=70312) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p11,?_⟩
      rw [ElevenPratt.binary_pow (p:=70313) (g:=3) (r:=38990) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [ElevenPratt.binary_pow (p:=70313) (g:=3) (r:=58471) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p47,?_⟩
      rw [ElevenPratt.binary_pow (p:=70313) (g:=3) (r:=40953) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p77069 : Nat.Prime 77069 := by
  let fs : List ℕ := [2,2,19267]
  refine ElevenPratt.certify (p:=77069) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=77069) (g:=2) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=19267 := by decide +kernel
    rcases discr q hq with rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=77069) (g:=2) (r:=77068) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p19267,?_⟩
      rw [ElevenPratt.binary_pow (p:=77069) (g:=2) (r:=16) 3 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p85819 : Nat.Prime 85819 := by
  let fs : List ℕ := [2,3,14303]
  refine ElevenPratt.certify (p:=85819) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=85819) (g:=2) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=14303 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=85819) (g:=2) (r:=85818) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=85819) (g:=2) (r:=49996) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p14303,?_⟩
      rw [ElevenPratt.binary_pow (p:=85819) (g:=2) (r:=64) 3 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p115903 : Nat.Prime 115903 := by
  let fs : List ℕ := [2,3,3,47,137]
  refine ElevenPratt.certify (p:=115903) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=115903) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=47 ∨ q=137 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=115903) (g:=3) (r:=115902) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=115903) (g:=3) (r:=89490) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p47,?_⟩
      rw [ElevenPratt.binary_pow (p:=115903) (g:=3) (r:=96343) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p137,?_⟩
      rw [ElevenPratt.binary_pow (p:=115903) (g:=3) (r:=26431) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p140627 : Nat.Prime 140627 := by
  let fs : List ℕ := [2,70313]
  refine ElevenPratt.certify (p:=140627) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=140627) (g:=2) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=70313 := by decide +kernel
    rcases discr q hq with rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=140627) (g:=2) (r:=140626) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p70313,?_⟩
      rw [ElevenPratt.binary_pow (p:=140627) (g:=2) (r:=4) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p214457 : Nat.Prime 214457 := by
  let fs : List ℕ := [2,2,2,11,2437]
  refine ElevenPratt.certify (p:=214457) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=214457) (g:=6) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=11 ∨ q=2437 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=214457) (g:=6) (r:=214456) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p11,?_⟩
      rw [ElevenPratt.binary_pow (p:=214457) (g:=6) (r:=26932) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p2437,?_⟩
      rw [ElevenPratt.binary_pow (p:=214457) (g:=6) (r:=213973) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p647617 : Nat.Prime 647617 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,3373]
  refine ElevenPratt.certify (p:=647617) (g:=15) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=647617) (g:=15) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=3373 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=647617) (g:=15) (r:=647616) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=647617) (g:=15) (r:=56349) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3373,?_⟩
      rw [ElevenPratt.binary_pow (p:=647617) (g:=15) (r:=330304) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p1071241 : Nat.Prime 1071241 := by
  let fs : List ℕ := [2,2,2,3,5,79,113]
  refine ElevenPratt.certify (p:=1071241) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=1071241) (g:=7) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=79 ∨ q=113 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=1071241) (g:=7) (r:=1071240) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=1071241) (g:=7) (r:=804616) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=1071241) (g:=7) (r:=421263) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p79,?_⟩
      rw [ElevenPratt.binary_pow (p:=1071241) (g:=7) (r:=762020) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p113,?_⟩
      rw [ElevenPratt.binary_pow (p:=1071241) (g:=7) (r:=208454) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p2054113 : Nat.Prime 2054113 := by
  let fs : List ℕ := [2,2,2,2,2,3,21397]
  refine ElevenPratt.certify (p:=2054113) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=2054113) (g:=5) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=21397 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=2054113) (g:=5) (r:=2054112) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=2054113) (g:=5) (r:=1318707) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p21397,?_⟩
      rw [ElevenPratt.binary_pow (p:=2054113) (g:=5) (r:=75657) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p2371351 : Nat.Prime 2371351 := by
  let fs : List ℕ := [2,3,5,5,15809]
  refine ElevenPratt.certify (p:=2371351) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=2371351) (g:=3) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=15809 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=2371351) (g:=3) (r:=2371350) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=2371351) (g:=3) (r:=1795040) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=2371351) (g:=3) (r:=2338105) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p15809,?_⟩
      rw [ElevenPratt.binary_pow (p:=2371351) (g:=3) (r:=488128) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p2690041 : Nat.Prime 2690041 := by
  let fs : List ℕ := [2,2,2,3,5,29,773]
  refine ElevenPratt.certify (p:=2690041) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=2690041) (g:=11) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=29 ∨ q=773 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=2690041) (g:=11) (r:=2690040) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=2690041) (g:=11) (r:=1739607) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=2690041) (g:=11) (r:=2007852) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p29,?_⟩
      rw [ElevenPratt.binary_pow (p:=2690041) (g:=11) (r:=2649016) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p773,?_⟩
      rw [ElevenPratt.binary_pow (p:=2690041) (g:=11) (r:=1374060) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p3299941 : Nat.Prime 3299941 := by
  let fs : List ℕ := [2,2,3,3,3,3,3,5,7,97]
  refine ElevenPratt.certify (p:=3299941) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=3299941) (g:=2) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=97 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=3299941) (g:=2) (r:=3299940) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=3299941) (g:=2) (r:=1317707) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=3299941) (g:=2) (r:=2291365) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [ElevenPratt.binary_pow (p:=3299941) (g:=2) (r:=2982730) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [ElevenPratt.binary_pow (p:=3299941) (g:=2) (r:=3203333) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p3308801 : Nat.Prime 3308801 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,5,5,11,47]
  refine ElevenPratt.certify (p:=3308801) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=3308801) (g:=3) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=5 ∨ q=11 ∨ q=47 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=3308801) (g:=3) (r:=3308800) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=3308801) (g:=3) (r:=3191796) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p11,?_⟩
      rw [ElevenPratt.binary_pow (p:=3308801) (g:=3) (r:=1826425) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p47,?_⟩
      rw [ElevenPratt.binary_pow (p:=3308801) (g:=3) (r:=1026814) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p20597041 : Nat.Prime 20597041 := by
  let fs : List ℕ := [2,2,2,2,3,3,5,28607]
  refine ElevenPratt.certify (p:=20597041) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=20597041) (g:=7) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=28607 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=20597041) (g:=7) (r:=20597040) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=20597041) (g:=7) (r:=4532667) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=20597041) (g:=7) (r:=15176391) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p28607,?_⟩
      rw [ElevenPratt.binary_pow (p:=20597041) (g:=7) (r:=17670784) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p22253377 : Nat.Prime 22253377 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,115903]
  refine ElevenPratt.certify (p:=22253377) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=22253377) (g:=5) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=115903 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=22253377) (g:=5) (r:=22253376) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=22253377) (g:=5) (r:=65535) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p115903,?_⟩
      rw [ElevenPratt.binary_pow (p:=22253377) (g:=5) (r:=5657811) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p24649357 : Nat.Prime 24649357 := by
  let fs : List ℕ := [2,2,3,2054113]
  refine ElevenPratt.certify (p:=24649357) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=24649357) (g:=2) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=2054113 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=24649357) (g:=2) (r:=24649356) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=24649357) (g:=2) (r:=17457575) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p2054113,?_⟩
      rw [ElevenPratt.binary_pow (p:=24649357) (g:=2) (r:=4096) 4 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p30237091 : Nat.Prime 30237091 := by
  let fs : List ℕ := [2,3,5,13,31,41,61]
  refine ElevenPratt.certify (p:=30237091) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=30237091) (g:=2) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=13 ∨ q=31 ∨ q=41 ∨ q=61 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=30237091) (g:=2) (r:=30237090) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=30237091) (g:=2) (r:=16078610) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=30237091) (g:=2) (r:=13825399) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [ElevenPratt.binary_pow (p:=30237091) (g:=2) (r:=8849624) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p31,?_⟩
      rw [ElevenPratt.binary_pow (p:=30237091) (g:=2) (r:=14019604) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p41,?_⟩
      rw [ElevenPratt.binary_pow (p:=30237091) (g:=2) (r:=3003114) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p61,?_⟩
      rw [ElevenPratt.binary_pow (p:=30237091) (g:=2) (r:=12806637) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p59593691 : Nat.Prime 59593691 := by
  let fs : List ℕ := [2,5,13,19,23,1049]
  refine ElevenPratt.certify (p:=59593691) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=59593691) (g:=2) (r:=1) 26 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=5 ∨ q=13 ∨ q=19 ∨ q=23 ∨ q=1049 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=59593691) (g:=2) (r:=59593690) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=59593691) (g:=2) (r:=49171830) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [ElevenPratt.binary_pow (p:=59593691) (g:=2) (r:=25248814) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p19,?_⟩
      rw [ElevenPratt.binary_pow (p:=59593691) (g:=2) (r:=28356725) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p23,?_⟩
      rw [ElevenPratt.binary_pow (p:=59593691) (g:=2) (r:=48240040) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p1049,?_⟩
      rw [ElevenPratt.binary_pow (p:=59593691) (g:=2) (r:=39607565) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p119782433 : Nat.Prime 119782433 := by
  let fs : List ℕ := [2,2,2,2,2,7,11,173,281]
  refine ElevenPratt.certify (p:=119782433) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=119782433) (g:=3) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=7 ∨ q=11 ∨ q=173 ∨ q=281 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=119782433) (g:=3) (r:=119782432) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [ElevenPratt.binary_pow (p:=119782433) (g:=3) (r:=56875368) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p11,?_⟩
      rw [ElevenPratt.binary_pow (p:=119782433) (g:=3) (r:=65536) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p173,?_⟩
      rw [ElevenPratt.binary_pow (p:=119782433) (g:=3) (r:=80376334) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p281,?_⟩
      rw [ElevenPratt.binary_pow (p:=119782433) (g:=3) (r:=62191364) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p212312431 : Nat.Prime 212312431 := by
  let fs : List ℕ := [2,3,3,5,11,214457]
  refine ElevenPratt.certify (p:=212312431) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=212312431) (g:=3) (r:=1) 28 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=11 ∨ q=214457 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=212312431) (g:=3) (r:=212312430) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=212312431) (g:=3) (r:=46745482) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=212312431) (g:=3) (r:=112203156) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p11,?_⟩
      rw [ElevenPratt.binary_pow (p:=212312431) (g:=3) (r:=190459739) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p214457,?_⟩
      rw [ElevenPratt.binary_pow (p:=212312431) (g:=3) (r:=111031079) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p231388057 : Nat.Prime 231388057 := by
  let fs : List ℕ := [2,2,2,3,3,3,1071241]
  refine ElevenPratt.certify (p:=231388057) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=231388057) (g:=5) (r:=1) 28 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=1071241 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=231388057) (g:=5) (r:=231388056) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=231388057) (g:=5) (r:=112171281) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p1071241,?_⟩
      rw [ElevenPratt.binary_pow (p:=231388057) (g:=5) (r:=57968207) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p2139127681 : Nat.Prime 2139127681 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,5,17,65537]
  refine ElevenPratt.certify (p:=2139127681) (g:=14) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=2139127681) (g:=14) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=17 ∨ q=65537 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=2139127681) (g:=14) (r:=2139127680) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=2139127681) (g:=14) (r:=1280083319) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=2139127681) (g:=14) (r:=1177214020) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [ElevenPratt.binary_pow (p:=2139127681) (g:=14) (r:=1566319278) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [ElevenPratt.binary_pow (p:=2139127681) (g:=14) (r:=574960972) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p4278255361 : Nat.Prime 4278255361 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,3,5,17,65537]
  refine ElevenPratt.certify (p:=4278255361) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=4278255361) (g:=23) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=17 ∨ q=65537 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=4278255361) (g:=23) (r:=4278255360) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=4278255361) (g:=23) (r:=265752886) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=4278255361) (g:=23) (r:=65536) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [ElevenPratt.binary_pow (p:=4278255361) (g:=23) (r:=2887654611) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [ElevenPratt.binary_pow (p:=4278255361) (g:=23) (r:=1936053211) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p43717618369 : Nat.Prime 43717618369 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,3,23,3299941]
  refine ElevenPratt.certify (p:=43717618369) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=43717618369) (g:=7) (r:=1) 36 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=23 ∨ q=3299941 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=43717618369) (g:=7) (r:=43717618368) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=43717618369) (g:=7) (r:=4841435582) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p23,?_⟩
      rw [ElevenPratt.binary_pow (p:=43717618369) (g:=7) (r:=21902536539) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3299941,?_⟩
      rw [ElevenPratt.binary_pow (p:=43717618369) (g:=7) (r:=21440435857) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p205719441953 : Nat.Prime 205719441953 := by
  let fs : List ℕ := [2,2,2,2,2,2711,2371351]
  refine ElevenPratt.certify (p:=205719441953) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=205719441953) (g:=3) (r:=1) 38 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=2711 ∨ q=2371351 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=205719441953) (g:=3) (r:=205719441952) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p2711,?_⟩
      rw [ElevenPratt.binary_pow (p:=205719441953) (g:=3) (r:=4273560570) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p2371351,?_⟩
      rw [ElevenPratt.binary_pow (p:=205719441953) (g:=3) (r:=10834566385) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p2368179743873 : Nat.Prime 2368179743873 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,17,61,2437,7321]
  refine ElevenPratt.certify (p:=2368179743873) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=2368179743873) (g:=3) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=17 ∨ q=61 ∨ q=2437 ∨ q=7321 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=2368179743873) (g:=3) (r:=2368179743872) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [ElevenPratt.binary_pow (p:=2368179743873) (g:=3) (r:=1193340574061) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p61,?_⟩
      rw [ElevenPratt.binary_pow (p:=2368179743873) (g:=3) (r:=785714625728) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p2437,?_⟩
      rw [ElevenPratt.binary_pow (p:=2368179743873) (g:=3) (r:=2248662558652) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7321,?_⟩
      rw [ElevenPratt.binary_pow (p:=2368179743873) (g:=3) (r:=694132211396) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p7070469846317 : Nat.Prime 7070469846317 := by
  let fs : List ℕ := [2,2,85819,20597041]
  refine ElevenPratt.certify (p:=7070469846317) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=7070469846317) (g:=2) (r:=1) 43 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=85819 ∨ q=20597041 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=7070469846317) (g:=2) (r:=7070469846316) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p85819,?_⟩
      rw [ElevenPratt.binary_pow (p:=7070469846317) (g:=2) (r:=2028086298341) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p20597041,?_⟩
      rw [ElevenPratt.binary_pow (p:=7070469846317) (g:=2) (r:=1261231781738) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p12239719573537 : Nat.Prime 12239719573537 := by
  let fs : List ℕ := [2,2,2,2,2,3,3,3,3,3,3,7,13,41,140627]
  refine ElevenPratt.certify (p:=12239719573537) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=12239719573537) (g:=5) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=7 ∨ q=13 ∨ q=41 ∨ q=140627 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=12239719573537) (g:=5) (r:=12239719573536) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=12239719573537) (g:=5) (r:=9858806733279) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [ElevenPratt.binary_pow (p:=12239719573537) (g:=5) (r:=5872900686124) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [ElevenPratt.binary_pow (p:=12239719573537) (g:=5) (r:=8823581046230) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p41,?_⟩
      rw [ElevenPratt.binary_pow (p:=12239719573537) (g:=5) (r:=6812326238690) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p140627,?_⟩
      rw [ElevenPratt.binary_pow (p:=12239719573537) (g:=5) (r:=4440558378602) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p195748758767437 : Nat.Prime 195748758767437 := by
  let fs : List ℕ := [2,2,3,7,30237091,77069]
  refine ElevenPratt.certify (p:=195748758767437) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=195748758767437) (g:=5) (r:=1) 48 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=7 ∨ q=30237091 ∨ q=77069 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=195748758767437) (g:=5) (r:=195748758767436) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=195748758767437) (g:=5) (r:=120526769730724) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [ElevenPratt.binary_pow (p:=195748758767437) (g:=5) (r:=2877082152497) 45 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p30237091,?_⟩
      rw [ElevenPratt.binary_pow (p:=195748758767437) (g:=5) (r:=31559865960517) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p77069,?_⟩
      rw [ElevenPratt.binary_pow (p:=195748758767437) (g:=5) (r:=115110631963050) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p4382485688481880477 : Nat.Prime 4382485688481880477 := by
  let fs : List ℕ := [2,2,3,7,7,7,47,97,3919,59593691]
  refine ElevenPratt.certify (p:=4382485688481880477) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=4382485688481880477) (g:=5) (r:=1) 62 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=7 ∨ q=47 ∨ q=97 ∨ q=3919 ∨ q=59593691 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=4382485688481880477) (g:=5) (r:=4382485688481880476) 61 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=4382485688481880477) (g:=5) (r:=3422165662953305734) 61 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [ElevenPratt.binary_pow (p:=4382485688481880477) (g:=5) (r:=4225191973113635244) 60 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p47,?_⟩
      rw [ElevenPratt.binary_pow (p:=4382485688481880477) (g:=5) (r:=4336032744025842514) 57 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [ElevenPratt.binary_pow (p:=4382485688481880477) (g:=5) (r:=3438854518538773461) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3919,?_⟩
      rw [ElevenPratt.binary_pow (p:=4382485688481880477) (g:=5) (r:=2150075225684356683) 50 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p59593691,?_⟩
      rw [ElevenPratt.binary_pow (p:=4382485688481880477) (g:=5) (r:=1771808721605507309) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p601209015715120237651 : Nat.Prime 601209015715120237651 := by
  let fs : List ℕ := [2,3,3,5,5,127,659,647617,24649357]
  refine ElevenPratt.certify (p:=601209015715120237651) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=601209015715120237651) (g:=3) (r:=1) 70 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=127 ∨ q=659 ∨ q=647617 ∨ q=24649357 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=601209015715120237651) (g:=3) (r:=601209015715120237650) 69 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=601209015715120237651) (g:=3) (r:=208699362360536816923) 68 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=601209015715120237651) (g:=3) (r:=183561958410759760693) 67 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p127,?_⟩
      rw [ElevenPratt.binary_pow (p:=601209015715120237651) (g:=3) (r:=162595443773878829286) 63 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p659,?_⟩
      rw [ElevenPratt.binary_pow (p:=601209015715120237651) (g:=3) (r:=437114442174256247714) 60 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p647617,?_⟩
      rw [ElevenPratt.binary_pow (p:=601209015715120237651) (g:=3) (r:=273199277502592778178) 50 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p24649357,?_⟩
      rw [ElevenPratt.binary_pow (p:=601209015715120237651) (g:=3) (r:=565437235595257785447) 45 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,5,59,41771,69439,231388057]
  refine ElevenPratt.certify (p:=25342605037666235678081) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=25342605037666235678081) (g:=3) (r:=1) 75 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=5 ∨ q=59 ∨ q=41771 ∨ q=69439 ∨ q=231388057 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=25342605037666235678081) (g:=3) (r:=25342605037666235678080) 74 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=25342605037666235678081) (g:=3) (r:=12045453840338671229439) 73 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p59,?_⟩
      rw [ElevenPratt.binary_pow (p:=25342605037666235678081) (g:=3) (r:=25342605036566724050305) 69 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p41771,?_⟩
      rw [ElevenPratt.binary_pow (p:=25342605037666235678081) (g:=3) (r:=6111894263212213026581) 60 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p69439,?_⟩
      rw [ElevenPratt.binary_pow (p:=25342605037666235678081) (g:=3) (r:=14472089964485463320930) 59 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p231388057,?_⟩
      rw [ElevenPratt.binary_pow (p:=25342605037666235678081) (g:=3) (r:=20984638124727778467482) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  let fs : List ℕ := [2,3,3,431,601209015715120237651]
  refine ElevenPratt.certify (p:=4664179543917902803696459) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=4664179543917902803696459) (g:=3) (r:=1) 82 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=431 ∨ q=601209015715120237651 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=4664179543917902803696459) (g:=3) (r:=4664179543917902803696458) 81 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=4664179543917902803696459) (g:=3) (r:=4431804530639861743533523) 81 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p431,?_⟩
      rw [ElevenPratt.binary_pow (p:=4664179543917902803696459) (g:=3) (r:=479195859839325613602789) 74 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p601209015715120237651,?_⟩
      rw [ElevenPratt.binary_pow (p:=4664179543917902803696459) (g:=3) (r:=2957475412287259385010462) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  let fs : List ℕ := [2,3,3,197,421,4382485688481880477]
  refine ElevenPratt.certify (p:=6542463879821190980177083) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=6542463879821190980177083) (g:=2) (r:=1) 83 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=197 ∨ q=421 ∨ q=4382485688481880477 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=6542463879821190980177083) (g:=2) (r:=6542463879821190980177082) 82 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=6542463879821190980177083) (g:=2) (r:=4880448871256950465659084) 81 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p197,?_⟩
      rw [ElevenPratt.binary_pow (p:=6542463879821190980177083) (g:=2) (r:=302695685126722405725548) 75 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p421,?_⟩
      rw [ElevenPratt.binary_pow (p:=6542463879821190980177083) (g:=2) (r:=4937820784476567778409414) 74 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p4382485688481880477,?_⟩
      rw [ElevenPratt.binary_pow (p:=6542463879821190980177083) (g:=2) (r:=1176302796529980036111856) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  let fs : List ℕ := [2,11,6542463879821190980177083]
  refine ElevenPratt.certify (p:=143934205356066201563895827) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=143934205356066201563895827) (g:=2) (r:=1) 87 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=11 ∨ q=6542463879821190980177083 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=143934205356066201563895827) (g:=2) (r:=143934205356066201563895826) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p11,?_⟩
      rw [ElevenPratt.binary_pow (p:=143934205356066201563895827) (g:=2) (r:=55979481405648323256157028) 84 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p6542463879821190980177083,?_⟩
      rw [ElevenPratt.binary_pow (p:=143934205356066201563895827) (g:=2) (r:=4194304) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  let fs : List ℕ := [2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine ElevenPratt.certify (p:=9864985215783886392970452961) (g:=22) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=1) 93 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9864985215783886392970452960) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=1370950800923509901867947876) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=2306205942038158337588354256) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=6694988963205026561048928318) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=189032893469805174127725152) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=534236587989126161303339127) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9465594342738468873431350388) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9596057805721895791066337269) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=8621503188500762433696094400) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=2426402769772901353903747413) 84 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=9630190872468189644976636103) 77 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [ElevenPratt.binary_pow (p:=9864985215783886392970452961) (g:=22) (r:=6963457736354780959136908660) 69 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine ElevenPratt.certify (p:=19729970431567772785940905921) (g:=22) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=1) 94 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=19729970431567772785940905920) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=9622386831297383732792173527) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=6913475373460510520722007056) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=14292593964574779767895659196) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=9431147359863237225918603695) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=15914327967838321037169770649) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=15619466099747315215999803101) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=17324429200036549644466141513) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=2285300649970218387238211418) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=15657842976115509111525984398) 85 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=18678769332342394453315266862) 78 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [ElevenPratt.binary_pow (p:=19729970431567772785940905921) (g:=22) (r:=5159055463131104032371628220) 70 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine ElevenPratt.certify (p:=39459940863135545571881811841) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=1) 95 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=39459940863135545571881811840) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=39217345858976652508074178636) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=20380168119287385906301143989) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=13380944174232866041095229720) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=24745956665057359303134273624) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=9184356594572997438725056611) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=4114705258024739740005425002) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=15666056825064694354548227679) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=14089849546075145621943352980) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=8813390274325502539643483010) 86 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=7728550258037527879866018562) 79 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [ElevenPratt.binary_pow (p:=39459940863135545571881811841) (g:=23) (r:=2059565084969888498130179539) 71 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,673,65537,22253377]
  refine ElevenPratt.certify (p:=78919881726271091143763623681) (g:=47) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=1) 96 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=17 ∨ q=97 ∨ q=193 ∨ q=241 ∨ q=673 ∨ q=65537 ∨ q=22253377 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=78919881726271091143763623680) 95 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=8214642464917845850339246354) 95 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=31854139748206241317368478197) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=21302793566101981363153694503) 94 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=78919881726271090044251995905) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=39535619060177055188489950195) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p97,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=51697113434694986693332778386) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p193,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=48743744806705915190953386915) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p241,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=76946074205182011108173878933) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p673,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=39595816621489989450750861552) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p65537,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=62084221376730397287934025095) 80 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22253377,?_⟩
      rw [ElevenPratt.binary_pow (p:=78919881726271091143763623681) (g:=47) (r:=28547152273361814519905640550) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  let fs : List ℕ := [2,2,2,2,31,12437,205719441953,195748758767437]
  refine ElevenPratt.certify (p:=248411481702484405280107514962673) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=248411481702484405280107514962673) (g:=3) (r:=1) 108 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=31 ∨ q=12437 ∨ q=205719441953 ∨ q=195748758767437 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=248411481702484405280107514962673) (g:=3) (r:=248411481702484405280107514962672) 107 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p31,?_⟩
      rw [ElevenPratt.binary_pow (p:=248411481702484405280107514962673) (g:=3) (r:=125685004432069299552140209654025) 103 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p12437,?_⟩
      rw [ElevenPratt.binary_pow (p:=248411481702484405280107514962673) (g:=3) (r:=158881411364395858723403588302510) 95 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p205719441953,?_⟩
      rw [ElevenPratt.binary_pow (p:=248411481702484405280107514962673) (g:=3) (r:=162039476355389342845931287456077) 71 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p195748758767437,?_⟩
      rw [ElevenPratt.binary_pow (p:=248411481702484405280107514962673) (g:=3) (r:=82746826219909353526367536393009) 61 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  let fs : List ℕ := [2,2,2,7,5527,7070469846317,4664179543917902803696459,143934205356066201563895827,248411481702484405280107514962673]
  refine ElevenPratt.certify (p:=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g:=3) (r:=1) 338 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=7 ∨ q=5527 ∨ q=7070469846317 ∨ q=4664179543917902803696459 ∨ q=143934205356066201563895827 ∨ q=248411481702484405280107514962673 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g:=3) (r:=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056) 337 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [ElevenPratt.binary_pow (p:=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g:=3) (r:=140977355635381835397746221731343857484087283135211025585397593427251209458595145795894684322793232872) 335 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5527,?_⟩
      rw [ElevenPratt.binary_pow (p:=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g:=3) (r:=156217408828383077101151340471870967962812174570108162280623433553004400374279231289146385738690899516) 325 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7070469846317,?_⟩
      rw [ElevenPratt.binary_pow (p:=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g:=3) (r:=228826689415993472713889302496673236495410271526416976457497352801052241061039660833777909411912755892) 295 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p4664179543917902803696459,?_⟩
      rw [ElevenPratt.binary_pow (p:=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g:=3) (r:=261372447142712292854085874862455917140419317201362705079677556281963646470909336259920953729318641857) 256 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p143934205356066201563895827,?_⟩
      rw [ElevenPratt.binary_pow (p:=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g:=3) (r:=327155927419138317860229558102077395597941553601250340724648146989712515951571429828964071957683402549) 251 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p248411481702484405280107514962673,?_⟩
      rw [ElevenPratt.binary_pow (p:=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g:=3) (r:=347044956744669673303292188724549952206217052067274530112408977000240487567117337354524693731428871039) 230 (by decide +kernel) (by decide +kernel)]
      decide +kernel
theorem p99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  let fs : List ℕ := [2,2,2,2,2,53,281,2690041,212312431,364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057]
  refine ElevenPratt.certify (p:=99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact ElevenPratt.binary_pow (p:=99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g:=3) (r:=1) 406 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have discr : ∀ q ∈ fs, q=2 ∨ q=53 ∨ q=281 ∨ q=2690041 ∨ q=212312431 ∨ q=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by decide +kernel
    rcases discr q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [ElevenPratt.binary_pow (p:=99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g:=3) (r:=99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272) 405 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p53,?_⟩
      rw [ElevenPratt.binary_pow (p:=99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g:=3) (r:=99335205800663868215396640964567095667094665346141013294320585758505340460812581777774958153936739433437969490165236300897) 400 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p281,?_⟩
      rw [ElevenPratt.binary_pow (p:=99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g:=3) (r:=41024497677428980007346070365059581404608568193818369653702192875299327800524295914584874792549269962158587088232957264000) 398 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p2690041,?_⟩
      rw [ElevenPratt.binary_pow (p:=99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g:=3) (r:=47969218666661893197763208890317879191471533406115370866494363609815182422786279022586902745140805255889661244336624126526) 384 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p212312431,?_⟩
      rw [ElevenPratt.binary_pow (p:=99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g:=3) (r:=59568893495052870361560861394391923156745323240376467478463480901176150461956800811044577400637497766380935345066760776405) 378 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057,?_⟩
      rw [ElevenPratt.binary_pow (p:=99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g:=3) (r:=73444681143067240831611707941278644735507798919102971178660511561445693866133963477445307299396776026426189301867371100388) 68 (by decide +kernel) (by decide +kernel)]
      decide +kernel
end ElevenLowPrimes

/-
# Low prime factors in the normalized 3¹¹ residual

The exclusions for the stronger originating problem had been recorded by
@nerotulip90, @huurou and @VanyaGlazunov. Here each index is independently
certified from the normalized balance and its banned primes. FactorDB
provided factorization hints. All primality, modular-power, factorization
and divisibility claims are checked in Lean.
-/
namespace ElevenIndex
open Finset ElevenLowPrimes

set_option maxRecDepth 8192
theorem unique_five_of_balance {a : ℕ} {R : Finset ℕ}
    (pr : ∀ p∈R, p.Prime ∧ p≠2)
    (bal : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p)) :
    ∀ p∈R, ∀ q∈R, 5 ∣ p+1 → 5 ∣ q+1 → p=q := by
  have k : ∀ c : ℕ, c.Prime → c∣3^6*257 → c∈({3,257}:Finset ℕ) := by
    intro c hc h
    rw [mem_insert,mem_singleton]
    rcases hc.dvd_mul.mp h with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h)
  obtain ⟨_,_,unique,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts pr k bal
  exact unique 5 (by decide) (by decide) (by decide)

private theorem exclude_5 {a : ℕ} {R : Finset ℕ} (g : Graph R a) (residue : a%16=8) : ¬5 ∣ a/8 := by
  intro hd
  have m4278255361 : 4278255361 ∈ R := g.root _ p4278255361 (by decide) (by decide) (by decide) (root_from_index residue hd (by decide +kernel))
  have m2139127681 : 2139127681 ∈ R := g.next _ _ p2139127681 (by decide) (by decide) (by decide) m4278255361 (by decide +kernel)
  have m101 : 101 ∈ R := g.next _ _ p101 (by decide) (by decide) (by decide) m2139127681 (by decide +kernel)
  have m17 : 17 ∈ R := g.next _ _ p17 (by decide) (by decide) (by decide) m101 (by decide +kernel)
  exact g.absent 17 (by decide) m17

private theorem exclude_11 {a : ℕ} {R : Finset ℕ} (g : Graph R a) (residue : a%16=8) : ¬11 ∣ a/8 := by
  intro hd
  have m119782433 : 119782433 ∈ R := g.root _ p119782433 (by decide) (by decide) (by decide) (root_from_index residue hd (by decide +kernel))
  have m43 : 43 ∈ R := g.next _ _ p43 (by decide) (by decide) (by decide) m119782433 (by decide +kernel)
  exact g.absent 43 (by decide) m43

private theorem exclude_13 {a : ℕ} {R : Finset ℕ} (g : Graph R a) (residue : a%16=8) : ¬13 ∣ a/8 := by
  intro hd
  have m78919881726271091143763623681 : 78919881726271091143763623681 ∈ R := g.root _ p78919881726271091143763623681 (by decide) (by decide) (by decide) (root_from_index residue hd (by decide +kernel))
  have m39459940863135545571881811841 : 39459940863135545571881811841 ∈ R := g.next _ _ p39459940863135545571881811841 (by decide) (by decide) (by decide) m78919881726271091143763623681 (by decide +kernel)
  have m19729970431567772785940905921 : 19729970431567772785940905921 ∈ R := g.next _ _ p19729970431567772785940905921 (by decide) (by decide) (by decide) m39459940863135545571881811841 (by decide +kernel)
  have m9864985215783886392970452961 : 9864985215783886392970452961 ∈ R := g.next _ _ p9864985215783886392970452961 (by decide) (by decide) (by decide) m19729970431567772785940905921 (by decide +kernel)
  have m11 : 11 ∈ R := g.next _ _ p11 (by decide) (by decide) (by decide) m9864985215783886392970452961 (by decide +kernel)
  exact g.absent 11 (by decide) m11

private theorem exclude_17 {a : ℕ} {R : Finset ℕ} (g : Graph R a) (residue : a%16=8) : ¬17 ∣ a/8 := by
  intro hd
  have m2368179743873 : 2368179743873 ∈ R := g.root _ p2368179743873 (by decide) (by decide) (by decide) (root_from_index residue hd (by decide +kernel))
  have m7 : 7 ∈ R := g.next _ _ p7 (by decide) (by decide) (by decide) m2368179743873 (by decide +kernel)
  exact g.absent 7 (by decide) m7

private theorem exclude_23 {a : ℕ} {R : Finset ℕ} (g : Graph R a) (residue : a%16=8) : ¬23 ∣ a/8 := by
  intro hd
  have m43717618369 : 43717618369 ∈ R := g.root _ p43717618369 (by decide) (by decide) (by decide) (root_from_index residue hd (by decide +kernel))
  have m17 : 17 ∈ R := g.next _ _ p17 (by decide) (by decide) (by decide) m43717618369 (by decide +kernel)
  exact g.absent 17 (by decide) m17

private theorem exclude_31 {a : ℕ} {R : Finset ℕ} (g : Graph R a) (u5 : ∀ p∈R, ∀ q∈R, 5 ∣ p+1 → 5 ∣ q+1 → p=q) (residue : a%16=8) : ¬31 ∣ a/8 := by
  intro hd
  have m8929 : 8929 ∈ R := g.root _ p8929 (by decide) (by decide) (by decide) (root_from_index residue hd (by decide +kernel))
  have m19 : 19 ∈ R := g.next _ _ p19 (by decide) (by decide) (by decide) m8929 (by decide +kernel)
  exact (by decide : 19≠8929) (u5 19 m19 8929 m8929 (by decide +kernel) (by decide +kernel))

private theorem exclude_41 {a : ℕ} {R : Finset ℕ} (g : Graph R a) (residue : a%16=8) : ¬41 ∣ a/8 := by
  intro hd
  have m12239719573537 : 12239719573537 ∈ R := g.root _ p12239719573537 (by decide) (by decide) (by decide) (root_from_index residue hd (by decide +kernel))
  have m83 : 83 ∈ R := g.next _ _ p83 (by decide) (by decide) (by decide) m12239719573537 (by decide +kernel)
  exact g.absent 83 (by decide) m83

private theorem exclude_47 {a : ℕ} {R : Finset ℕ} (g : Graph R a) (residue : a%16=8) : ¬47 ∣ a/8 := by
  intro hd
  have m3308801 : 3308801 ∈ R := g.root _ p3308801 (by decide) (by decide) (by decide) (root_from_index residue hd (by decide +kernel))
  have m7 : 7 ∈ R := g.next _ _ p7 (by decide) (by decide) (by decide) m3308801 (by decide +kernel)
  exact g.absent 7 (by decide) m7

private theorem exclude_53 {a : ℕ} {R : Finset ℕ} (g : Graph R a) (u5 : ∀ p∈R, ∀ q∈R, 5 ∣ p+1 → 5 ∣ q+1 → p=q) (residue : a%16=8) : ¬53 ∣ a/8 := by
  intro hd
  have m99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∈ R := g.root _ p99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by decide) (by decide) (by decide) (root_from_index residue hd (by decide +kernel))
  have m1129 : 1129 ∈ R := g.next _ _ p1129 (by decide) (by decide) (by decide) m99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by decide +kernel)
  have m113 : 113 ∈ R := g.next _ _ p113 (by decide) (by decide) (by decide) m1129 (by decide +kernel)
  have m19 : 19 ∈ R := g.next _ _ p19 (by decide) (by decide) (by decide) m113 (by decide +kernel)
  exact (by decide : 19≠1129) (u5 19 m19 1129 m1129 (by decide +kernel) (by decide +kernel))

private theorem exclude_59 {a : ℕ} {R : Finset ℕ} (g : Graph R a) (u5 : ∀ p∈R, ∀ q∈R, 5 ∣ p+1 → 5 ∣ q+1 → p=q) (residue : a%16=8) : ¬59 ∣ a/8 := by
  intro hd
  have m25342605037666235678081 : 25342605037666235678081 ∈ R := g.root _ p25342605037666235678081 (by decide) (by decide) (by decide) (root_from_index residue hd (by decide +kernel))
  have m73 : 73 ∈ R := g.next _ _ p73 (by decide) (by decide) (by decide) m25342605037666235678081 (by decide +kernel)
  have m37 : 37 ∈ R := g.next _ _ p37 (by decide) (by decide) (by decide) m73 (by decide +kernel)
  have m19 : 19 ∈ R := g.next _ _ p19 (by decide) (by decide) (by decide) m37 (by decide +kernel)
  have m29 : 29 ∈ R := g.next _ _ p29 (by decide) (by decide) (by decide) m25342605037666235678081 (by decide +kernel)
  exact (by decide : 19≠29) (u5 19 m19 29 m29 (by decide +kernel) (by decide +kernel))

theorem low_indices {a : ℕ} {R : Finset ℕ} (g : Graph R a) (u5 : ∀ p∈R, ∀ q∈R, 5 ∣ p+1 → 5 ∣ q+1 → p=q) (residue : a%16=8) :
    ∀ d ∈ ([5,11,13,17,23,31,41,47,53,59] : List ℕ), ¬ d ∣ a/8 := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude_5 g residue
  · exact exclude_11 g residue
  · exact exclude_13 g residue
  · exact exclude_17 g residue
  · exact exclude_23 g residue
  · exact exclude_31 g u5 residue
  · exact exclude_41 g residue
  · exact exclude_47 g residue
  · exact exclude_53 g u5 residue
  · exact exclude_59 g u5 residue

theorem low_indices_of_balance {a : ℕ} {R : Finset ℕ}
    (pr : ∀ q∈R, q.Prime ∧ q≠2 ∧ q∉excluded)
    (bal : (2^a+1)*2^18*(∏ q∈R,(q+1))=2^(a+1)*(3^6*257)*(∏ q∈R,q))
    (six : (∑ q∈R,(q+1).factorization 3) ≤ 6) (residue : a%16=8) :
    ∀ d ∈ ([5,11,13,17,23,31,41,47,53,59] : List ℕ), ¬d∣a/8 :=
  low_indices (graph_of_balance pr bal six)
    (unique_five_of_balance (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) bal) residue

end ElevenIndex

/-
# Seven large seed factors for the 3^11 branch of Erdős 1052

In the normalized balance of PR #41536, write a = 8t with t odd. None of
61, 71, 73, 79, 83, 109 and 127 divides t. Each r forces the displayed
prime q | 2^(8r)+1. In each chain after q, the next prime divides the
previous prime plus one. The last prime is excluded from the residual support.

* 61: 1035817877926014488587133818491976759389034764353,
  172636312987669081431188969748662793231505794059, 11.
* 71: 14254355329, 17.
* 73: 32871186029052837857, 7.
* 79: 286297736737, 13, 7.
* 83: 3508428556083287152033, 12062621, 11.
* 109: 17547835073985096343806660481, 11.
* 127: 131101681409, 7.

FactorDB entries for the Cunningham numbers supplied candidate factors; divisibility
and all primalities are independently kernel-verified below. The recursive
proofs use Mathlib's Lucas criterion, complete factorizations of q−1 and
square-and-multiply in natural residues. Prepared by RGerhardt-Pressmind
and Codex. The graph interface is the team's normalized-balance module Rules.
-/


namespace SeedIndices257
/-- Square-and-multiply on natural residues, with explicit bit-length fuel. -/
def residue (n b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | k+1, e => if e=0 then 1 % n else
    let v := residue n b k (e/2)
    if e%2=0 then v*v%n else v*v*b%n

private theorem residue_spec (n b k e : ℕ) (bound : e<2^k) :
    (residue n b k e : ZMod n) = (b : ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    have h : e=0 := by simpa using bound
    simp [residue,h,ZMod.natCast_mod]
  | succ k ih =>
    by_cases ez : e=0
    · simp [residue,ez,ZMod.natCast_mod]
    have small : e/2 < 2^k := by rw [pow_succ] at bound; omega
    have piece := ih (e/2) small
    by_cases even : e%2=0
    · have eqn : e = e/2+e/2 := by omega
      simp only [residue,if_neg ez,if_pos even,ZMod.natCast_mod,Nat.cast_mul,piece]
      conv_rhs => rw [eqn, pow_add]
    · have eqn : e = e/2+e/2+1 := by omega
      simp only [residue,if_neg ez,if_neg even,ZMod.natCast_mod,Nat.cast_mul,piece]
      conv_rhs => rw [eqn, pow_succ,pow_add]

abbrev PrimePower := {q : ℕ // q.Prime} × ℕ

def factorProduct (rows : List PrimePower) : ℕ :=
  (rows.map fun row => row.1.val^row.2).prod

private theorem mem_support {r : ℕ} (rp : r.Prime) (rows : List PrimePower)
    (hd : r ∣ factorProduct rows) : ∃ s ∈ rows, r=s.1.val := by
  induction rows with
  | nil => exact False.elim (rp.not_dvd_one hd)
  | cons x xs ih =>
    change r ∣ x.1.val^x.2 * factorProduct xs at hd
    rcases rp.dvd_mul.mp hd with h|h
    · exact ⟨x,List.mem_cons_self,(Nat.prime_dvd_prime_iff_eq rp x.1.property).mp (rp.dvd_of_dvd_pow h)⟩
    · obtain ⟨s,mem,eqn⟩ := ih h
      exact ⟨s,List.mem_cons_of_mem x mem,eqn⟩

/-- Lucas certificates over the complete factorization of n−1. -/
theorem verified_prime (n b : ℕ) (rows : List PrimePower) (limit : n ≤ 2^192)
    (hprod : factorProduct rows=n-1)
    (hfull : (residue n b 192 (n-1) : ZMod n)=1)
    (hpart : ∀ s ∈ rows, (residue n b 192 ((n-1)/s.1.val) : ZMod n)≠1) : n.Prime := by
  have m : n-1 < 2^192 := by omega
  apply lucas_primality n b
  · simpa only [residue_spec n b 192 (n-1) m] using hfull
  · intro q qp qd
    obtain ⟨s,sm,qs⟩ := mem_support qp rows (hprod ▸ qd)
    have le := Nat.div_le_self (n-1) s.1.val
    have part := hpart s sm
    rw [residue_spec n b 192 _ (le.trans_lt m)] at part
    exact qs ▸ part

end SeedIndices257

namespace SeedIndices257
set_option maxRecDepth 8192

private theorem cert2 : Nat.Prime 2 := by norm_num1
private theorem cert3 : Nat.Prime 3 := by norm_num1
private theorem cert5 : Nat.Prime 5 := by norm_num1
private theorem cert7 : Nat.Prime 7 := by norm_num1
private theorem cert11 : Nat.Prime 11 := by norm_num1
private theorem cert13 : Nat.Prime 13 := by norm_num1
private theorem cert17 : Nat.Prime 17 := by norm_num1
private theorem cert19 : Nat.Prime 19 := by norm_num1
private theorem cert23 : Nat.Prime 23 := by norm_num1
private theorem cert29 : Nat.Prime 29 := by norm_num1
private theorem cert37 : Nat.Prime 37 := by norm_num1
private theorem cert43 : Nat.Prime 43 := by norm_num1
private theorem cert59 : Nat.Prime 59 := by norm_num1
private theorem cert61 : Nat.Prime 61 := by norm_num1
private theorem cert71 : Nat.Prime 71 := by norm_num1
private theorem cert73 : Nat.Prime 73 := by norm_num1
private theorem cert79 : Nat.Prime 79 := by norm_num1
private theorem cert83 : Nat.Prime 83 := by norm_num1
private theorem cert97 : Nat.Prime 97 := by norm_num1
private theorem cert103 : Nat.Prime 103 := by norm_num1
private theorem cert107 : Nat.Prime 107 := by norm_num1
private theorem cert109 : Nat.Prime 109 := by norm_num1
private theorem cert113 : Nat.Prime 113 := by norm_num1
private theorem cert127 : Nat.Prime 127 := by norm_num1
private theorem cert131 : Nat.Prime 131 := by norm_num1
private theorem cert137 : Nat.Prime 137 := by norm_num1
private theorem cert149 : Nat.Prime 149 := by norm_num1
private theorem cert151 : Nat.Prime 151 := by norm_num1
private theorem cert163 : Nat.Prime 163 := by norm_num1
private theorem cert179 : Nat.Prime 179 := by norm_num1
private theorem cert181 : Nat.Prime 181 := by norm_num1
private theorem cert193 : Nat.Prime 193 := by norm_num1
private theorem cert239 : Nat.Prime 239 := by norm_num1
private theorem cert347 : Nat.Prime 347 := by norm_num1
private theorem cert379 : Nat.Prime 379 := by norm_num1
private theorem cert421 : Nat.Prime 421 := by norm_num1
private theorem cert503 : Nat.Prime 503 := by norm_num1
private theorem cert571 : Nat.Prime 571 := by norm_num1
private theorem cert757 : Nat.Prime 757 := by norm_num1
private theorem cert881 : Nat.Prime 881 := by norm_num1
private theorem cert887 : Nat.Prime 887 := by norm_num1
private theorem cert1009 : Nat.Prime 1009 := by norm_num1
private theorem cert1051 : Nat.Prime 1051 := by norm_num1
private theorem cert1117 : Nat.Prime 1117 := by norm_num1
private theorem cert1187 : Nat.Prime 1187 := by norm_num1
private theorem cert1289 : Nat.Prime 1289 := by norm_num1
private theorem cert1381 : Nat.Prime 1381 := by norm_num1
private theorem cert1567 : Nat.Prime 1567 := by norm_num1

theorem cert2687 : Nat.Prime 2687 :=
  verified_prime 2687 5 [(⟨2, cert2⟩, 1), (⟨17, cert17⟩, 1), (⟨79, cert79⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert2741 : Nat.Prime 2741 :=
  verified_prime 2741 2 [(⟨2, cert2⟩, 2), (⟨5, cert5⟩, 1), (⟨137, cert137⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert3581 : Nat.Prime 3581 :=
  verified_prime 3581 2 [(⟨2, cert2⟩, 2), (⟨5, cert5⟩, 1), (⟨179, cert179⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert5081 : Nat.Prime 5081 :=
  verified_prime 5081 3 [(⟨2, cert2⟩, 3), (⟨5, cert5⟩, 1), (⟨127, cert127⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert5483 : Nat.Prime 5483 :=
  verified_prime 5483 2 [(⟨2, cert2⟩, 1), (⟨2741, cert2741⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert5791 : Nat.Prime 5791 :=
  verified_prime 5791 6 [(⟨2, cert2⟩, 1), (⟨3, cert3⟩, 1), (⟨5, cert5⟩, 1), (⟨193, cert193⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert7043 : Nat.Prime 7043 :=
  verified_prime 7043 2 [(⟨2, cert2⟩, 1), (⟨7, cert7⟩, 1), (⟨503, cert503⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert10163 : Nat.Prime 10163 :=
  verified_prime 10163 2 [(⟨2, cert2⟩, 1), (⟨5081, cert5081⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert10313 : Nat.Prime 10313 :=
  verified_prime 10313 3 [(⟨2, cert2⟩, 3), (⟨1289, cert1289⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert11171 : Nat.Prime 11171 :=
  verified_prime 11171 2 [(⟨2, cert2⟩, 1), (⟨5, cert5⟩, 1), (⟨1117, cert1117⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert11369 : Nat.Prime 11369 :=
  verified_prime 11369 3 [(⟨2, cert2⟩, 3), (⟨7, cert7⟩, 2), (⟨29, cert29⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert20327 : Nat.Prime 20327 :=
  verified_prime 20327 5 [(⟨2, cert2⟩, 1), (⟨10163, cert10163⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert20627 : Nat.Prime 20627 :=
  verified_prime 20627 2 [(⟨2, cert2⟩, 1), (⟨10313, cert10313⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert22739 : Nat.Prime 22739 :=
  verified_prime 22739 2 [(⟨2, cert2⟩, 1), (⟨11369, cert11369⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert40879 : Nat.Prime 40879 :=
  verified_prime 40879 6 [(⟨2, cert2⟩, 1), (⟨3, cert3⟩, 3), (⟨757, cert757⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert43441 : Nat.Prime 43441 :=
  verified_prime 43441 11 [(⟨2, cert2⟩, 4), (⟨3, cert3⟩, 1), (⟨5, cert5⟩, 1), (⟨181, cert181⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert66701 : Nat.Prime 66701 :=
  verified_prime 66701 3 [(⟨2, cert2⟩, 2), (⟨5, cert5⟩, 2), (⟨23, cert23⟩, 1), (⟨29, cert29⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert80833 : Nat.Prime 80833 :=
  verified_prime 80833 5 [(⟨2, cert2⟩, 6), (⟨3, cert3⟩, 1), (⟨421, cert421⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert92657 : Nat.Prime 92657 :=
  verified_prime 92657 3 [(⟨2, cert2⟩, 4), (⟨5791, cert5791⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert209333 : Nat.Prime 209333 :=
  verified_prime 209333 2 [(⟨2, cert2⟩, 2), (⟨59, cert59⟩, 1), (⟨887, cert887⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert356299 : Nat.Prime 356299 :=
  verified_prime 356299 2 [(⟨2, cert2⟩, 1), (⟨3, cert3⟩, 1), (⟨43, cert43⟩, 1), (⟨1381, cert1381⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert522827 : Nat.Prime 522827 :=
  verified_prime 522827 2 [(⟨2, cert2⟩, 1), (⟨73, cert73⟩, 1), (⟨3581, cert3581⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert603131 : Nat.Prime 603131 :=
  verified_prime 603131 2 [(⟨2, cert2⟩, 1), (⟨5, cert5⟩, 1), (⟨11, cert11⟩, 1), (⟨5483, cert5483⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert1742677 : Nat.Prime 1742677 :=
  verified_prime 1742677 2 [(⟨2, cert2⟩, 2), (⟨3, cert3⟩, 1), (⟨13, cert13⟩, 1), (⟨11171, cert11171⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert2607359 : Nat.Prime 2607359 :=
  verified_prime 2607359 29 [(⟨2, cert2⟩, 1), (⟨13, cert13⟩, 1), (⟨17, cert17⟩, 2), (⟨347, cert347⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert2643581 : Nat.Prime 2643581 :=
  verified_prime 2643581 2 [(⟨2, cert2⟩, 2), (⟨5, cert5⟩, 1), (⟨131, cert131⟩, 1), (⟨1009, cert1009⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert4032409 : Nat.Prime 4032409 :=
  verified_prime 4032409 7 [(⟨2, cert2⟩, 3), (⟨3, cert3⟩, 1), (⟨19, cert19⟩, 1), (⟨37, cert37⟩, 1), (⟨239, cert239⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert4443181 : Nat.Prime 4443181 :=
  verified_prime 4443181 10 [(⟨2, cert2⟩, 2), (⟨3, cert3⟩, 1), (⟨5, cert5⟩, 1), (⟨7, cert7⟩, 1), (⟨71, cert71⟩, 1), (⟨149, cert149⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert10272247 : Nat.Prime 10272247 :=
  verified_prime 10272247 3 [(⟨2, cert2⟩, 1), (⟨3, cert3⟩, 1), (⟨83, cert83⟩, 1), (⟨20627, cert20627⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert11795239 : Nat.Prime 11795239 :=
  verified_prime 11795239 6 [(⟨2, cert2⟩, 1), (⟨3, cert3⟩, 2), (⟨7, cert7⟩, 1), (⟨13, cert13⟩, 1), (⟨19, cert19⟩, 1), (⟨379, cert379⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert12062621 : Nat.Prime 12062621 :=
  verified_prime 12062621 2 [(⟨2, cert2⟩, 2), (⟨5, cert5⟩, 1), (⟨603131, cert603131⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert15751691 : Nat.Prime 15751691 :=
  verified_prime 15751691 2 [(⟨2, cert2⟩, 1), (⟨5, cert5⟩, 1), (⟨17, cert17⟩, 1), (⟨92657, cert92657⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert31722973 : Nat.Prime 31722973 :=
  verified_prime 31722973 5 [(⟨2, cert2⟩, 2), (⟨3, cert3⟩, 1), (⟨2643581, cert2643581⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert41088989 : Nat.Prime 41088989 :=
  verified_prime 41088989 2 [(⟨2, cert2⟩, 2), (⟨10272247, cert10272247⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert14254355329 : Nat.Prime 14254355329 :=
  verified_prime 14254355329 13 [(⟨2, cert2⟩, 7), (⟨3, cert3⟩, 1), (⟨71, cert71⟩, 1), (⟨522827, cert522827⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert23913791599 : Nat.Prime 23913791599 :=
  verified_prime 23913791599 3 [(⟨2, cert2⟩, 1), (⟨3, cert3⟩, 1), (⟨97, cert97⟩, 1), (⟨41088989, cert41088989⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert30003977429 : Nat.Prime 30003977429 :=
  verified_prime 30003977429 2 [(⟨2, cert2⟩, 2), (⟨107, cert107⟩, 1), (⟨1051, cert1051⟩, 1), (⟨66701, cert66701⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert33137243899 : Nat.Prime 33137243899 :=
  verified_prime 33137243899 2 [(⟨2, cert2⟩, 1), (⟨3, cert3⟩, 1), (⟨11, cert11⟩, 1), (⟨113, cert113⟩, 1), (⟨4443181, cert4443181⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert131101681409 : Nat.Prime 131101681409 :=
  verified_prime 131101681409 3 [(⟨2, cert2⟩, 8), (⟨127, cert127⟩, 1), (⟨4032409, cert4032409⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert132025508897 : Nat.Prime 132025508897 :=
  verified_prime 132025508897 3 [(⟨2, cert2⟩, 5), (⟨43, cert43⟩, 1), (⟨1187, cert1187⟩, 1), (⟨80833, cert80833⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert286297736737 : Nat.Prime 286297736737 :=
  verified_prime 286297736737 7 [(⟨2, cert2⟩, 5), (⟨3, cert3⟩, 1), (⟨11, cert11⟩, 1), (⟨79, cert79⟩, 2), (⟨43441, cert43441⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert29039512946627 : Nat.Prime 29039512946627 :=
  verified_prime 29039512946627 2 [(⟨2, cert2⟩, 1), (⟨7, cert7⟩, 1), (⟨13, cert13⟩, 2), (⟨7043, cert7043⟩, 1), (⟨1742677, cert1742677⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert39654649898881 : Nat.Prime 39654649898881 :=
  verified_prime 39654649898881 11 [(⟨2, cert2⟩, 7), (⟨3, cert3⟩, 1), (⟨5, cert5⟩, 1), (⟨17, cert17⟩, 1), (⟨103, cert103⟩, 1), (⟨11795239, cert11795239⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert32871186029052837857 : Nat.Prime 32871186029052837857 :=
  verified_prime 32871186029052837857 3 [(⟨2, cert2⟩, 5), (⟨13, cert13⟩, 1), (⟨73, cert73⟩, 1), (⟨163, cert163⟩, 1), (⟨209333, cert209333⟩, 1), (⟨31722973, cert31722973⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert3508428556083287152033 : Nat.Prime 3508428556083287152033 :=
  verified_prime 3508428556083287152033 5 [(⟨2, cert2⟩, 5), (⟨3, cert3⟩, 1), (⟨71, cert71⟩, 1), (⟨83, cert83⟩, 1), (⟨151, cert151⟩, 1), (⟨2607359, cert2607359⟩, 1), (⟨15751691, cert15751691⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert34905874893880942231853 : Nat.Prime 34905874893880942231853 :=
  verified_prime 34905874893880942231853 2 [(⟨2, cert2⟩, 2), (⟨11, cert11⟩, 1), (⟨13, cert13⟩, 1), (⟨20327, cert20327⟩, 1), (⟨22739, cert22739⟩, 1), (⟨132025508897, cert132025508897⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert406910649418155548474076559 : Nat.Prime 406910649418155548474076559 :=
  verified_prime 406910649418155548474076559 3 [(⟨2, cert2⟩, 1), (⟨3, cert3⟩, 2), (⟨19, cert19⟩, 1), (⟨30003977429, cert30003977429⟩, 1), (⟨39654649898881, cert39654649898881⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 :=
  verified_prime 17547835073985096343806660481 11 [(⟨2, cert2⟩, 7), (⟨3, cert3⟩, 2), (⟨5, cert5⟩, 1), (⟨109, cert109⟩, 1), (⟨881, cert881⟩, 1), (⟨2687, cert2687⟩, 1), (⟨356299, cert356299⟩, 1), (⟨33137243899, cert33137243899⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 :=
  verified_prime 981624360245576690649742817048370330199387 2 [(⟨2, cert2⟩, 1), (⟨3, cert3⟩, 1), (⟨103, cert103⟩, 1), (⟨1567, cert1567⟩, 1), (⟨29039512946627, cert29039512946627⟩, 1), (⟨34905874893880942231853, cert34905874893880942231853⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 :=
  verified_prime 151170151477818810360060393825449030850705599 11 [(⟨2, cert2⟩, 1), (⟨7, cert7⟩, 1), (⟨11, cert11⟩, 1), (⟨981624360245576690649742817048370330199387, cert981624360245576690649742817048370330199387⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 :=
  verified_prime 172636312987669081431188969748662793231505794059 2 [(⟨2, cert2⟩, 1), (⟨571, cert571⟩, 1), (⟨151170151477818810360060393825449030850705599, cert151170151477818810360060393825449030850705599⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cert1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 :=
  verified_prime 1035817877926014488587133818491976759389034764353 3 [(⟨2, cert2⟩, 6), (⟨23, cert23⟩, 1), (⟨29, cert29⟩, 1), (⟨61, cert61⟩, 1), (⟨40879, cert40879⟩, 1), (⟨23913791599, cert23913791599⟩, 1), (⟨406910649418155548474076559, cert406910649418155548474076559⟩, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SeedIndices257

namespace SeedIndices257
open Finset
set_option maxRecDepth 8192

theorem exclusions_from_rules {a t : ℕ} {R : Finset ℕ} (form : a=8*t) (odd : Odd t)
    (support : ∀ p : ℕ, p.Prime → p≠2 → p≠3 → p≠257 → p∣2^a+1 → p∈R)
    (next : ∀ c q : ℕ, c.Prime → c≠2 → c≠3 → c≠257 → q∈R → c∣q+1 → c∈R)
    (absent : ∀ p∈insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ), p ∉ R) :
    ∀ r∈({61,71,73,79,83,109,127}:Finset ℕ), ¬r ∣ t := by
  have source (r p : ℕ) (pp : p.Prime) (n2 : p≠2) (n3 : p≠3) (nz : p≠257)
      (f : p ∣ 2^(8*r)+1) (rt : r ∣ t) : p ∈ R := by
    obtain ⟨k,ht⟩ := rt
    have ko : Odd k := (Nat.odd_mul.mp (ht ▸ odd)).2
    have sd : 2^(8*r)+1 ∣ 2^a+1 := by
      rw [form,ht,← Nat.mul_assoc,pow_mul (2:ℕ) (8*r) k]
      simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^(8*r)) 1
    exact support p pp n2 n3 nz (f.trans sd)
  have step (x p : ℕ) (hx : x∈R) (pp : p.Prime) (n2 : p≠2) (n3 : p≠3) (nz : p≠257)
      (dv : p ∣ x+1) : p∈R :=
    next p x pp n2 n3 nz hx dv
  have forbidden (p : ℕ) (m : p ∈ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
      (h : p ∈ R) : False := absent p m h
  intro r hr dvd
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have a0 := source 61 1035817877926014488587133818491976759389034764353 cert1035817877926014488587133818491976759389034764353 (by decide) (by decide) (by decide) (by decide +kernel) dvd
    have a1 := step 1035817877926014488587133818491976759389034764353 172636312987669081431188969748662793231505794059 a0 cert172636312987669081431188969748662793231505794059 (by decide) (by decide) (by decide) (by decide +kernel)
    have a2 := step 172636312987669081431188969748662793231505794059 11 a1 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
    exact forbidden 11 (by decide) a2
  · have a0 := source 71 14254355329 cert14254355329 (by decide) (by decide) (by decide) (by decide +kernel) dvd
    have a1 := step 14254355329 17 a0 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
    exact forbidden 17 (by decide) a1
  · have a0 := source 73 32871186029052837857 cert32871186029052837857 (by decide) (by decide) (by decide) (by decide +kernel) dvd
    have a1 := step 32871186029052837857 7 a0 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
    exact forbidden 7 (by decide) a1
  · have a0 := source 79 286297736737 cert286297736737 (by decide) (by decide) (by decide) (by decide +kernel) dvd
    have a1 := step 286297736737 13 a0 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
    have a2 := step 13 7 a1 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
    exact forbidden 7 (by decide) a2
  · have a0 := source 83 3508428556083287152033 cert3508428556083287152033 (by decide) (by decide) (by decide) (by decide +kernel) dvd
    have a1 := step 3508428556083287152033 12062621 a0 cert12062621 (by decide) (by decide) (by decide) (by decide +kernel)
    have a2 := step 12062621 11 a1 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
    exact forbidden 11 (by decide) a2
  · have a0 := source 109 17547835073985096343806660481 cert17547835073985096343806660481 (by decide) (by decide) (by decide) (by decide +kernel) dvd
    have a1 := step 17547835073985096343806660481 11 a0 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
    exact forbidden 11 (by decide) a1
  · have a0 := source 127 131101681409 cert131101681409 (by decide) (by decide) (by decide) (by decide +kernel) dvd
    have a1 := step 131101681409 7 a0 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel)
    exact forbidden 7 (by decide) a1

theorem index_exclusions {a t : ℕ} {R : Finset ℕ}
    (form : a=8*t) (odd : Odd t)
    (pr : ∀ p∈R, p.Prime ∧ p≠2 ∧ p∉insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (balance : (2^a+1)*2^18*(∏ p∈R, (p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p)) :
    ∀ r∈({61,71,73,79,83,109,127}:Finset ℕ), ¬r ∣ t := by
  have mem {q : ℕ} (pq : q.Prime) (n2 : q≠2) (n3 : q≠3) (nz : q≠257)
      (d : q ∣ (2^a+1)*2^18*(∏ p∈R, (p+1))) : q ∈ R := by
    rw [balance] at d
    rcases pq.dvd_mul.mp d with l | right
    · rcases pq.dvd_mul.mp l with two | rest
      · exact False.elim (n2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow two)))
      rcases pq.dvd_mul.mp rest with three | z
      · exact False.elim (n3 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp (pq.dvd_of_dvd_pow three)))
      · exact False.elim (nz ((Nat.prime_dvd_prime_iff_eq pq (by norm_num : Nat.Prime 257)).mp z))
    obtain ⟨x,hx,dx⟩ := (Prime.dvd_finsetProd_iff pq.prime _).mp right
    exact ((Nat.prime_dvd_prime_iff_eq pq (pr x hx).1).mp dx).symm ▸ hx
  apply exclusions_from_rules form odd
  · intro x xp x2 x3 x257 dx
    exact mem xp x2 x3 x257 ((dx.mul_right _).mul_right _)
  · intro c q cp c2 c3 c257 hq dq
    exact mem cp c2 c3 c257 ((dq.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hq)).mul_left _)
  · exact fun x hx h => (pr x h).2.2 hx

end SeedIndices257

namespace ElevenIndex

/-- The seven large-factor exclusions use only the root, successor and absence fields. -/
theorem seven_large_indices {a : ℕ} {R : Finset ℕ} (g : Graph R a) (residue : a%16=8) :
    ∀ r∈({61,71,73,79,83,109,127}:Finset ℕ), ¬r ∣ a/8 := by
  have form : a=8*(a/8) := by omega
  have odd : Odd (a/8) := by rw [Nat.odd_iff]; omega
  exact SeedIndices257.exclusions_from_rules form odd g.root g.next g.absent

end ElevenIndex

namespace ElevenIndex

/-- The three finite sets of certificates cover every odd prime below 137. -/
theorem index_bound {R : Finset ℕ} {a : ℕ} (g : Graph R a) (residue : a%16=8)
    (floor : 17 ≤ a)
    (low : ∀ d ∈ ({5,11,13,17,23,31,41,47,53,59} : Finset ℕ), ¬d∣a/8)
    (high : ∀ d ∈ ({61,71,73,79,83,109,127} : Finset ℕ), ¬d∣a/8) :
    (∀ p : ℕ, p.Prime → p∣a/8 → 137≤p) ∧ 1096≤a := by
  have cover : ∀ x : Fin 137, x.val.Prime → x.val=2 ∨
      x.val ∈ ({5,11,13,17,23,31,41,47,53,59} : Finset ℕ) ∨
      x.val ∈ ({61,71,73,79,83,109,127} : Finset ℕ) ∨
      x.val ∈ ([3,7,19,25,29,37,43,47,55,67,89,97,101,103,107,113,115,121,131,163,169,173,179,187,191,193,205,223,227,233,239,253,263,277,295,299,331,355,365,383,389,395,397,409,419,443,449,451,463,479,487,503,523,529,533,545,547,571,583,607,613,641,649,671,673,685,697,701,745,751,757,793,821,827,857,877,881,905,907,913,941,943,949,953,961,971,1003,1013,1019,1027,1037,1079,1091,1151,1163,1193] : List ℕ) := by decide +kernel
  have rough : ∀ p : ℕ, p.Prime → p∣a/8 → 137≤p := by
    intro p prime divides
    by_contra! small
    rcases cover ⟨p,small⟩ prime with h|h|h|h
    · change p=2 at h
      subst p
      omega
    · exact low p h divides
    · exact high p h divides
    · exact finite_sieve g residue p h divides
  have tlarge := rough (a/8).minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  have tbound := Nat.le_of_dvd (show 0<a/8 by omega) (Nat.minFac_dvd (a/8))
  exact ⟨rough,by omega⟩

end ElevenIndex

namespace ElevenIndex
open Finset

/-- The normalized balance alone forces the odd part of the exponent to be 137-rough.
This applies before splitting on 19, 23 and 31 or bounding the exponent from above. -/
theorem normalized_exponent {a : ℕ} {R : Finset ℕ} (ha : 8≤a)
    (pr : ∀ p∈R, p.Prime ∧ p≠2 ∧ p∉excluded)
    (no : ∀ p∈R, ¬257∣p+1)
    (bal : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p)) :
    a%16=8 ∧ (2^a+1).factorization 257=1 ∧ Squarefree (2^a+1) ∧
    (∑ p∈R,(p+1).factorization 3)=6 ∧ a=17+(∑ p∈R,(p+1).factorization 2) ∧
    (∀ p : ℕ, p.Prime → p∣a/8 → 137≤p) ∧ 1096≤a := by
  have core : ∀ p∈R, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠257 := by
    intro p hp
    obtain ⟨prime,odd,absent⟩ := pr p hp
    exact ⟨prime,odd,fun h => absent (h ▸ (by decide : 3∈excluded)),
      fun h => absent (h ▸ (by decide : 257∈excluded))⟩
  obtain ⟨valuation,residue,_,sum3,dyadic,square⟩ := Seed257.ledger ha core no bal
  have g := graph_of_balance pr bal sum3.le
  have uniq := unique_five_of_balance (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) bal
  refine ⟨residue,valuation,square,sum3,dyadic,index_bound g residue (by omega) ?_ (seven_large_indices g residue)⟩
  intro d hd
  apply low_indices g uniq residue d
  simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hd

end ElevenIndex

#print axioms ElevenIndex.finite_sieve

#print axioms ElevenIndex.normalized_exponent
