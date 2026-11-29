import SeventeenRepeatedIndexConstraints

/-! The fixed phase with repeated primes 17 and 29 forces the binary exponent to be at least 1004.
Every odd prime below 251 is excluded as a divisor. Candidate factors were read from the Cunningham
tables, with auxiliary factorization hints from FactorDB. Every numerical assertion, including the
primality of the 208-digit witness, is certified in the Lean kernel. -/


/- Finite prime-index tests for the fixed pair 17, 29 and a lower bound from its additional supplier. -/

namespace OMA.Fresh0510.FixedCutoff

open OMA.Fresh0510.Binary
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)

theorem wrong_divisor {n a d K : ℕ} (X : TwoData n a 5 29) (hd : d∣a) (od : Odd d)
    (Kdiv : K∣2^(4*d)+1) (K3 : K%3=2) (K17 : ¬17∣K) : False := by
  obtain ⟨p,pp,pK,p3⟩ := exists_prime_mod3 K K3
  have hit := pK.trans (Kdiv.trans (bin_lift X.residue hd od))
  have types := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1.fermat_src
    X.perfect X.repeated X.unique pp p3 (X.exp2 ▸ hit)
  simp only [Finset.mem_insert,Finset.mem_singleton] at types
  rcases types with rfl|rfl|rfl
  · obtain ⟨k,eq⟩ : 4∣a := by have := X.residue; omega
    rw [←ZMod.natCast_eq_zero_iff] at hit
    push_cast at hit
    rw [eq,pow_mul,show (2:ZMod 5)^4=1 by decide,one_pow] at hit
    exact (by decide : (1:ZMod 5)+1≠0) hit
  · exact K17 pK
  · exact OMA.Fixed1729.no29binary X.residue (by simpa only [add_comm 1] using hit)

theorem signal5 {n a : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1) :
    Signal n 17 5 := by
  have nz : n.factorization 17≠0 := by
    intro h
    rw [h,padicValNat_zero_right] at phase
    omega
  have e17 : n.factorization 17%4=2 := by
    have two : (2:ℕ)^1∣n.factorization 17 :=
      (Nat.pow_dvd_iff_le_padicValNat (by decide) nz).mpr phase.ge
    have four : ¬(2:ℕ)^2∣n.factorization 17 := fun hd =>
      (by omega : ¬2≤padicValNat 2 (n.factorization 17)) ((Nat.pow_dvd_iff_le_padicValNat (by decide) nz).mp hd)
    norm_num at two four
    omega
  have dv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
    (z:=17) (e0:=2) (e:=n.factorization 17) e17
  have m := (X.repeated 17).mp (Finset.mem_insert_self _ _)
  exact ⟨Nat.mem_primeFactors.mpr ⟨by decide,(dvd_pow_self 17 (by decide : (2:ℕ)≠0)).trans m.2.2,X.perfect.2.ne'⟩,
    (by decide : 5∣1+17^2).trans dv⟩

theorem exp_five {n a : ℕ} (X : TwoData n a 5 29) (e5 : n.factorization 5=1)
    (more : ∃r∈n.primeFactors, r∉({2,3,5,17,29}:Finset ℕ)) : 5≤a := by
  obtain ⟨r,rm,rout⟩ := more
  have m3 : 3∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,X.exp3]; decide
  have m5 : 5∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,e5]; decide
  have mem {B : ℕ} (m : B∈({17,29}:Finset ℕ)) : B∈n.primeFactors := by
    have raw := (X.repeated B).mp m
    exact Nat.mem_primeFactors.mpr ⟨raw.1,(dvd_pow_self B (by decide : (2:ℕ)≠0)).trans raw.2.2,X.perfect.2.ne'⟩
  have m17 := mem (by decide : 17∈({17,29}:Finset ℕ))
  have m29 := mem (by decide : 29∈({17,29}:Finset ℕ))
  let F : Finset ℕ := {5,17,29,r}
  have sub : insert 3 F ⊆ n.primeFactors := Finset.insert_subset m3
    (Finset.insert_subset m5 (Finset.insert_subset m17 (Finset.insert_subset m29 (Finset.singleton_subset_iff.mpr rm))))
  have rne : r≠2 ∧ r≠3 ∧ r≠5 ∧ r≠17 ∧ r≠29 := by simpa using rout
  have card : F.card=4 := by simp [F,rne.2.2.1.symm,rne.2.2.2.1.symm,rne.2.2.2.2.symm]
  have n3 : 3∉F := by simp [F,rne.2.1.symm]
  have even (x : ℕ) (xm : x∈F) : 2∣1+x^n.factorization x := by
    have x2 : x≠2 := by
      rintro rfl
      simp [F,rne.1.symm] at xm
    have pr := Nat.prime_of_mem_primeFactors (sub (Finset.mem_insert_of_mem xm))
    exact even_iff_two_dvd.mp (by simpa only [add_comm 1] using (pr.odd_of_ne_two x2).pow.add_one)
  have factors : (∏ _p∈F, (2:ℕ))∣∏p∈F,(1+p^n.factorization p) := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p : ℕ => 1+p^n.factorization p) even
  rw [Finset.prod_const,card] at factors
  have raw : (∏p∈insert 3 F,(1+p^n.factorization p))∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul X.perfect]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  rw [Finset.prod_insert n3,X.exp3,pow_one] at raw
  have sixty : 2*2^5∣2*n := (mul_dvd_mul (dvd_refl 4) factors).trans raw
  have dn : 2^5∣n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) sixty
  rw [X.exp2]
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide) X.perfect.2.ne').mp dn

end OMA.Fresh0510.FixedCutoff


/- Lucas certificates for the additional fixed-pair indices. -/

namespace OMA.Fresh0510.FixedCutoff.CutPrimes

open OMA.Fresh0510.Binary

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

theorem p61 : Nat.Prime 61 := by decide +kernel

theorem p167 : Nat.Prime 167 := by decide +kernel

theorem p229 : Nat.Prime 229 := by decide +kernel

theorem p263 : Nat.Prime 263 := by decide +kernel

theorem p281 : Nat.Prime 281 := by decide +kernel

theorem p311 : Nat.Prime 311 := by decide +kernel

theorem p317 : Nat.Prime 317 := by decide +kernel

theorem p359 : Nat.Prime 359 := by decide +kernel

theorem p389 : Nat.Prime 389 := by decide +kernel

theorem p419 : Nat.Prime 419 := by decide +kernel

theorem p421 : Nat.Prime 421 := by decide +kernel

theorem p431 : Nat.Prime 431 := by decide +kernel

theorem p433 : Nat.Prime 433 := by decide +kernel

theorem p443 : Nat.Prime 443 := by decide +kernel

theorem p499 : Nat.Prime 499 := by decide +kernel

theorem p521 : Nat.Prime 521 := by decide +kernel

theorem p577 : Nat.Prime 577 := by decide +kernel

theorem p593 : Nat.Prime 593 := by decide +kernel

theorem p647 : Nat.Prime 647 := by decide +kernel

theorem p727 : Nat.Prime 727 := by decide +kernel

theorem p809 : Nat.Prime 809 := by decide +kernel

theorem p1019 : Nat.Prime 1019 := by decide +kernel

theorem p1039 : Nat.Prime 1039 := by decide +kernel

theorem p1069 : Nat.Prime 1069 := by decide +kernel

theorem p1091 : Nat.Prime 1091 := by decide +kernel

theorem p1283 : Nat.Prime 1283 := by decide +kernel

theorem p1303 : Nat.Prime 1303 := by decide +kernel

theorem p1429 : Nat.Prime 1429 := by decide +kernel

theorem p1777 : Nat.Prime 1777 := by decide +kernel

theorem p2269 : Nat.Prime 2269 := by decide +kernel

theorem p2339 : Nat.Prime 2339 := by decide +kernel

theorem p2347 : Nat.Prime 2347 := by decide +kernel

theorem p2357 : Nat.Prime 2357 := by decide +kernel

theorem p2503 : Nat.Prime 2503 := by decide +kernel

theorem p2687 : Nat.Prime 2687 := by decide +kernel

theorem p2713 : Nat.Prime 2713 := by decide +kernel

theorem p2819 : Nat.Prime 2819 := by decide +kernel

theorem p3061 : Nat.Prime 3061 := by
  apply Certs.Pratt.certify 3061 6 12 [2,2,3,3,5,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,5,17]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=17 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr17
  · decide +kernel

theorem p3511 : Nat.Prime 3511 := by
  apply Certs.Pratt.certify 3511 7 12 [2,3,3,3,5,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,5,13]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=13 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr13
  · decide +kernel

theorem p3739 : Nat.Prime 3739 := by
  apply Certs.Pratt.certify 3739 7 12 [2,3,7,89] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,7,89]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=89 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr89
  · decide +kernel

theorem p4057 : Nat.Prime 4057 := by
  apply Certs.Pratt.certify 4057 5 12 [2,2,2,3,13,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,13,13]:List ℕ), z=2 ∨ z=3 ∨ z=13 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr13
  · decide +kernel

theorem p4129 : Nat.Prime 4129 := by
  apply Certs.Pratt.certify 4129 13 13 [2,2,2,2,2,3,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,43]:List ℕ), z=2 ∨ z=3 ∨ z=43 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr43
  · decide +kernel

theorem p4211 : Nat.Prime 4211 := by
  apply Certs.Pratt.certify 4211 6 13 [2,5,421] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,421]:List ℕ), z=2 ∨ z=5 ∨ z=421 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact p421
  · decide +kernel

theorem p4603 : Nat.Prime 4603 := by
  apply Certs.Pratt.certify 4603 2 13 [2,3,13,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,13,59]:List ℕ), z=2 ∨ z=3 ∨ z=13 ∨ z=59 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr13
    · exact Certs.pr59
  · decide +kernel

theorem p4951 : Nat.Prime 4951 := by
  apply Certs.Pratt.certify 4951 6 13 [2,3,3,5,5,11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,5,5,11]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=11 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr11
  · decide +kernel

theorem p5003 : Nat.Prime 5003 := by
  apply Certs.Pratt.certify 5003 2 13 [2,41,61] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,41,61]:List ℕ), z=2 ∨ z=41 ∨ z=61 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr41
    · exact p61
  · decide +kernel

theorem p5419 : Nat.Prime 5419 := by
  apply Certs.Pratt.certify 5419 3 13 [2,3,3,7,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,7,43]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=43 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr43
  · decide +kernel

theorem p6679 : Nat.Prime 6679 := by
  apply Certs.Pratt.certify 6679 7 13 [2,3,3,7,53] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,7,53]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=53 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr53
  · decide +kernel

theorem p7237 : Nat.Prime 7237 := by
  apply Certs.Pratt.certify 7237 2 13 [2,2,3,3,3,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,3,67]:List ℕ), z=2 ∨ z=3 ∨ z=67 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr67
  · decide +kernel

theorem p7393 : Nat.Prime 7393 := by
  apply Certs.Pratt.certify 7393 5 13 [2,2,2,2,2,3,7,11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,7,11]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=11 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr11
  · decide +kernel

theorem p8423 : Nat.Prime 8423 := by
  apply Certs.Pratt.certify 8423 5 14 [2,4211] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,4211]:List ℕ), z=2 ∨ z=4211 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p4211
  · decide +kernel

theorem p8663 : Nat.Prime 8663 := by
  apply Certs.Pratt.certify 8663 5 14 [2,61,71] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,61,71]:List ℕ), z=2 ∨ z=61 ∨ z=71 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact p61
    · exact Certs.pr71
  · decide +kernel

theorem p9719 : Nat.Prime 9719 := by
  apply Certs.Pratt.certify 9719 17 14 [2,43,113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,43,113]:List ℕ), z=2 ∨ z=43 ∨ z=113 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr43
    · exact Certs.pr113
  · decide +kernel

theorem p9767 : Nat.Prime 9767 := by
  apply Certs.Pratt.certify 9767 5 14 [2,19,257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,19,257]:List ℕ), z=2 ∨ z=19 ∨ z=257 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr19
    · exact Certs.pr257
  · decide +kernel

theorem p9803 : Nat.Prime 9803 := by
  apply Certs.Pratt.certify 9803 2 14 [2,13,13,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,13,13,29]:List ℕ), z=2 ∨ z=13 ∨ z=29 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr13
    · exact Certs.pr29
  · decide +kernel

theorem p9973 : Nat.Prime 9973 := by
  apply Certs.Pratt.certify 9973 11 14 [2,2,3,3,277] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,277]:List ℕ), z=2 ∨ z=3 ∨ z=277 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr277
  · decide +kernel

theorem p11197 : Nat.Prime 11197 := by
  apply Certs.Pratt.certify 11197 2 14 [2,2,3,3,311] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,311]:List ℕ), z=2 ∨ z=3 ∨ z=311 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p311
  · decide +kernel

theorem p11701 : Nat.Prime 11701 := by
  apply Certs.Pratt.certify 11701 6 14 [2,2,3,3,5,5,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,5,5,13]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=13 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr13
  · decide +kernel

theorem p12829 : Nat.Prime 12829 := by
  apply Certs.Pratt.certify 12829 2 14 [2,2,3,1069] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,1069]:List ℕ), z=2 ∨ z=3 ∨ z=1069 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p1069
  · decide +kernel

theorem p16823 : Nat.Prime 16823 := by
  apply Certs.Pratt.certify 16823 5 15 [2,13,647] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,13,647]:List ℕ), z=2 ∨ z=13 ∨ z=647 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr13
    · exact p647
  · decide +kernel

theorem p20011 : Nat.Prime 20011 := by
  apply Certs.Pratt.certify 20011 12 15 [2,3,5,23,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,23,29]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=23 ∨ z=29 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr23
    · exact Certs.pr29
  · decide +kernel

theorem p21211 : Nat.Prime 21211 := by
  apply Certs.Pratt.certify 21211 2 15 [2,3,5,7,101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,7,101]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=101 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr101
  · decide +kernel

theorem p25793 : Nat.Prime 25793 := by
  apply Certs.Pratt.certify 25793 3 15 [2,2,2,2,2,2,13,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,13,31]:List ℕ), z=2 ∨ z=13 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr13
    · exact Certs.pr31
  · decide +kernel

theorem p26717 : Nat.Prime 26717 := by
  apply Certs.Pratt.certify 26717 2 15 [2,2,6679] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,6679]:List ℕ), z=2 ∨ z=6679 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p6679
  · decide +kernel

theorem p28751 : Nat.Prime 28751 := by
  apply Certs.Pratt.certify 28751 14 15 [2,5,5,5,5,23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,5,5,5,23]:List ℕ), z=2 ∨ z=5 ∨ z=23 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr23
  · decide +kernel

theorem p36767 : Nat.Prime 36767 := by
  apply Certs.Pratt.certify 36767 5 16 [2,31,593] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,31,593]:List ℕ), z=2 ∨ z=31 ∨ z=593 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr31
    · exact p593
  · decide +kernel

theorem p40577 : Nat.Prime 40577 := by
  apply Certs.Pratt.certify 40577 3 16 [2,2,2,2,2,2,2,317] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,317]:List ℕ), z=2 ∨ z=317 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p317
  · decide +kernel

theorem p42751 : Nat.Prime 42751 := by
  apply Certs.Pratt.certify 42751 6 16 [2,3,3,5,5,5,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,5,5,5,19]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=19 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr19
  · decide +kernel

theorem p63533 : Nat.Prime 63533 := by
  apply Certs.Pratt.certify 63533 3 16 [2,2,7,2269] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,7,2269]:List ℕ), z=2 ∨ z=7 ∨ z=2269 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr7
    · exact p2269
  · decide +kernel

theorem p65537 : Nat.Prime 65537 := by
  apply Certs.Pratt.certify 65537 3 17 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]:List ℕ), z=2 := by decide +kernel
    rcases cover z hz with rfl
    · exact Certs.pr2
  · decide +kernel

theorem p71347 : Nat.Prime 71347 := by
  apply Certs.Pratt.certify 71347 2 17 [2,3,11,23,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,11,23,47]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=23 ∨ z=47 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr23
    · exact Certs.pr47
  · decide +kernel

theorem p80513 : Nat.Prime 80513 := by
  apply Certs.Pratt.certify 80513 3 17 [2,2,2,2,2,2,2,17,37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,17,37]:List ℕ), z=2 ∨ z=17 ∨ z=37 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr17
    · exact Certs.pr37
  · decide +kernel

theorem p96497 : Nat.Prime 96497 := by
  apply Certs.Pratt.certify 96497 3 17 [2,2,2,2,37,163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,37,163]:List ℕ), z=2 ∨ z=37 ∨ z=163 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr37
    · exact Certs.pr163
  · decide +kernel

theorem p101653 : Nat.Prime 101653 := by
  apply Certs.Pratt.certify 101653 5 17 [2,2,3,43,197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,43,197]:List ℕ), z=2 ∨ z=3 ∨ z=43 ∨ z=197 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr43
    · exact Certs.pr197
  · decide +kernel

theorem p107773 : Nat.Prime 107773 := by
  apply Certs.Pratt.certify 107773 2 17 [2,2,3,7,1283] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,7,1283]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=1283 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact p1283
  · decide +kernel

theorem p116131 : Nat.Prime 116131 := by
  apply Certs.Pratt.certify 116131 2 17 [2,3,5,7,7,79] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,7,7,79]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=79 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr79
  · decide +kernel

theorem p121283 : Nat.Prime 121283 := by
  apply Certs.Pratt.certify 121283 5 17 [2,7,8663] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,7,8663]:List ℕ), z=2 ∨ z=7 ∨ z=8663 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr7
    · exact p8663
  · decide +kernel

theorem p128291 : Nat.Prime 128291 := by
  apply Certs.Pratt.certify 128291 2 17 [2,5,12829] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,12829]:List ℕ), z=2 ∨ z=5 ∨ z=12829 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact p12829
  · decide +kernel

theorem p130267 : Nat.Prime 130267 := by
  apply Certs.Pratt.certify 130267 5 17 [2,3,3,7237] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,7237]:List ℕ), z=2 ∨ z=3 ∨ z=7237 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p7237
  · decide +kernel

theorem p229153 : Nat.Prime 229153 := by
  apply Certs.Pratt.certify 229153 15 18 [2,2,2,2,2,3,7,11,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,7,11,31]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=11 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr11
    · exact Certs.pr31
  · decide +kernel

theorem p266837 : Nat.Prime 266837 := by
  apply Certs.Pratt.certify 266837 2 19 [2,2,19,3511] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,19,3511]:List ℕ), z=2 ∨ z=19 ∨ z=3511 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr19
    · exact p3511
  · decide +kernel

theorem p430139 : Nat.Prime 430139 := by
  apply Certs.Pratt.certify 430139 2 19 [2,431,499] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,431,499]:List ℕ), z=2 ∨ z=431 ∨ z=499 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact p431
    · exact p499
  · decide +kernel

theorem p500177 : Nat.Prime 500177 := by
  apply Certs.Pratt.certify 500177 3 19 [2,2,2,2,43,727] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,43,727]:List ℕ), z=2 ∨ z=43 ∨ z=727 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr43
    · exact p727
  · decide +kernel

theorem p953431 : Nat.Prime 953431 := by
  apply Certs.Pratt.certify 953431 3 20 [2,3,5,61,521] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,61,521]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=61 ∨ z=521 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact p61
    · exact p521
  · decide +kernel

theorem p971851 : Nat.Prime 971851 := by
  apply Certs.Pratt.certify 971851 3 20 [2,3,5,5,11,19,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,5,11,19,31]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=11 ∨ z=19 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr11
    · exact Certs.pr19
    · exact Certs.pr31
  · decide +kernel

theorem p1416167 : Nat.Prime 1416167 := by
  apply Certs.Pratt.certify 1416167 5 21 [2,71,9973] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,71,9973]:List ℕ), z=2 ∨ z=71 ∨ z=9973 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr71
    · exact p9973
  · decide +kernel

theorem p1460773 : Nat.Prime 1460773 := by
  apply Certs.Pratt.certify 1460773 7 21 [2,2,3,3,40577] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,40577]:List ℕ), z=2 ∨ z=3 ∨ z=40577 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p40577
  · decide +kernel

theorem p2099863 : Nat.Prime 2099863 := by
  apply Certs.Pratt.certify 2099863 3 22 [2,3,3,43,2713] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,43,2713]:List ℕ), z=2 ∨ z=3 ∨ z=43 ∨ z=2713 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr43
    · exact p2713
  · decide +kernel

theorem p2234417 : Nat.Prime 2234417 := by
  apply Certs.Pratt.certify 2234417 3 22 [2,2,2,2,359,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,359,389]:List ℕ), z=2 ∨ z=359 ∨ z=389 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact p359
    · exact p389
  · decide +kernel

theorem p2894911 : Nat.Prime 2894911 := by
  apply Certs.Pratt.certify 2894911 3 22 [2,3,5,96497] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,96497]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=96497 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact p96497
  · decide +kernel

theorem p5304641 : Nat.Prime 5304641 := by
  apply Certs.Pratt.certify 5304641 3 23 [2,2,2,2,2,2,5,11,11,137] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,5,11,11,137]:List ℕ), z=2 ∨ z=5 ∨ z=11 ∨ z=137 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr11
    · exact Certs.pr137
  · decide +kernel

theorem p17161759 : Nat.Prime 17161759 := by
  apply Certs.Pratt.certify 17161759 3 25 [2,3,3,953431] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,953431]:List ℕ), z=2 ∨ z=3 ∨ z=953431 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p953431
  · decide +kernel

theorem p17875337 : Nat.Prime 17875337 := by
  apply Certs.Pratt.certify 17875337 3 25 [2,2,2,2234417] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2234417]:List ℕ), z=2 ∨ z=2234417 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p2234417
  · decide +kernel

theorem p25781083 : Nat.Prime 25781083 := by
  apply Certs.Pratt.certify 25781083 5 25 [2,3,37,116131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,37,116131]:List ℕ), z=2 ∨ z=3 ∨ z=37 ∨ z=116131 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr37
    · exact p116131
  · decide +kernel

theorem p117085139 : Nat.Prime 117085139 := by
  apply Certs.Pratt.certify 117085139 2 27 [2,73,787,1019] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,73,787,1019]:List ℕ), z=2 ∨ z=73 ∨ z=787 ∨ z=1019 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr73
    · exact Certs.pr787
    · exact p1019
  · decide +kernel

theorem p119782433 : Nat.Prime 119782433 := by
  apply Certs.Pratt.certify 119782433 3 27 [2,2,2,2,2,7,11,173,281] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,7,11,173,281]:List ℕ), z=2 ∨ z=7 ∨ z=11 ∨ z=173 ∨ z=281 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr7
    · exact Certs.pr11
    · exact Certs.pr173
    · exact p281
  · decide +kernel

theorem p164892691 : Nat.Prime 164892691 := by
  apply Certs.Pratt.certify 164892691 10 28 [2,3,3,5,17,107773] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,5,17,107773]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=17 ∨ z=107773 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr17
    · exact p107773
  · decide +kernel

theorem p184481113 : Nat.Prime 184481113 := by
  apply Certs.Pratt.certify 184481113 15 28 [2,2,2,3,37,83,2503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,37,83,2503]:List ℕ), z=2 ∨ z=3 ∨ z=37 ∨ z=83 ∨ z=2503 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr37
    · exact Certs.pr83
    · exact p2503
  · decide +kernel

theorem p231769777 : Nat.Prime 231769777 := by
  apply Certs.Pratt.certify 231769777 5 28 [2,2,2,2,3,7,37,103,181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,7,37,103,181]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=37 ∨ z=103 ∨ z=181 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr37
    · exact Certs.pr103
    · exact Certs.pr181
  · decide +kernel

theorem p241425889 : Nat.Prime 241425889 := by
  apply Certs.Pratt.certify 241425889 7 28 [2,2,2,2,2,3,11,37,37,167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,11,37,37,167]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=37 ∨ z=167 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr37
    · exact p167
  · decide +kernel

theorem p414570151 : Nat.Prime 414570151 := by
  apply Certs.Pratt.certify 414570151 3 29 [2,3,3,3,3,3,5,5,149,229] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,3,3,5,5,149,229]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=149 ∨ z=229 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr149
    · exact p229
  · decide +kernel

theorem p423161329 : Nat.Prime 423161329 := by
  apply Certs.Pratt.certify 423161329 11 29 [2,2,2,2,3,41,53,4057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,41,53,4057]:List ℕ), z=2 ∨ z=3 ∨ z=41 ∨ z=53 ∨ z=4057 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr41
    · exact Certs.pr53
    · exact p4057
  · decide +kernel

theorem p482851777 : Nat.Prime 482851777 := by
  apply Certs.Pratt.certify 482851777 13 29 [2,2,2,2,2,2,3,11,37,37,167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,3,11,37,37,167]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=37 ∨ z=167 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr37
    · exact p167
  · decide +kernel

theorem p616318177 : Nat.Prime 616318177 := by
  apply Certs.Pratt.certify 616318177 5 30 [2,2,2,2,2,3,37,167,1039] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,37,167,1039]:List ℕ), z=2 ∨ z=3 ∨ z=37 ∨ z=167 ∨ z=1039 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr37
    · exact p167
    · exact p1039
  · decide +kernel

theorem p846322657 : Nat.Prime 846322657 := by
  apply Certs.Pratt.certify 846322657 5 30 [2,2,2,2,2,3,41,53,4057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,41,53,4057]:List ℕ), z=2 ∨ z=3 ∨ z=41 ∨ z=53 ∨ z=4057 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr41
    · exact Certs.pr53
    · exact p4057
  · decide +kernel

theorem p1406926747 : Nat.Prime 1406926747 := by
  apply Certs.Pratt.certify 1406926747 2 31 [2,3,3,3,3,3,2894911] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,3,3,2894911]:List ℕ), z=2 ∨ z=3 ∨ z=2894911 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p2894911
  · decide +kernel

theorem p1562147729 : Nat.Prime 1562147729 := by
  apply Certs.Pratt.certify 1562147729 3 31 [2,2,2,2,4603,21211] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,4603,21211]:List ℕ), z=2 ∨ z=4603 ∨ z=21211 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact p4603
    · exact p21211
  · decide +kernel

theorem p1692645313 : Nat.Prime 1692645313 := by
  apply Certs.Pratt.certify 1692645313 11 31 [2,2,2,2,2,2,3,41,53,4057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,3,41,53,4057]:List ℕ), z=2 ∨ z=3 ∨ z=41 ∨ z=53 ∨ z=4057 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr41
    · exact Certs.pr53
    · exact p4057
  · decide +kernel

theorem p2491255997 : Nat.Prime 2491255997 := by
  apply Certs.Pratt.certify 2491255997 2 32 [2,2,9803,63533] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,9803,63533]:List ℕ), z=2 ∨ z=9803 ∨ z=63533 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact p9803
    · exact p63533
  · decide +kernel

theorem p3855260977 : Nat.Prime 3855260977 := by
  apply Certs.Pratt.certify 3855260977 5 32 [2,2,2,2,3,7,43,266837] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,7,43,266837]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=43 ∨ z=266837 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr43
    · exact p266837
  · decide +kernel

theorem p35303273521 : Nat.Prime 35303273521 := by
  apply Certs.Pratt.certify 35303273521 19 36 [2,2,2,2,3,5,79,1303,1429] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,79,1303,1429]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=79 ∨ z=1303 ∨ z=1429 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr79
    · exact p1303
    · exact p1429
  · decide +kernel

theorem p43872038849 : Nat.Prime 43872038849 := by
  apply Certs.Pratt.certify 43872038849 3 36 [2,2,2,2,2,2,11,41,307,4951] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,11,41,307,4951]:List ℕ), z=2 ∨ z=11 ∨ z=41 ∨ z=307 ∨ z=4951 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr11
    · exact Certs.pr41
    · exact Certs.pr307
    · exact p4951
  · decide +kernel

theorem p106358882131 : Nat.Prime 106358882131 := by
  apply Certs.Pratt.certify 106358882131 3 37 [2,3,3,5,809,1460773] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,5,809,1460773]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=809 ∨ z=1460773 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact p809
    · exact p1460773
  · decide +kernel

theorem p172186773197 : Nat.Prime 172186773197 := by
  apply Certs.Pratt.certify 172186773197 2 38 [2,2,139,8423,36767] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,139,8423,36767]:List ℕ), z=2 ∨ z=139 ∨ z=8423 ∨ z=36767 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr139
    · exact p8423
    · exact p36767
  · decide +kernel

theorem p487824887233 : Nat.Prime 487824887233 := by
  apply Certs.Pratt.certify 487824887233 5 39 [2,2,2,2,2,2,3,3,3,3,3,1091,28751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,3,3,3,3,3,1091,28751]:List ℕ), z=2 ∨ z=3 ∨ z=1091 ∨ z=28751 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p1091
    · exact p28751
  · decide +kernel

theorem p1150846739177 : Nat.Prime 1150846739177 := by
  apply Certs.Pratt.certify 1150846739177 3 41 [2,2,2,347,414570151] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,347,414570151]:List ℕ), z=2 ∨ z=347 ∨ z=414570151 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr347
    · exact p414570151
  · decide +kernel

theorem p1181818467481 : Nat.Prime 1181818467481 := by
  apply Certs.Pratt.certify 1181818467481 13 41 [2,2,2,3,5,7,1406926747] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,5,7,1406926747]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=1406926747 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact p1406926747
  · decide +kernel

theorem p1759217765581 : Nat.Prime 1759217765581 := by
  apply Certs.Pratt.certify 1759217765581 6 41 [2,2,3,3,3,5,11,31,41,43,5419] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,3,5,11,31,41,43,5419]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=11 ∨ z=31 ∨ z=41 ∨ z=43 ∨ z=5419 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr11
    · exact Certs.pr31
    · exact Certs.pr41
    · exact Certs.pr43
    · exact p5419
  · decide +kernel

theorem p2543176502813 : Nat.Prime 2543176502813 := by
  apply Certs.Pratt.certify 2543176502813 2 42 [2,2,11,37,1562147729] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,11,37,1562147729]:List ℕ), z=2 ∨ z=11 ∨ z=37 ∨ z=1562147729 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr11
    · exact Certs.pr37
    · exact p1562147729
  · decide +kernel

theorem p2932031007403 : Nat.Prime 2932031007403 := by
  apply Certs.Pratt.certify 2932031007403 3 42 [2,3,7,7,43,127,337,5419] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,7,7,43,127,337,5419]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=43 ∨ z=127 ∨ z=337 ∨ z=5419 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr43
    · exact Certs.pr127
    · exact Certs.pr337
    · exact p5419
  · decide +kernel

theorem p10802801697427 : Nat.Prime 10802801697427 := by
  apply Certs.Pratt.certify 10802801697427 2 44 [2,3,3,17,35303273521] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,17,35303273521]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=35303273521 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact p35303273521
  · decide +kernel

theorem p46571330499581 : Nat.Prime 46571330499581 := by
  apply Certs.Pratt.certify 46571330499581 2 46 [2,2,5,130267,17875337] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,130267,17875337]:List ℕ), z=2 ∨ z=5 ∨ z=130267 ∨ z=17875337 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact p130267
    · exact p17875337
  · decide +kernel

theorem p119992081455319 : Nat.Prime 119992081455319 := by
  apply Certs.Pratt.certify 119992081455319 3 47 [2,3,121283,164892691] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,121283,164892691]:List ℕ), z=2 ∨ z=3 ∨ z=121283 ∨ z=164892691 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p121283
    · exact p164892691
  · decide +kernel

theorem p212480658612043 : Nat.Prime 212480658612043 := by
  apply Certs.Pratt.certify 212480658612043 5 48 [2,3,167,443,11197,42751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,167,443,11197,42751]:List ℕ), z=2 ∨ z=3 ∨ z=167 ∨ z=443 ∨ z=11197 ∨ z=42751 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p167
    · exact p443
    · exact p11197
    · exact p42751
  · decide +kernel

theorem p661225890731381 : Nat.Prime 661225890731381 := by
  apply Certs.Pratt.certify 661225890731381 2 50 [2,2,5,13,2543176502813] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,13,2543176502813]:List ℕ), z=2 ∨ z=5 ∨ z=13 ∨ z=2543176502813 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr13
    · exact p2543176502813
  · decide +kernel

theorem p1515091275310643 : Nat.Prime 1515091275310643 := by
  apply Certs.Pratt.certify 1515091275310643 2 51 [2,641,1181818467481] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,641,1181818467481]:List ℕ), z=2 ∨ z=641 ∨ z=1181818467481 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr641
    · exact p1181818467481
  · decide +kernel

theorem p8111309451846641 : Nat.Prime 8111309451846641 := by
  apply Certs.Pratt.certify 8111309451846641 3 53 [2,2,2,2,5,13,2357,25793,128291] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,5,13,2357,25793,128291]:List ℕ), z=2 ∨ z=5 ∨ z=13 ∨ z=2357 ∨ z=25793 ∨ z=128291 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr13
    · exact p2357
    · exact p25793
    · exact p128291
  · decide +kernel

theorem p12375752136761179 : Nat.Prime 12375752136761179 := by
  apply Certs.Pratt.certify 12375752136761179 3 54 [2,3,3,3,11,11,11,172186773197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,11,11,11,172186773197]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=172186773197 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact p172186773197
  · decide +kernel

theorem p64082150767423457 : Nat.Prime 64082150767423457 := by
  apply Certs.Pratt.certify 64082150767423457 3 56 [2,2,2,2,2,43,46571330499581] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,43,46571330499581]:List ℕ), z=2 ∨ z=43 ∨ z=46571330499581 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr43
    · exact p46571330499581
  · decide +kernel

theorem p99183883609707151 : Nat.Prime 99183883609707151 := by
  apply Certs.Pratt.certify 99183883609707151 15 57 [2,3,5,5,661225890731381] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,5,661225890731381]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=661225890731381 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact p661225890731381
  · decide +kernel

theorem p148509025641134149 : Nat.Prime 148509025641134149 := by
  apply Certs.Pratt.certify 148509025641134149 2 58 [2,2,3,12375752136761179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,12375752136761179]:List ℕ), z=2 ∨ z=3 ∨ z=12375752136761179 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p12375752136761179
  · decide +kernel

theorem p219974503780354777 : Nat.Prime 219974503780354777 := by
  apply Certs.Pratt.certify 219974503780354777 5 58 [2,2,2,3,53,79,263,419,2687,7393] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,53,79,263,419,2687,7393]:List ℕ), z=2 ∨ z=3 ∨ z=53 ∨ z=79 ∨ z=263 ∨ z=419 ∨ z=2687 ∨ z=7393 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr53
    · exact Certs.pr79
    · exact p263
    · exact p419
    · exact p2687
    · exact p7393
  · decide +kernel

theorem p19602880710043505617 : Nat.Prime 19602880710043505617 := by
  apply Certs.Pratt.certify 19602880710043505617 11 65 [2,2,2,2,3,3,3,7,73,2347,26717,1416167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,3,7,73,2347,26717,1416167]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=73 ∨ z=2347 ∨ z=26717 ∨ z=1416167 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr73
    · exact p2347
    · exact p26717
    · exact p1416167
  · decide +kernel

theorem p6963303732703100243107 : Nat.Prime 6963303732703100243107 := by
  apply Certs.Pratt.certify 6963303732703100243107 5 73 [2,3,11701,99183883609707151] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,11701,99183883609707151]:List ℕ), z=2 ∨ z=3 ∨ z=11701 ∨ z=99183883609707151 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p11701
    · exact p99183883609707151
  · decide +kernel

theorem p161570233917996756046751 : Nat.Prime 161570233917996756046751 := by
  apply Certs.Pratt.certify 161570233917996756046751 7 78 [2,5,5,5,113,137,2503,971851,17161759] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,5,5,113,137,2503,971851,17161759]:List ℕ), z=2 ∨ z=5 ∨ z=113 ∨ z=137 ∨ z=2503 ∨ z=971851 ∨ z=17161759 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr113
    · exact Certs.pr137
    · exact p2503
    · exact p971851
    · exact p17161759
  · decide +kernel

theorem p252859540275487731718277 : Nat.Prime 252859540275487731718277 := by
  apply Certs.Pratt.certify 252859540275487731718277 2 78 [2,2,97,430139,1515091275310643] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,97,430139,1515091275310643]:List ℕ), z=2 ∨ z=97 ∨ z=430139 ∨ z=1515091275310643 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr97
    · exact p430139
    · exact p1515091275310643
  · decide +kernel

theorem p1425343275103126327372769 : Nat.Prime 1425343275103126327372769 := by
  apply Certs.Pratt.certify 1425343275103126327372769 3 81 [2,2,2,2,2,17,43,277,219974503780354777] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,17,43,277,219974503780354777]:List ℕ), z=2 ∨ z=17 ∨ z=43 ∨ z=277 ∨ z=219974503780354777 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr17
    · exact Certs.pr43
    · exact Certs.pr277
    · exact p219974503780354777
  · decide +kernel

theorem p406716369713635222935883841065321 : Nat.Prime 406716369713635222935883841065321 := by
  apply Certs.Pratt.certify 406716369713635222935883841065321 14 109 [2,2,2,3,5,29,37,41,151,3739,16823,8111309451846641] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,5,29,37,41,151,3739,16823,8111309451846641]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=29 ∨ z=37 ∨ z=41 ∨ z=151 ∨ z=3739 ∨ z=16823 ∨ z=8111309451846641 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr29
    · exact Certs.pr37
    · exact Certs.pr41
    · exact Certs.pr151
    · exact p3739
    · exact p16823
    · exact p8111309451846641
  · decide +kernel

theorem p4015437153292634231779389251064917 : Nat.Prime 4015437153292634231779389251064917 := by
  apply Certs.Pratt.certify 4015437153292634231779389251064917 2 112 [2,2,11,23,3061,10802801697427,119992081455319] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,11,23,3061,10802801697427,119992081455319]:List ℕ), z=2 ∨ z=11 ∨ z=23 ∨ z=3061 ∨ z=10802801697427 ∨ z=119992081455319 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr11
    · exact Certs.pr23
    · exact p3061
    · exact p10802801697427
    · exact p119992081455319
  · decide +kernel

theorem p163603443575307332430047071855052284747907 : Nat.Prime 163603443575307332430047071855052284747907 := by
  apply Certs.Pratt.certify 163603443575307332430047071855052284747907 2 137 [2,2819,71347,406716369713635222935883841065321] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2819,71347,406716369713635222935883841065321]:List ℕ), z=2 ∨ z=2819 ∨ z=71347 ∨ z=406716369713635222935883841065321 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact p2819
    · exact p71347
    · exact p406716369713635222935883841065321
  · decide +kernel

theorem p275509565477848842604777623828011666349761 : Nat.Prime 275509565477848842604777623828011666349761 := by
  apply Certs.Pratt.certify 275509565477848842604777623828011666349761 3 138 [2,2,2,2,2,2,5,11,9767,1150846739177,6963303732703100243107] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,5,11,9767,1150846739177,6963303732703100243107]:List ℕ), z=2 ∨ z=5 ∨ z=11 ∨ z=9767 ∨ z=1150846739177 ∨ z=6963303732703100243107 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr11
    · exact p9767
    · exact p1150846739177
    · exact p6963303732703100243107
  · decide +kernel

theorem p20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply Certs.Pratt.certify 20988936657440586486151264256610222593863921 17 144 [2,2,2,2,3,3,3,5,7,13,19,37,73,97,109,241,257,433,577,673,38737,487824887233] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,3,5,7,13,19,37,73,97,109,241,257,433,577,673,38737,487824887233]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=13 ∨ z=19 ∨ z=37 ∨ z=73 ∨ z=97 ∨ z=109 ∨ z=241 ∨ z=257 ∨ z=433 ∨ z=577 ∨ z=673 ∨ z=38737 ∨ z=487824887233 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr13
    · exact Certs.pr19
    · exact Certs.pr37
    · exact Certs.pr73
    · exact Certs.pr97
    · exact Certs.pr109
    · exact Certs.pr241
    · exact Certs.pr257
    · exact p433
    · exact p577
    · exact Certs.pr673
    · exact Certs.pr38737
    · exact p487824887233
  · decide +kernel

theorem p302231429220543108236732017630881391885393600268795969 : Nat.Prime 302231429220543108236732017630881391885393600268795969 := by
  apply Certs.Pratt.certify 302231429220543108236732017630881391885393600268795969 3 178 [2,2,2,2,2,2,79,2491255997,148509025641134149,161570233917996756046751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,79,2491255997,148509025641134149,161570233917996756046751]:List ℕ), z=2 ∨ z=79 ∨ z=2491255997 ∨ z=148509025641134149 ∨ z=161570233917996756046751 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr79
    · exact p2491255997
    · exact p148509025641134149
    · exact p161570233917996756046751
  · decide +kernel

theorem p6152896135288560374679945371974689688835168151742564408104565373600581564260451457 : Nat.Prime 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 := by
  apply Certs.Pratt.certify 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 3 272 [2,2,2,2,2,2,2,17,37,252859540275487731718277,302231429220543108236732017630881391885393600268795969] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,17,37,252859540275487731718277,302231429220543108236732017630881391885393600268795969]:List ℕ), z=2 ∨ z=17 ∨ z=37 ∨ z=252859540275487731718277 ∨ z=302231429220543108236732017630881391885393600268795969 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr17
    · exact Certs.pr37
    · exact p252859540275487731718277
    · exact p302231429220543108236732017630881391885393600268795969
  · decide +kernel

theorem p33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 : Nat.Prime 33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 := by
  apply Certs.Pratt.certify 33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 7 324 [2,2,2,2,2,3,43,117085139,106358882131,4015437153292634231779389251064917,163603443575307332430047071855052284747907] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,43,117085139,106358882131,4015437153292634231779389251064917,163603443575307332430047071855052284747907]:List ℕ), z=2 ∨ z=3 ∨ z=43 ∨ z=117085139 ∨ z=106358882131 ∨ z=4015437153292634231779389251064917 ∨ z=163603443575307332430047071855052284747907 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr43
    · exact p117085139
    · exact p106358882131
    · exact p4015437153292634231779389251064917
    · exact p163603443575307332430047071855052284747907
  · decide +kernel

theorem p8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 : Nat.Prime 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 := by
  apply Certs.Pratt.certify 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 29 352 [2,2,2,2,3,5,23,89,257,353,397,683,2113,65537,229153,5304641,119782433,2931542417,43872038849,275509565477848842604777623828011666349761] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,23,89,257,353,397,683,2113,65537,229153,5304641,119782433,2931542417,43872038849,275509565477848842604777623828011666349761]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=23 ∨ z=89 ∨ z=257 ∨ z=353 ∨ z=397 ∨ z=683 ∨ z=2113 ∨ z=65537 ∨ z=229153 ∨ z=5304641 ∨ z=119782433 ∨ z=2931542417 ∨ z=43872038849 ∨ z=275509565477848842604777623828011666349761 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr23
    · exact Certs.pr89
    · exact Certs.pr257
    · exact Certs.pr353
    · exact Certs.pr397
    · exact Certs.pr683
    · exact Certs.pr2113
    · exact p65537
    · exact p229153
    · exact p5304641
    · exact p119782433
    · exact Certs.pr2931542417
    · exact p43872038849
    · exact p275509565477848842604777623828011666349761
  · decide +kernel

theorem p15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 : Nat.Prime 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 := by
  apply Certs.Pratt.certify 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 37 592 [2,2,2,2,3,5,149,223,257,593,1777,80513,25781083,184481113,231769777,616318177,20988936657440586486151264256610222593863921,6152896135288560374679945371974689688835168151742564408104565373600581564260451457] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,149,223,257,593,1777,80513,25781083,184481113,231769777,616318177,20988936657440586486151264256610222593863921,6152896135288560374679945371974689688835168151742564408104565373600581564260451457]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=149 ∨ z=223 ∨ z=257 ∨ z=593 ∨ z=1777 ∨ z=80513 ∨ z=25781083 ∨ z=184481113 ∨ z=231769777 ∨ z=616318177 ∨ z=20988936657440586486151264256610222593863921 ∨ z=6152896135288560374679945371974689688835168151742564408104565373600581564260451457 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr149
    · exact Certs.pr223
    · exact Certs.pr257
    · exact p593
    · exact p1777
    · exact p80513
    · exact p25781083
    · exact p184481113
    · exact p231769777
    · exact p616318177
    · exact p20988936657440586486151264256610222593863921
    · exact p6152896135288560374679945371974689688835168151742564408104565373600581564260451457
  · decide +kernel

theorem p1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 : Nat.Prime 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 := by
  apply Certs.Pratt.certify 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 31 688 [2,2,2,2,3,5,173,257,431,4129,9719,101653,500177,2099863,3855260977,1759217765581,2932031007403,64082150767423457,1425343275103126327372769,33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,173,257,431,4129,9719,101653,500177,2099863,3855260977,1759217765581,2932031007403,64082150767423457,1425343275103126327372769,33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=173 ∨ z=257 ∨ z=431 ∨ z=4129 ∨ z=9719 ∨ z=101653 ∨ z=500177 ∨ z=2099863 ∨ z=3855260977 ∨ z=1759217765581 ∨ z=2932031007403 ∨ z=64082150767423457 ∨ z=1425343275103126327372769 ∨ z=33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr173
    · exact Certs.pr257
    · exact p431
    · exact p4129
    · exact p9719
    · exact p101653
    · exact p500177
    · exact p2099863
    · exact p3855260977
    · exact p1759217765581
    · exact p2932031007403
    · exact p64082150767423457
    · exact p1425343275103126327372769
    · exact p33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689
  · decide +kernel

end OMA.Fresh0510.FixedCutoff.CutPrimes


/- All odd prime indices below 251 are excluded in the fixed phase. -/

namespace OMA.Fresh0510.FixedCutoff

open OMA.Fresh0510.Binary

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {n a : ℕ} (X : TwoData n a 5 29)
include X

private theorem cut3 (hd : 3∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([11,241]:List ℕ)) (index3 X hd)

private theorem cut5 (phase : padicValNat 2 (n.factorization 17)=1) (hd : 5∣a) : False := by
  exact fixed29_no_five X phase hd

private theorem cut7 (hd : 7∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([15790321]:List ℕ)) (index7 X hd)

private theorem cut11 (hd : 11∣a) : False := by
  exact index11 X hd

private theorem cut13 (hd : 13∣a) : False := by
  exact index13 X hd

private theorem cut17 (hd : 17∣a) : False := by
  exact index17 X hd

private theorem cut19 (hd : 19∣a) : False := by
  exact index19 X hd

private theorem cut23 (hd : 23∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([11,291280009243618888211558641]:List ℕ)) (index23 X hd)

private theorem cut29 (hd : 29∣a) : False := by
  exact index29 X hd

private theorem cut31 (hd : 31∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([290657]:List ℕ)) (index31 X hd)

private theorem cut37 (hd : 37∣a) : False := by
  have g1 : Signal n 2 20988936657440586486151264256610222593863921 := X.seed hd (by decide) (by decide +kernel)
  have g2 : Signal n 20988936657440586486151264256610222593863921 212480658612043 := X.step g1 CutPrimes.p20988936657440586486151264256610222593863921 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 212480658612043 47 := X.step g2 CutPrimes.p212480658612043 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (47:ℕ)≠5) (X.colored_q g3 Certs.pr47 (by decide) (by decide) (by decide) (by decide))

private theorem cut41 (hd : 41∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([13121]:List ℕ)) (index41 X hd)

private theorem cut43 (hd : 43∣a) : False := by
  exact wrong_divisor (K:=64082150767423457) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut47 (hd : 47∣a) : False := by
  exact wrong_divisor (K:=23592342593) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut53 (phase : padicValNat 2 (n.factorization 17)=1) (hd : 53∣a) : False := by
  have g1 : Signal n 2 1692645313 := X.seed hd (by decide) (by decide +kernel)
  have g2 : Signal n 1692645313 846322657 := X.step g1 CutPrimes.p1692645313 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 846322657 423161329 := X.step g2 CutPrimes.p846322657 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 423161329 5 := X.step g3 CutPrimes.p423161329 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g4 (by decide) Certs.pr5 (by decide) (by decide) (by decide)

private theorem cut59 (hd : 59∣a) : False := by
  exact index59 X hd

private theorem cut61 (hd : 61∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([41,163,977]:List ℕ)) (index61 X hd)

private theorem cut67 (hd : 67∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([75041]:List ℕ)) (index67 X hd)

private theorem cut71 (hd : 71∣a) : False := by
  exact index71 X hd

private theorem cut73 (hd : 73∣a) : False := by
  have g1 : Signal n 2 19602880710043505617 := X.seed hd (by decide) (by decide +kernel)
  have g2 : Signal n 19602880710043505617 20011 := X.step g1 CutPrimes.p19602880710043505617 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 20011 5003 := X.step g2 CutPrimes.p20011 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (5003:ℕ)≠5) (X.colored_q g3 CutPrimes.p5003 (by decide) (by decide) (by decide) (by decide))

private theorem cut79 (hd : 79∣a) : False := by
  exact index79 X hd

private theorem cut83 (hd : 83∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([11,43,11953]:List ℕ)) (index83 X hd)

private theorem cut89 (hd : 89∣a) : False := by
  have g1 : Signal n 2 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 := X.seed hd (by decide) (by decide +kernel)
  have g2 : Signal n 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 2339 := X.step g1 CutPrimes.p8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2339:ℕ)≠5) (X.colored_q g2 CutPrimes.p2339 (by decide) (by decide) (by decide) (by decide))

private theorem cut97 (hd : 97∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([25507121]:List ℕ)) (index97 X hd)

private theorem cut101 (hd : 101∣a) : False := by
  exact wrong_divisor (K:=4126631533969610752526181761) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut103 (hd : 103∣a) : False := by
  exact index103 X hd

private theorem cut107 (hd : 107∣a) : False := by
  exact wrong_divisor (K:=4209809) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut109 (hd : 109∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([598193]:List ℕ)) (index109 X hd)

private theorem cut113 (hd : 113∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([9041]:List ℕ)) (index113 X hd)

private theorem cut127 (hd : 127∣a) : False := by
  exact wrong_divisor (K:=17664039857) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut131 (hd : 131∣a) : False := by
  exact wrong_divisor (K:=1271332666556177) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut137 (hd : 137∣a) : False := by
  exact wrong_divisor (K:=15164972751718165538717288739219937057169) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut139 (hd : 139∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([6673]:List ℕ)) (index139 X hd)

private theorem cut149 (hd : 149∣a) : False := by
  have g1 : Signal n 2 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 := X.seed hd (by decide) (by decide +kernel)
  have g2 : Signal n 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 83 := X.step g1 CutPrimes.p15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (83:ℕ)≠5) (X.colored_q g2 Certs.pr83 (by decide) (by decide) (by decide) (by decide))

private theorem cut151 (hd : 151∣a) : False := by
  exact wrong_divisor (K:=2417) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut157 (hd : 157∣a) : False := by
  exact wrong_divisor (K:=118528721) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut163 (hd : 163∣a) : False := by
  exact index163 X hd

private theorem cut167 (phase : padicValNat 2 (n.factorization 17)=1) (hd : 167∣a) : False := by
  have g1 : Signal n 2 482851777 := X.seed hd (by decide) (by decide +kernel)
  have g2 : Signal n 482851777 241425889 := X.step g1 CutPrimes.p482851777 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 241425889 5 := X.step g2 CutPrimes.p241425889 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g3 (by decide) Certs.pr5 (by decide) (by decide) (by decide)

private theorem cut173 (hd : 173∣a) : False := by
  have g1 : Signal n 2 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 := X.seed hd (by decide) (by decide +kernel)
  have g2 : Signal n 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 11 := X.step g1 CutPrimes.p1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (11:ℕ)≠5) (X.colored_q g2 Certs.pr11 (by decide) (by decide) (by decide) (by decide))

private theorem cut179 (hd : 179∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([11,43,94513]:List ℕ)) (index179 X hd)

private theorem cut181 (hd : 181∣a) : False := by
  exact index181 X hd

private theorem cut191 (hd : 191∣a) : False := by
  exact wrong_divisor (K:=264476244523458034906978299417485309897059948654792106081) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut193 (hd : 193∣a) : False := by
  exact wrong_divisor (K:=61138085212831760012082560001130966245067663049594184076112874904437731971413080237731822785297556226950049) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut197 (hd : 197∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([72497]:List ℕ)) (index197 X hd)

private theorem cut199 (hd : 199∣a) : False := by
  exact wrong_divisor (K:=8214796852906477415899530941807101361) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut211 (hd : 211∣a) : False := by
  exact wrong_divisor (K:=91185761) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut223 (hd : 223∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([133801,267601]:List ℕ)) (index223 X hd)

private theorem cut227 (hd : 227∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([83537]:List ℕ)) (index227 X hd)

private theorem cut229 (hd : 229∣a) : False := by
  exact wrong_divisor (K:=9176027840820822557769652003161198049458738352529) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut233 (hd : 233∣a) : False := by
  exact (by decide +kernel : ¬(29:ℕ)∈([11,43,74561]:List ℕ)) (index233 X hd)

private theorem cut239 (hd : 239∣a) : False := by
  exact wrong_divisor (K:=765459043457) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut241 (hd : 241∣a) : False := by
  exact wrong_divisor (K:=1602657713) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem no_small_prime (phase : padicValNat 2 (n.factorization 17)=1) (p : ℕ) (pp : p.Prime)
    (p2 : p≠2) (lt : p<251) : ¬p∣a := by
  have list_all : ∀i:Fin 251, i.val.Prime → i.val≠2 → i.val∈([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241]:List ℕ) := by decide +kernel
  have inside := list_all ⟨p,lt⟩ pp p2
  change p∈([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241]:List ℕ) at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut3 X
  · exact cut5 X phase
  · exact cut7 X
  · exact cut11 X
  · exact cut13 X
  · exact cut17 X
  · exact cut19 X
  · exact cut23 X
  · exact cut29 X
  · exact cut31 X
  · exact cut37 X
  · exact cut41 X
  · exact cut43 X
  · exact cut47 X
  · exact cut53 X phase
  · exact cut59 X
  · exact cut61 X
  · exact cut67 X
  · exact cut71 X
  · exact cut73 X
  · exact cut79 X
  · exact cut83 X
  · exact cut89 X
  · exact cut97 X
  · exact cut101 X
  · exact cut103 X
  · exact cut107 X
  · exact cut109 X
  · exact cut113 X
  · exact cut127 X
  · exact cut131 X
  · exact cut137 X
  · exact cut139 X
  · exact cut149 X
  · exact cut151 X
  · exact cut157 X
  · exact cut163 X
  · exact cut167 X phase
  · exact cut173 X
  · exact cut179 X
  · exact cut181 X
  · exact cut191 X
  · exact cut193 X
  · exact cut197 X
  · exact cut199 X
  · exact cut211 X
  · exact cut223 X
  · exact cut227 X
  · exact cut229 X
  · exact cut233 X
  · exact cut239 X
  · exact cut241 X

theorem fixed_index_floor (phase : padicValNat 2 (n.factorization 17)=1) (e5 : n.factorization 5=1)
    (more : ∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ)) : 1004≤a := by
  have lower := exp_five X e5 more
  have am := X.residue
  have tpos : 0<a/4 := by omega
  obtain ⟨p,pp,pdv⟩ := Nat.exists_prime_and_dvd (by omega : a/4≠1)
  have p2 : p≠2 := by rintro rfl; omega
  have pl : p≤a/4 := Nat.le_of_dvd tpos pdv
  have bound : 251≤p := by
    by_contra bad
    apply no_small_prime X phase p pp p2 (by omega)
    exact (show a=4*(a/4) by omega) ▸ dvd_mul_of_dvd_right pdv 4
  omega



theorem prime_index_or_large (phase : padicValNat 2 (n.factorization 17)=1) (lower : 1004≤a) :
    (a/4).Prime ∨ 252004≤a := by
  by_cases prime : (a/4).Prime
  · exact Or.inl prime
  right
  let p := (a/4).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : a/4≠1)
  have dv : p∣a/4 := Nat.minFac_dvd _
  have phase2 := X.residue
  have p2 : p≠2 := by rintro h; rw [h] at dv; omega
  have low : 251≤p := by
    by_contra bad
    apply no_small_prime X phase p pp p2 (by omega)
    exact (show a=4*(a/4) by omega) ▸ dvd_mul_of_dvd_right dv 4
  have sq : 251^2≤a/4 := (Nat.pow_le_pow_left low 2).trans (Nat.minFac_sq_le_self (by omega) prime)
  omega

omit X in
/-- Direct specialization of the witness clause in the fixed-pair reduction. -/
theorem index_from_original {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (support : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (e5 : n.factorization 5=1)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5)
    (a5 : ¬5∣padicValNat 2 n)
    (more : ∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧
      r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c)) :
    1004≤padicValNat 2 n := by
  obtain ⟨r,rm,out,_,_,_⟩ := more 17 (by decide)
  exact fixed_index_floor
    (⟨perfect,rfl,ha,support,e3,by decide,uniq,fun _ => a5⟩ : TwoData n (padicValNat 2 n) 5 29)
    phase e5 ⟨r,rm,out⟩

#print axioms index_from_original


end OMA.Fresh0510.FixedCutoff
