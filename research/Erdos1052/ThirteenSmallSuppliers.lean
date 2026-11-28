import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-!
# The small residual support and its forced large supplier for Erdős 1052

For a unitary-perfect number in the exponent-thirteen branch with 11 present,
at least one of 23, 31 or 47 occurs. The initial saturation uses @npnelson’s
#41677. Sharpened Graham weights and a finite list of successor restrictions
prove the three-way statement. For these choices, the inherited exclusions at
periods 2, 34 and 35 force a chain of at most two steps to a prime at least 367.
-/

/- Canonical exponent-13 remainder for the branch containing 11. The forced
chain and its numerical cancellation are adapted from npnelson's #41677,
`OMA.E1052.Thirteen.saturated`. Retaining the concrete remainder before
existential elimination also proves membership of 11. -/
namespace ThirteenEleven

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

private theorem forced_in_kernel {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) : ({5,7,13,17,19,103,617,398581} : Finset ℕ) ⊆ P := by
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have p398581 := seed 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p19 := child 19 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p617 := child 617 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p103 := child 103 (by norm_num) (by decide) (by decide) _ p617 (by decide)
  have p13 := child 13 (by norm_num) (by decide) (by decide) _ p103 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p13 (by decide)
  have p5 := child 5 (by norm_num) (by decide) (by decide) _ p19 (by decide)
  simp [insert_subset_iff, *]

theorem saturated_with_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) (h11 : 11 ∣ n) :
    ∃ R : Finset ℕ, R ⊆ n.primeFactors ∧ 11 ∈ R ∧
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
      ((2^(padicValNat 2 n)+1)*2^15*∏ p ∈ R,(p+1) = 2^(padicValNat 2 n+1)*3^9*∏ p ∈ R,p) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  let forced : Finset ℕ := {5,7,13,17,19,103,617,398581}
  have sub : forced ⊆ _ := forced_in_kernel hP bal
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ forced
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 forced := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^15*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*3^9*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ forced,(p+1)) = 6197424864583680 := by decide +kernel
    have den : (∏ p ∈ forced,p) = 3722655948517415 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^13)*((∏ p ∈ R,(p+1))*6197424864583680) =
      2^(padicValNat 2 n+1)*3^13*((∏ p ∈ R,p)*3722655948517415) at bal
    nlinarith only [bal]
  have keep : 11 ∈ R := by
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,?_⟩,by decide⟩,by decide⟩
    exact Nat.mem_primeFactors.mpr ⟨by norm_num,h11,hn0⟩
  exact ⟨R,fun _ hp => mem_of_mem_erase (mem_filter.mp (sdiff_subset hp)).1,keep,hR,E⟩

theorem stripped {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) (h11 : 11 ∣ n) :
    ∃ T : Finset ℕ, T ⊆ n.primeFactors ∧
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,13,17,19,103,617,398581} : Finset ℕ)) ∧
      (2^(padicValNat 2 n)+1)*2^17*(∏ p ∈ T,(p+1)) =
        2^(padicValNat 2 n+1)*(3^8*11)*(∏ p ∈ T,p) := by
  obtain ⟨R,sub,keep,primes,E⟩ := saturated_with_eleven hn unique he h11
  refine ⟨R.erase 11,(erase_subset 11 R).trans sub,?_,?_⟩
  · intro p hp
    obtain ⟨diff,mem⟩ := mem_erase.mp hp
    obtain ⟨prime,odd,avoid⟩ := primes p mem
    refine ⟨prime,odd,?_⟩
    simp only [mem_insert,mem_singleton] at avoid ⊢
    tauto
  · have shifted := mul_prod_erase R (fun p : ℕ => p+1) keep
    have den := mul_prod_erase R (fun p : ℕ => p) keep
    rw [← shifted,← den] at E
    nlinarith only [E]

theorem valuation_at {R : Finset ℕ} {a : ℕ} (hr : ∀ p∈R, p.Prime)
    (bal : (2^a+1)*2^17*(∏ p∈R,(p+1))=2^(a+1)*(3^8*11)*(∏ p∈R,p)) (r : ℕ) :
    (2^a+1).factorization r + (if r=2 then 17 else 0) + (∑ p∈R,(p+1).factorization r) =
    (if r=2 then a+1 else 0) + (if r=3 then 8 else 0) + (if r=11 then 1 else 0) +
    (if r∈R then 1 else 0) := by
  have den : (∏ p∈R,p) ≠ 0 := (Finset.prod_pos fun p h => (hr p h).pos).ne'
  have num : (∏ p∈R,(p+1)) ≠ 0 := (Finset.prod_pos fun p _ => Nat.succ_pos p).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul (a:=(2^a+1)*2^17) (by positivity) num,
      Nat.factorization_mul (a:=2^(a+1)*(3^8*11)) (by positivity) den,
      Nat.factorization_mul (a:=2^a+1) (by positivity) (by positivity),
      Nat.factorization_mul (a:=2^(a+1)) (by positivity) (by positivity),
      Nat.factorization_mul (a:=3^8) (by decide) (by decide),
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (hr p h).ne_zero),
      Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow,
      Nat.prime_three.factorization_pow,(by norm_num : Nat.Prime 11).factorization] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑ p∈R, p.factorization r) = if r∈R then 1 else 0 := by
    calc (∑ p∈R, p.factorization r) = ∑ p∈R, (if p=r then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(hr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,add_assoc,eq_comm] using values

theorem valuations {T : Finset ℕ} {a : ℕ}
    (prime : ∀ p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠11)
    (E : (2^a+1)*2^17*(∏ p∈T,(p+1))=2^(a+1)*(3^8*11)*(∏ p∈T,p)) :
    a = 16 + (∑ p∈T,(p+1).factorization 2) ∧
    (2^a+1).factorization 3 + (∑ p∈T,(p+1).factorization 3) = 8 ∧
    (2^a+1).factorization 11 + (∑ p∈T,(p+1).factorization 11) = 1 := by
  have V := valuation_at (fun q h => (prime q h).1) E
  have n2 : 2 ∉ T := fun h => (prime 2 h).2.1 rfl
  have n3 : 3 ∉ T := fun h => (prime 3 h).2.2.1 rfl
  have n11 : 11 ∉ T := fun h => (prime 11 h).2.2.2 rfl
  have v2 := V 2
  have v3 := V 3
  have v11 := V 11
  norm_num [n2] at v2
  norm_num [n3] at v3
  norm_num [n11] at v11
  have pos : 0 < a := by omega
  have zero : (2^a+1).factorization 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun h => (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 pos.ne')).mp h)
  exact ⟨by omega,v3,v11⟩

end ThirteenEleven

/- The saturated equation is due to npnelson (#41677). Three levels of
Graham predecessors suffice to remove 43 as a separate residual option.
The finite certificate checks the predecessor weights with kernel arithmetic. -/
namespace OMA.E1052.Thirteen
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti one_add_le_B step_ge)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen mersenne_bound zleaf_form)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem residual_three {a : ℕ} {R : Finset ℕ} (ha : 14 ≤ a)
    (primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (balance : (2^a+1)*2^15*(∏ p ∈ R, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ R, p))
    (budget : (∑ p ∈ R, (p+1).factorization 3) ≤ 9) :
    23 ∈ R ∨ 31 ∈ R ∨ 47 ∈ R := by
  classical
  let ratio (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)
  let weight (p : ℕ) : ℚ :=
    if p = 11 then 22427/20000 else
    if p = 43 then 10279041/10000000 else
    if p = 53 then 2566337/2500000 else
    if p = 71 then 254717/250000 else
    if p = 107 then 81/80 else
    if p = 127 then 10093459/10000000 else
    if p = 191 then 1257093/1250000 else
    if p = 211 then 629703/625000 else
    if p = 257 then 5022713/5000000 else
    if p = 283 then 1004717/1000000 else
    if p = 383 then 627451/625000 else
    if p = 421 then 10027723/10000000 else
    if p = 761 then 10014603/10000000 else ratio p
  let cut (p : ℕ) : ℕ :=
    if p = 11 then 73 else
    if p = 43 then 442 else
    if p = 53 then 267 else
    if p = 71 then 425 else
    if p = 107 then 641 else
    if p = 127 then 1371 else
    if p = 191 then 4583 else
    if p = 211 then 723 else
    if p = 257 then 3083 else
    if p = 283 then 1697 else
    if p = 383 then 1531 else
    if p = 421 then 5051 else
    if p = 761 then 13696 else 2
  let special : Finset ℕ := {11,43,53,71,107,127,191,211,257,283,383,421,761}
  let slope : ℚ := 251/250
  let bonus (p : ℕ) : ℚ :=
    if p = 11 then 1116883/1000000 else
    if p = 53 then 1014315/1000000 else
    if p = 71 then 1010766/1000000 else
    if p = 107 then 1000447/1000000 else
    if p = 191 then 1001668/1000000 else 1
  have generic {c : ℕ} (hc : c ∉ special) : weight c = ratio c := by
    simp only [special, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨h11,h43,h53,h71,h107,h127,h191,h211,h257,h283,h383,h421,h761⟩ := hc
    simp [weight, h11, h43, h53, h71, h107, h127, h191, h211, h257, h283, h383, h421, h761]
  have wb {p : ℕ} (hp : p.Prime) :
      1 + 1/(p:ℚ) ≤ weight p ∧ weight p ≤ ratio p := by
    by_cases hs : p ∈ special
    · simp only [special, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals norm_num [weight, ratio]
    · rw [generic hs]
      exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  have bonus_one (p : ℕ) : 1 ≤ bonus p := by
    unfold bonus
    split_ifs <;> norm_num

  have small_leaf_certificate :
      ∀ k : Fin 10, ∀ j : Fin 7, 0 < k.val → 0 < j.val →
      let q := 2^k.val * 3^j.val - 1
      q < 501 → q.Prime → q ∉ ({5,17,23,47} : Finset ℕ) →
      weight q ≤ bonus q * slope^j.val := by
    dsimp [weight, ratio, bonus, slope]
    decide +kernel

  have leaf_ratio {q k j : ℕ} (hq : q.Prime) (avoid : q ∉ ({5,17,23,47} : Finset ℕ))
      (hk : 1 ≤ k) (hj : 1 ≤ j) (eq : q+1 = 2^k * 3^j) :
      weight q ≤ bonus q * slope^((q+1).factorization 3) := by
    have jle : j ≤ (q+1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (eq ▸ dvd_mul_left _ _)
    have sm : weight q ≤ bonus q * slope^j := by
      by_cases low : q < 501
      · have hk' : k < 10 := by
          by_contra! h
          have a := Nat.pow_le_pow_right (by decide : 0 < 2) h
          have b : 2^k ≤ 2^k * 3^j := Nat.le_mul_of_pos_right _ (by positivity)
          omega
        have hj' : j < 7 := by
          by_contra! h
          have a := Nat.pow_le_pow_right (by decide : 0 < 3) h
          have b : 3^j ≤ 2^k * 3^j := Nat.le_mul_of_pos_left _ (by positivity)
          omega
        have h := small_leaf_certificate ⟨k,hk'⟩ ⟨j,hj'⟩ hk hj
        simpa only [← eq, Nat.add_sub_cancel] using h
          (by simpa only [← eq, Nat.add_sub_cancel] using low)
          (by simpa only [← eq, Nat.add_sub_cancel] using hq)
          (by simpa only [← eq, Nat.add_sub_cancel] using avoid)
      · have b := B_anti (by decide : 2 ≤ 501) (by omega : 501 ≤ q)
        calc weight q ≤ ratio q := (wb hq).2
             _ ≤ slope := b.trans_eq (by norm_num [slope])
             _ ≤ slope^j := by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ slope) hj
             _ ≤ bonus q * slope^j := le_mul_of_one_le_left (by positivity) (bonus_one q)
    exact sm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : 1 ≤ slope) jle) (by linarith [bonus_one q]))

  have bonus_product (S : Finset ℕ) :
      (∏ q ∈ S, bonus q) ≤ (1116883/1000000)*(1014315/1000000)*(1010766/1000000)*(1000447/1000000)*(1001668/1000000) := by
    let T : Finset ℕ := {11,53,71,107,191}
    have keep : (∏ q ∈ S ∩ T, bonus q) = ∏ q ∈ S, bonus q := by
      refine Finset.prod_subset Finset.inter_subset_left ?_
      intro q hS hnot
      have outside : q ∉ T := fun h => hnot (Finset.mem_inter.mpr ⟨hS,h⟩)
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at outside
      simp [bonus, outside.1, outside.2.1, outside.2.2.1, outside.2.2.2.1, outside.2.2.2.2]
    rw [← keep]
    apply (Finset.prod_le_prod_of_subset_of_one_le (f := bonus) Finset.inter_subset_right
      (fun q _ => (by linarith [bonus_one q] : 0 ≤ bonus q)) (fun q _ _ => bonus_one q)).trans
    norm_num [T, Finset.prod_insert, bonus]

  by_contra! absent
  have hprime (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 := ⟨(primes p hp).1,(primes p hp).2.1⟩
  have avoid (p : ℕ) (hp : p ∈ R) : p ∉ ({5,17,23,47} : Finset ℕ) := by
    have exc := (primes p hp).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at exc ⊢
    exact ⟨exc.2.1, exc.2.2.2.2.1, fun e => absent.1 (e ▸ hp), fun e => absent.2.2 (e ▸ hp)⟩
  have cut_bounds {c : ℕ} (hc : c ∈ special) :
      2 ≤ cut c ∧ cut c < c*26 ∧
      (1+1/(c:ℚ))*(((cut c:ℚ)+1)/((cut c:ℚ)-1)) ≤ weight c := by
    simp only [special, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [cut, weight, ratio]
  let exceptions : Finset (ℕ × ℕ) := {(11,43),(43,257),(53,211),(71,283),(127,761),(211,421)}
  have near_cases {c : ℕ} (hc : c ∈ special) : ∀ i : Fin 26, let p := c*i.val-1
      p < cut c → (11 ∣ p+1 → c ≤ 11) → p.Prime → (c,p) ∈ exceptions := by
    simp only [special, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have near_weight {c p : ℕ} (edge : (c,p) ∈ exceptions) :
      (1+1/(c:ℚ))*weight p ≤ weight c := by
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at edge
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals norm_num [weight, ratio]
  obtain ⟨L, sub, leaf, mass⟩ := master_gen (N := {3}) (K := 3^9) (K' := 2^15) hprime
    (fun q hq hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      (hq.dvd_of_dvd_pow hd))) (by decide) balance weight
    (fun p hp => wb (hprime p hp).1) (by
      intro p hp c _ hdvd hmin hne
      have prime := (hprime p hp).1
      have upper := (wb prime).2
      by_cases hc : c ∈ special
      · obtain ⟨h2,h26,hbound⟩ := cut_bounds hc
        by_cases far : cut c ≤ p
        · exact step_ge h2 far upper hbound
        obtain ⟨k,hk⟩ := hdvd
        have small : k < 26 := by
          by_contra! larger
          have := Nat.mul_le_mul_left c larger
          omega
        have pv : c*k-1 = p := by omega
        have l := near_cases hc ⟨k,small⟩
        dsimp only at l
        rw [pv] at l
        exact near_weight (l (by omega) (fun h => hmin 11 (by decide) (by decide) (by decide) h) prime)
      · exact (hne (generic hc)).elim)
  let M := L.filter (fun q => ∃ j : ℕ, q+1 = 2^j)
  let U := L.filter (fun q => ¬∃ j : ℕ, q+1 = 2^j)
  let mw (q : ℕ) : ℚ := if q ∈ ({3,7,31} : Finset ℕ) then 1 else weight q
  have mval {q : ℕ} (hq : q ∈ M) : mw q = weight q := by
    have hr := sub (Finset.mem_filter.mp hq).1
    have exc := (primes q hr).2.2
    have hn31 : q ≠ 31 := fun e => absent.2.1 (e ▸ hr)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at exc
    simp [mw, exc.1, exc.2.2.1, hn31]
  have wpos (q : ℕ) (hq : q ∈ R) : 0 < weight q := lt_of_lt_of_le (by positivity) (wb (hprime q hq).1).1
  have mers_w : (∏ q ∈ M, weight q) ≤ (10093459/10000000)*(2048/2047) := by
    rw [← Finset.prod_congr rfl (fun q hq => mval hq)]
    have b := mersenne_bound mw M
      (fun q hq => (hprime q (sub (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => by
        rw [mval hq]
        exact ⟨wpos q (sub (Finset.mem_filter.mp hq).1), (wb (hprime q (sub (Finset.mem_filter.mp hq).1)).1).2⟩)
      (by norm_num [mw, weight, ratio])
    norm_num [mw, weight, ratio] at b ⊢
    exact b
  have smooth :
      (∏ q ∈ U, weight q) ≤ (1116883/1000000)*(1014315/1000000)*(1010766/1000000)*(1000447/1000000)*(1001668/1000000)*slope^9 := by
    have us : U ⊆ R := (Finset.filter_subset ..).trans sub
    calc
      (∏ q ∈ U, weight q) ≤ ∏ q ∈ U, (bonus q * slope^((q+1).factorization 3)) := by
        apply Finset.prod_le_prod (fun q hq => (wpos q (us hq)).le)
        intro q hq
        obtain ⟨hqL, hm⟩ := Finset.mem_filter.mp hq
        obtain ⟨k,j,hk,hj,eq⟩ := zleaf_form Nat.prime_three (by decide)
          (hprime q (us hq)).1 (hprime q (us hq)).2 (leaf q hqL) hm
        exact leaf_ratio (hprime q (us hq)).1 (avoid q (us hq)) hk hj eq
      _ = (∏ q ∈ U, bonus q) * slope^(∑ q ∈ U, (q+1).factorization 3) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul (bonus_product _) (pow_le_pow_right₀ (by norm_num : 1 ≤ slope)
        ((Finset.sum_le_sum_of_subset us).trans budget)) (by positivity) (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ j : ℕ, q+1 = 2^j) weight] at mass
  have total := mul_le_mul mers_w smooth
    (Finset.prod_nonneg (fun q hq => (wpos q (sub (Finset.mem_filter.mp hq).1)).le)) (by norm_num)
  have pow : (2:ℚ)^14 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have upper := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^14) pow
  have sz := mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_left upper 1)
    (by norm_num : (0:ℚ) ≤ ((2^15:ℕ):ℚ)/(3^9:ℕ))) total
    (mul_nonneg (Finset.prod_nonneg fun q hq => (wpos q (sub (Finset.mem_filter.mp hq).1)).le)
      (Finset.prod_nonneg fun q hq => (wpos q (sub (Finset.mem_filter.mp hq).1)).le))
    (by norm_num)
  rw [add_comm (1 / (2:ℚ)^a) 1] at sz
  have impossible := mass.trans sz
  norm_num [slope] at impossible


end OMA.E1052.Thirteen

/- Apply the three-prime alternative using just the saturated equation.
The valuation estimates used here are adapted from npnelson’s #41677. -/
namespace OMA.E1052.Thirteen
open Finset

private theorem triple_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^15*∏ p ∈ R,(p+1) = 2^(a+1)*3^9*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 9 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*3^9*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
  have hnq (p : ℕ) (hp : p ∈ R) := (hR p hp).1.ne_zero
  have hnp : (∏ p ∈ R,p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd (p : ℕ) (_ : p ∈ R) : p+1 ≠ 0 := by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ R) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hR q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hz : ∑ q ∈ R, q.factorization 3 = 0 := sum_eq_zero hq0
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, Nat.factorization_pow_self Nat.prime_three, htwo, hz] at v
  simpa using v

theorem residual_three_from_balance {a : ℕ} {R : Finset ℕ}
    (primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (balance : (2^a+1)*2^15*(∏ p ∈ R, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ R, p)) :
    23 ∈ R ∨ 31 ∈ R ∨ 47 ∈ R := by
  have hd : 2^15 ∣ 2^(a+1)*3^9*∏ q ∈ R, q := by
    rw [← balance]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hnq (q : ℕ) (hq : q ∈ R) := (primes q hq).1.ne_zero
  have hnp : (∏ q ∈ R, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by norm_num : 2^15 ≠ 0) (by positivity)).mpr hd 2
  have hz : ∑ q ∈ R, q.factorization 2 = 0 := Finset.sum_eq_zero fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (primes q hq).2.1
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (primes q hq).1).mp hd).symm)
  have h3 : (3^9).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, Nat.factorization_pow_self Nat.prime_two, hz, h3] at v
  refine residual_three (by omega) primes balance (triple_three_budget ?_ balance)
  intro p hp
  exact ⟨(primes p hp).1, fun e => (primes p hp).2.2 (Finset.mem_insert.mpr (Or.inl e))⟩

end OMA.E1052.Thirteen

/- Lift the three residual primes back to the integer in the 11-divisible branch. -/
namespace OMA.E1052.Thirteen

theorem eleven_branch_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) (hd : 11 ∣ n) :
    23 ∣ n ∨ 31 ∣ n ∨ 47 ∣ n := by
  obtain ⟨R,sub,_,primes,balance⟩ := ThirteenEleven.saturated_with_eleven hn unique he hd
  rcases residual_three_from_balance primes balance with h | h | h
  · exact Or.inl (Nat.dvd_of_mem_primeFactors (sub h))
  · exact Or.inr (Or.inl (Nat.dvd_of_mem_primeFactors (sub h)))
  · exact Or.inr (Or.inr (Nat.dvd_of_mem_primeFactors (sub h)))

end OMA.E1052.Thirteen

/- Supplier alternatives for the four indispensable residual candidates. -/
namespace OMA.E1052.Thirteen
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

private theorem supplier_cycle {a q d : ℕ} (dpos : 0 < d) (hcyc : 2^d ≡ 1 [MOD q])
    (small : ∀ i : Fin d, q ∣ 2^i.val+1 → q=43 ∧ d=14 ∧ i.val=7)
    (hd : q ∣ 2^a+1) : q=43 ∧ a%14=7 := by
  have cycle : 2^a ≡ 2^(a%d) [MOD q] := by
    calc 2^a = (2^d)^(a/d)*2^(a%d) := by rw [← pow_mul,← pow_add,Nat.div_add_mod]
         _ ≡ 1^(a/d)*2^(a%d) [MOD q] := (hcyc.pow _).mul_right _
         _ = _ := by simp
  obtain ⟨h1,rfl,h7⟩ := small ⟨a%d,Nat.mod_lt _ dpos⟩
    (Nat.modEq_zero_iff_dvd.mp ((cycle.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  exact ⟨h1,h7⟩

/-- The next admissible suppliers of the four residual primes, including
the sole possible way one of these four can originate in the two-power. -/
theorem residual_four_suppliers {a q m b : ℕ} {R : Finset ℕ}
    (primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (balance : (2^a+1)*2^15*(∏ p ∈ R, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ R, p))
    (hq : q ∈ R) (prof : (q,m,b) ∈ ({(23,137,367),(31,61,557),(43,257,773),(47,281,563)} :
      Finset (ℕ × ℕ × ℕ))) :
    (q = 43 ∧ a % 14 = 7) ∨ ∃ p ∈ R, q ∣ p+1 ∧ (p=m ∨ b ≤ p) ∧
      ∀ t ∈ R, q ∣ t+1 → t=p := by
  have hpR (p : ℕ) (hp : p ∈ R) := (primes p hp).1
  obtain ⟨child,_,uniq,_,_,_,_,_⟩ := facts (N := {3})
    (fun p hp => ⟨hpR p hp,(primes p hp).2.1⟩)
    (fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))) balance
  have pprime := hpR q hq
  have q2 := (primes q hq).2.1
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at prof
  have q3 : q ∉ ({3} : Finset ℕ) := by
    rcases prof with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  by_cases seed : q ∣ 2^a+1
  · left
    rcases prof with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact supplier_cycle (d:=11) (by decide) (by decide) (by decide +kernel) seed
    · exact supplier_cycle (d:=5) (by decide) (by decide) (by decide +kernel) seed
    · exact supplier_cycle (d:=14) (by decide) (by decide) (by decide +kernel) seed
    · exact supplier_cycle (d:=23) (by decide) (by decide) (by decide +kernel) seed
  right
  have hd : q ∣ (2^a+1)*2^15*∏ p∈R,(p+1) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) _
  have odd : ¬ q ∣ 2^15 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq pprime Nat.prime_two).mp (pprime.dvd_of_dvd_pow h))
  have product := (pprime.dvd_mul.mp hd).resolve_left (fun h => odd ((pprime.dvd_mul.mp h).resolve_left seed))
  obtain ⟨p,hp,hdiv⟩ := (Prime.dvd_finsetProd_iff pprime.prime _).mp product
  refine ⟨p,hp,hdiv,?_,fun t ht dh => uniq q pprime q2 q3 t ht p hp dh hdiv⟩
  by_cases big : b ≤ p
  · exact Or.inr big
  left
  have no5 : ¬5 ∣ p+1 := fun h => (primes 5 (child 5 (by decide) (by decide) (by decide) p hp h)).2.2 (by decide)
  have no7 : ¬7 ∣ p+1 := fun h => (primes 7 (child 7 (by decide) (by decide) (by decide) p hp h)).2.2 (by decide)
  have B : b ≤ q*20 := by
    rcases prof with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  have low : ∀ i : Fin 20, let z := q*i.val-1
      z.Prime → ¬5∣z+1 → ¬7∣z+1 → z < b → z=m := by
    rcases prof with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide +kernel
  obtain ⟨k,hk⟩ := hdiv
  have small : k < 20 := by
    by_contra! larger
    have := Nat.mul_le_mul_left q larger
    omega
  have pk : q*k-1 = p := by omega
  have h := low ⟨k,small⟩
  dsimp only at h
  rw [pk] at h
  exact h (hpR p hp) no5 no7 (by omega)

end OMA.E1052.Thirteen

/- The earlier exponent sieve rules out the three least possible
suppliers as seeds and forces a second prime along each such chain. -/
namespace OMA.E1052.Thirteen
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

private theorem second_source_phase {a q d k : ℕ} (dpos : 0 < d)
    (cycle : 2^d ≡ 1 [MOD q]) (res : ∀ i : Fin d, q ∣ 2^i.val+1 → i.val=k)
    (hd : q ∣ 2^a+1) : a%d=k := by
  have eq : 2^a ≡ 2^(a%d) [MOD q] := by
    calc 2^a = (2^d)^(a/d)*2^(a%d) := by rw [← pow_mul,← pow_add,Nat.div_add_mod]
         _ ≡ 1^(a/d)*2^(a%d) [MOD q] := (cycle.pow _).mul_right _
         _ = _ := by simp
  exact res ⟨a%d,Nat.mod_lt _ dpos⟩ (((eq.add_right 1).dvd_iff (dvd_refl q)).mp hd)

theorem residual_second_supplier {a q b : ℕ} {R : Finset ℕ}
    (primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*2^15*(∏ p ∈ R, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ R, p))
    (h2 : a%4 ≠ 2) (h34 : a%68 ≠ 34) (h35 : a%70 ≠ 35)
    (hq : q ∈ R) (prof : (q,b) ∈ ({(61,487),(137,547),(281,1123)} : Finset (ℕ × ℕ))) :
    ∃ p ∈ R, q ∣ p+1 ∧ b ≤ p ∧ ∀ t ∈ R, q ∣ t+1 → t=p := by
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := facts (N := {3}) primes
    (fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))) balance
  have pprime := (primes q hq).1
  have q2 := (primes q hq).2
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at prof
  have q3 : q ∉ ({3} : Finset ℕ) := by
    rcases prof with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have seed : ¬q ∣ 2^a+1 := by
    intro hd
    rcases prof with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h := second_source_phase (d:=60) (k:=30) (by decide) (by decide)
        (by decide +kernel) hd
      omega
    · exact h34 (second_source_phase (d:=68) (k:=34) (by decide) (by decide) (by decide +kernel) hd)
    · exact h35 (second_source_phase (d:=70) (k:=35) (by decide) (by decide) (by decide +kernel) hd)
  have hd : q ∣ (2^a+1)*2^15*∏ p∈R,(p+1) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) _
  have odd : ¬ q ∣ 2^15 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq pprime Nat.prime_two).mp (pprime.dvd_of_dvd_pow h))
  have product := (pprime.dvd_mul.mp hd).resolve_left (fun h => odd ((pprime.dvd_mul.mp h).resolve_left seed))
  obtain ⟨p,hp,hdiv⟩ := (Prime.dvd_finsetProd_iff pprime.prime _).mp product
  refine ⟨p,hp,hdiv,?_,fun t ht dh => uniq q pprime q2 q3 t ht p hp dh hdiv⟩
  by_contra! small
  have B : b ≤ q*8 := by
    rcases prof with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have low : ∀ i : Fin 8, let z := q*i.val-1
      z.Prime → b ≤ z := by
    rcases prof with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨k,hk⟩ := hdiv
  have hk8 : k < 8 := by
    by_contra! larger
    have := Nat.mul_le_mul_left q larger
    omega
  have pk : q*k-1 = p := by omega
  have l := low ⟨k,hk8⟩
  dsimp only at l
  rw [pk] at l
  exact (Nat.not_le_of_lt small) (l (primes p hp).1)

end OMA.E1052.Thirteen

/- A short prime chain in the saturated remainder under the existing exponent sieve. -/
namespace OMA.E1052.Thirteen
open Finset

theorem residual_large_supplier {a : ℕ} {R : Finset ℕ}
    (primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (balance : (2^a+1)*2^15*(∏ p ∈ R, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ R, p))
    (h2 : a%4 ≠ 2) (h34 : a%68 ≠ 34) (h35 : a%70 ≠ 35) :
    ∃ q ∈ ({23,31,47} : Finset ℕ), q ∈ R ∧
      ∃ p ∈ R, 367 ≤ p ∧ (q ∣ p+1 ∨ ∃ m ∈ R, q ∣ m+1 ∧ m ∣ p+1) := by
  have route {q m b z : ℕ} (hqs : q ∈ ({23,31,47} : Finset ℕ)) (hq : q ∈ R)
      (pr : (q,m,b) ∈ ({(23,137,367),(31,61,557),(43,257,773),(47,281,563)} : Finset (ℕ × ℕ × ℕ)))
      (pr₂ : (m,z) ∈ ({(61,487),(137,547),(281,1123)} : Finset (ℕ × ℕ)))
      (lb : 367 ≤ b) (lz : 367 ≤ z) :
      ∃ p ∈ R, 367 ≤ p ∧ (q ∣ p+1 ∨ ∃ m ∈ R, q ∣ m+1 ∧ m ∣ p+1) := by
    have nq : q ≠ 43 := by intro h; subst q; norm_num at hqs
    rcases residual_four_suppliers primes balance hq pr with ⟨h,_⟩ | ⟨p,hp,hd,hb,_⟩
    · exact (nq h).elim
    rcases hb with rfl | h
    · obtain ⟨t,ht,dt,bt,_⟩ := residual_second_supplier
        (fun c hc => ⟨(primes c hc).1,(primes c hc).2.1⟩) balance h2 h34 h35 hp pr₂
      exact ⟨t,ht,lz.trans bt,Or.inr ⟨_,hp,hd,dt⟩⟩
    · exact ⟨p,hp,lb.trans h,Or.inl hd⟩
  rcases residual_three_from_balance primes balance with h | h | h
  · refine ⟨23,by decide,h,?_⟩
    exact route (by decide) h (m:=137) (b:=367) (z:=547) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨31,by decide,h,?_⟩
    exact route (by decide) h (m:=61) (b:=557) (z:=487) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨47,by decide,h,?_⟩
    exact route (by decide) h (m:=281) (b:=563) (z:=1123) (by decide) (by decide) (by decide) (by decide)

end OMA.E1052.Thirteen

#print axioms OMA.E1052.Thirteen.eleven_branch_three

#print axioms OMA.E1052.Thirteen.residual_four_suppliers

#print axioms OMA.E1052.Thirteen.residual_large_supplier
