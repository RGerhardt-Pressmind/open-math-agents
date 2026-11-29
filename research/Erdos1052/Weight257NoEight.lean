import Weight257AllIndices

/-!
# The dyadic exponent eight is impossible when 257 is the repeated prime

The dyadic cost restricts the support to 3, 5, 7, 13 and one supplier q of
257. Their exact product equation is too small already when q is 256.
-/

namespace OMA.Weight257Eight
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem total_twos {a e : ℕ} {P : Finset ℕ} (apos : 0<a) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    a=∑p∈P,(p+1).factorization 2 := by
  have plus (p : ℕ) (_ : p∈P) : p+1≠0 := by omega
  have nz (p : ℕ) (h : p∈P) := (pr p h).1.ne_zero
  have off (p : ℕ) (h : p∈P) : p.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (pr p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p h).1).mp d).symm)
  have odd : (2^a+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 apos.ne')).mp h))
  have mod4 : 257^e %4=1 := by simpa [Nat.ModEq] using (show 257 ≡ 1 [MOD 4] by decide).pow e
  let z := 257^e / 4
  have split : 257^e+1=2*(2*z+1) := by dsimp [z]; omega
  have valuation : (257^e+1).factorization 2=1 := by
    rw [split,Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
      Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (show ¬2∣2*z+1 by omega)]
  have other : (257^e).factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (by decide : ¬2∣257) (Nat.prime_two.dvd_of_dvd_pow d))
  have val := congrArg (fun n : ℕ => n.factorization 2) bal
  change ((2^a+1)*(257^e+1)*(∏p∈P,(p+1))).factorization 2 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 2 at val
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_prod_apply plus,odd,valuation,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,other,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_prod_apply nz,sum_eq_zero off] at val
  omega

private theorem support_of_cost {P B : Finset ℕ} {f : ℕ → ℕ} (sub : B⊆P)
    (positive : ∀ p∈P,0<f p) (full : (∑ p∈P,f p)≤∑ p∈B,f p) : P=B := by
  apply Subset.antisymm ?_ sub
  intro p hp
  by_contra off
  have extra : insert p B ⊆ P := insert_subset_iff.mpr ⟨hp,sub⟩
  have larger := sum_le_sum_of_subset_of_nonneg (f:=f) extra (fun i _ _ => Nat.zero_le _)
  rw [sum_insert off] at larger
  have := positive p hp
  omega

private theorem product_gap {K q : ℕ} (k : 257≤K) (c : 256≤q) :
    257*(K+1)*(q+1) < 260*K*q := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le k
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le c
  rw [hx,hy]
  nlinarith only [Nat.zero_le x,Nat.zero_le y,Nat.zero_le (x*y)]

/-- Even multiplicity of 257 rules out dyadic exponent eight in the raw balance. -/
theorem eight_impossible {e : ℕ} {P : Finset ℕ} (ep : 0<e) (even : Even e)
    (pr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257) (m5 : 5∈P)
    (bal : (2^8+1)*(257^e+1)*(∏ p∈P,(p+1)) = 2^(8+1)*257^e*(∏ p∈P,p)) :
    False := by
  have simple := fun p hp => And.intro (pr p hp).1 (pr p hp).2.1
  have hK : ∀ c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,_⟩ := facts simple hK bal
  have m3 : 3∈P := child 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
  have swap := bal
  rw [Nat.add_comm (257^e) 1] at swap
  have m7 := Weight257Forest.seven_mem simple m5 (by decide : 8≤8) ep swap
  have alt := Weight257Profiles.thirteen_nineteen_or_thirtyone simple m5 (by decide : 8≤8) ep swap
  have weight := Weight257.total_weight ep pr bal (by decide +kernel)
  have ex : ∃ q∈P, 257∣q+1 := by
    by_contra! no
    have zero : (∑ p∈P,(p+1).factorization 257)=0 :=
      sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (no p hp))
    have em := Nat.even_iff.mp even
    omega
  obtain ⟨q,qm,qd⟩ := ex
  have qlo : 256≤q := by have := Nat.le_of_dvd (Nat.succ_pos _) qd; omega
  let f := fun p : ℕ => (p+1).factorization 2
  have positive (p : ℕ) (hp : p∈P) : 0<f p := by
    have odd := Nat.odd_iff.mp ((pr p hp).1.odd_of_ne_two (pr p hp).2.1)
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  have total : 8=∑p∈P,f p := total_twos (by decide) simple bal
  let B : Finset ℕ := {3,5,7}
  have bsub : B⊆P := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    obtain rfl | rfl | rfl := hp
    · exact m3
    · exact m5
    · exact m7
  have offq : q∉B := by simp only [B,mem_insert,mem_singleton,not_or]; omega
  let A := insert q B
  have asub : A⊆P := insert_subset_iff.mpr ⟨qm,bsub⟩
  have costA : (∑ p∈A,f p)=f q+6 := by
    rw [show A=insert q B by rfl,sum_insert offq]
    exact congrArg (f q + ·) (by decide +kernel : (∑ p∈B,f p)=6)
  have available {p : ℕ} (hp : p∈P) (off : p∉A) : f p≤1 := by
    have expanded : insert p A ⊆ P := insert_subset_iff.mpr ⟨hp,asub⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f:=f) expanded (fun x _ _ => Nat.zero_le _)
    rw [sum_insert off,costA,←total] at hle
    have := positive q qm
    omega
  have fresh {p : ℕ} (small : p<256) (miss : p∉B) : p∉A := by
    intro hp
    rcases mem_insert.mp hp with h | h
    · omega
    · exact miss h
  have off13 : 13∉A := fresh (by decide) (by decide)
  have m13 : 13∈P := by
    obtain h | h | h := alt
    · exact h
    · have lim := available h (fresh (by decide) (by decide))
      exact (by decide +kernel : ¬f 19≤1) lim |>.elim
    · have lim := available h (fresh (by decide) (by decide))
      exact (by decide +kernel : ¬f 31≤1) lim |>.elim
  have cover : P=insert 13 A := by
    apply support_of_cost (insert_subset_iff.mpr ⟨m13,asub⟩) positive
    rw [←total,sum_insert off13,costA,show f 13=1 by decide +kernel]
    have := positive q qm
    omega
  have exactEq : 257*(257^e+1)*(q+1)=260*(257^e)*q := by
    rw [cover,prod_insert off13,prod_insert off13] at bal
    simp only [A,prod_insert offq] at bal
    change (2^8+1)*(257^e+1)*((13+1)*((q+1)*(∏ p∈B,(p+1)))) =
      2^(8+1)*257^e*(13*(q*(∏ p∈B,p))) at bal
    rw [show (∏ p∈B,(p+1))=192 by decide +kernel,show (∏ p∈B,p)=105 by decide +kernel] at bal
    rw [show (2:ℕ)^8+1=257 by decide,show (2:ℕ)^(8+1)=512 by decide] at bal
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2688)
    calc
      _ = 257*(257^e+1)*((13+1)*((q+1)*192)) := by ring
      _ = 512*257^e*(13*(q*105)) := bal
      _ = _ := by ring
  have k : 257≤257^e := calc
    257 = (257:ℕ)^1 := by simp
    _ ≤ 257^e := Nat.pow_le_pow_right (by decide) ep
  exact (Nat.ne_of_lt (product_gap k qlo)) exactEq

/-- A unitary-perfect number in the repeated-257 case cannot have dyadic exponent eight. -/
theorem actual_ne_eight {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (even : Even (n.factorization 257)) (five : 5∣n) : padicValNat 2 n≠8 := by
  intro h
  obtain ⟨pr,m5,ep,bal⟩ := Weight257.original_balance perfect unique five
  rw [h] at bal
  exact eight_impossible ep even pr m5 bal

/-- Every index permitted by the two source equations is at least 178. -/
theorem companion_ge_178 (j : ℕ) :
    ∀ (a : ℕ) (X : Finset ℕ), let d := (257^j).log2
      a%16=8 → d≤a → (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) →
      (∃ (e j' : ℕ) (Y : Finset ℕ), 0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
        (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
        (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p)) →
      (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p) → 178≤j := by
  intro a X
  dsimp only
  intro ha da xp comp left
  by_contra! short
  obtain ⟨eq,_⟩ := Weight257Normal.companion_below j short a X ha da xp comp left
  obtain ⟨e,j',Y,ep,even,sum,dis,m5,yp,right⟩ := comp
  have bal := Weight257Transfer.global_of_sources da sum dis left right
  have pr (p : ℕ) (hp : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 :=
    (mem_union.mp hp).elim (xp p) (yp p)
  rw [eq] at bal
  exact eight_impossible ep even pr (mem_union.mpr m5) bal

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1
  (source_unique unique_allocation dyadic_index)

/-- The same lower bound follows from a global balance and an arbitrary dyadic source. -/
theorem global_ge_178 {a e : ℕ} {P : Finset ℕ} (ha : a%16=8) (ep : 0<e)
    (even : Even e) (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) (m5 : 5∈P)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    ∀ X⊆P, ∀ i j : ℕ, (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p) → 178≤j := by
  intro X hx i j bx
  obtain ⟨Z,hz,i0,j0,i1,j1,bz,by',hi,hj,_⟩ := unique_allocation pr bal
  have xp := fun p hp => pr p (hx hp)
  obtain ⟨ex,ei,ej⟩ := source_unique xp (fun p hp => pr p (hz hp)) bx bz
  subst Z
  subst i0
  subst j0
  have yp (p : ℕ) (hp : p∈P\X) := pr p (mem_sdiff.mp hp).1
  obtain ⟨da,ei,ei'⟩ := dyadic_index (fun p h => (xp p h).1.pos)
    (fun p h => (yp p h).1.pos) bx by' hi hj
  have dis : Disjoint X (P\X) := disjoint_left.mpr (fun _ hi ho => (mem_sdiff.mp ho).2 hi)
  have five : 5∈X ∨ 5∈P\X := by
    by_cases h : 5∈X
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨m5,h⟩)
  exact companion_ge_178 j a X ha da xp
    ⟨e,j1,P\X,ep,even,hj,dis,five,yp,by simpa only [ei'] using by'⟩
    (by simpa only [ei] using bx)

/-- In the original registered hypotheses, every admissible dyadic source has index at least 178. -/
theorem actual_ge_178 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
      padicValNat 2 n % 16=8 → Even (n.factorization 257) → 5∣n →
      let a := padicValNat 2 n
      let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
      ∀ X⊆P, ∀ i j : ℕ, (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p) → 178≤j := by
  intro n perfect unique ha even five
  obtain ⟨pr,m5,ep,bal⟩ := Weight257.original_balance perfect unique five
  exact global_ge_178 ha ep even pr m5 bal

/-- The source index and the prescribed residue give a uniform lower bound on the dyadic exponent. -/
theorem global_dyadic_lower {a e : ℕ} {P : Finset ℕ} (ha : a%16=8) (ep : 0<e)
    (even : Even e) (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) (m5 : 5∈P)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : 1432≤a := by
  obtain ⟨X,hx,i,j,_,_,left,_⟩ := unique_allocation pr bal
  have large := global_ge_178 ha ep even pr m5 bal X hx i j left
  have cost := (Weight257.dyadic_limits pr bal hx left).2
  omega

end OMA.Weight257Eight

