import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-!
# Collisions of the cofactor coprime to six

The cofactor obtained from a multiple of six by removing its powers of two and
three determines a unitary perfect number, except for the pair 60 and 90.
In particular the cofactor map is injective when 3 is repeated. This strengthens
the fixed-cofactor observation in @hkvst's Left to Solve note 209901. It uses
the unitary divisor product formula in the imported problem reduction.

Two-adic and three-adic valuations leave only two possible exponent pairs.
If both work, the equality of their abundancies forces 3^c-1 to divide
3^B+1. The resulting difference of two squares fixes both exponents.
-/

namespace RepeatedThree

lemma two_valuation_three_pow_add_one (e : ℕ) :
    (3^e+1).factorization 2 = 1+e%2 := by
  have mod8 (k : ℕ) : 3^k%8=if k%2=0 then 1 else 3 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod,ih]
      split_ifs <;> omega
  have hn : 3^e+1 ≠ 0 := by positivity
  have at2 (k : ℕ) := Nat.prime_two.pow_dvd_iff_le_factorization (k:=k) hn
  have hm := mod8 e
  split_ifs at hm with he
  · have h2 : (2:ℕ)^1 ∣ 3^e+1 := by norm_num; omega
    have h4 : ¬(2:ℕ)^2 ∣ 3^e+1 := by norm_num; omega
    have := (at2 1).mp h2
    have := mt (at2 2).mpr h4
    omega
  · have h4 : (2:ℕ)^2 ∣ 3^e+1 := by norm_num; omega
    have h8 : ¬(2:ℕ)^3 ∣ 3^e+1 := by norm_num; omega
    have := (at2 2).mp h4
    have := mt (at2 3).mpr h8
    omega

lemma pair_valuations {a e m U : ℕ} (ha : 0 < a) (he : 0 < e) (hm : 0 < m)
    (hc : m.Coprime 6) (hU : 0 < U)
    (E : (2^a+1)*(3^e+1)*U = 2*2^a*3^e*m) :
    a = U.factorization 2 + e%2 ∧ e = U.factorization 3 + (2^a+1).factorization 3 := by
  have m2 : ¬2 ∣ m := Nat.prime_two.coprime_iff_not_dvd.mp (hc.of_dvd_right (by decide : 2∣6)).symm
  have m3 : ¬3 ∣ m := Nat.prime_three.coprime_iff_not_dvd.mp (hc.of_dvd_right (by decide : 3∣6)).symm
  have hpow2 : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
  have hpow3 : 3 ∣ 3^e := dvd_pow_self 3 he.ne'
  have h2 : (2^a+1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have h3 : (3^e+1).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have both (p : ℕ) := congrArg (fun t : ℕ => t.factorization p) E
  have h := both 2
  have h' := both 3
  simp (disch := positivity) only [Nat.factorization_mul,Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,Finsupp.single_apply,
    Nat.factorization_eq_zero_of_not_dvd m2,Nat.factorization_eq_zero_of_not_dvd m3,h2,h3,
    two_valuation_three_pow_add_one,Nat.prime_two.factorization_self] at h h'
  norm_num at h h'
  omega

lemma pair_balance {a e m : ℕ} (ha : 0 < a) (he : 0 < e) (hm : 0 < m) (hc : m.Coprime 6)
    (h : Erdos1052.IsUnitaryPerfect (2^a*3^e*m)) :
    (2^a+1)*(3^e+1)*(∏ p ∈ m.primeFactors, (p^(m.factorization p)+1)) = 2*2^a*3^e*m := by
  have m2 : ¬2 ∣ m := Nat.prime_two.coprime_iff_not_dvd.mp (hc.of_dvd_right (by decide : 2∣6)).symm
  have m3 : ¬3 ∣ m := Nat.prime_three.coprime_iff_not_dvd.mp (hc.of_dvd_right (by decide : 3∣6)).symm
  have n2 : 2 ∉ m.primeFactors := fun h2 => m2 (Nat.dvd_of_mem_primeFactors h2)
  have n3 : 3 ∉ m.primeFactors := fun h3 => m3 (Nat.dvd_of_mem_primeFactors h3)
  have hset : (2^a*3^e*m).primeFactors = insert 2 (insert 3 m.primeFactors) := by
    rw [Nat.primeFactors_mul (by positivity) hm.ne',Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_prime_pow ha.ne' Nat.prime_two, Nat.primeFactors_prime_pow he.ne' Nat.prime_three]
    ext p
    simp
  have fac (p : ℕ) : (2^a*3^e*m).factorization p =
      (if 2=p then a else 0) + (if 3=p then e else 0) + m.factorization p := by
    simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply,
      Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,Finsupp.single_apply]
  have f2 : (2^a*3^e*m).factorization 2=a := by
    simp [fac,Nat.factorization_eq_zero_of_not_dvd m2]
  have f3 : (2^a*3^e*m).factorization 3=e := by
    simp [fac,Nat.factorization_eq_zero_of_not_dvd m3]
  have rest : (∏ p ∈ m.primeFactors, (1+p^(2^a*3^e*m).factorization p)) =
      ∏ p ∈ m.primeFactors, (p^(m.factorization p)+1) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : 2 ≠ p := fun eh => n2 (eh ▸ hp)
    have hp3 : 3 ≠ p := fun eh => n3 (eh ▸ hp)
    simp [fac,hp2,hp3,add_comm 1]
  have bal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul h
  rw [hset,Finset.prod_insert (by simp [n2]),Finset.prod_insert n3,f2,f3,rest] at bal
  simpa only [mul_assoc,add_comm 1] using bal

lemma exponents_over_cofactor {a e m : ℕ} (ha : 0 < a) (he : 0 < e) (hm : 0 < m)
    (hc : m.Coprime 6) (h : Erdos1052.IsUnitaryPerfect (2^a*3^e*m)) :
    let U := ∏ p ∈ m.primeFactors, (p^(m.factorization p)+1)
    a = U.factorization 2 + e%2 ∧ e = U.factorization 3 + (2^a+1).factorization 3 := by
  exact pair_valuations ha he hm hc (Finset.prod_pos (fun _ _ => by positivity))
    (pair_balance ha he hm hc h)

end RepeatedThree

namespace RepeatedThreeCollision

theorem pow_collision {a B c : ℕ} (hc : 0 < c) (hB : Odd B)
    (hdiv : 3^c ∣ 2^a+1)
    (hbal : 3^c*(3^B+1) = 2*(2^a+1)*(3^c-1)) :
    c = 1 ∧ a = 1 ∧ B = 1 := by
  obtain ⟨m,hm⟩ := hdiv
  have hcancel : 3^B+1 = (3^c-1)*(2*m) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) c)
    calc
      3^c*(3^B+1) = 2*(2^a+1)*(3^c-1) := hbal
      _ = 3^c*((3^c-1)*(2*m)) := by rw [hm]; ring
  have hminus : 3^c-1 ∣ 3^B+1 := ⟨2*m,hcancel⟩
  obtain ⟨k,hk⟩ := hB
  have hBform : B = 2*k+1 := by omega
  have hco : Odd c := by
    by_contra hn
    have heven : Even c := Nat.not_odd_iff_even.mp hn
    have hc2 : 2 ∣ c := even_iff_two_dvd.mp heven
    have h8 : 8 ∣ 3^B+1 :=
      (show 8 ∣ 3^c-1 from Nat.pow_sub_one_dvd_pow_sub_one 3 hc2).trans hminus
    have hmod : (3^2 : ℕ)^k ≡ 1 [MOD 8] := by
      simpa only [one_pow] using (show (3:ℕ)^2 ≡ 1 [MOD 8] by decide).pow k
    change (3^2 : ℕ)^k % 8 = 1 at hmod
    rw [hBform,pow_succ,pow_mul] at h8
    omega
  have hpowplus : 3^c-1 ∣ (3^c)^B+1 := by
    have h := hminus.trans (show 3^B+1 ∣ (3^B)^c+1 by
      simpa only [one_pow] using hco.nat_add_dvd_pow_add_pow (3^B) 1)
    simpa only [← pow_mul,Nat.mul_comm B c] using h
  have hpowminus : 3^c-1 ∣ (3^c)^B-1 := Nat.sub_one_dvd_pow_sub_one _ _
  have htwo : 3^c-1 ∣ 2 := by
    have hpp : 0 < (3^c : ℕ)^B := by positivity
    have hh := Nat.dvd_sub hpowplus hpowminus
    convert hh using 1; omega
  have hdle := Nat.le_of_dvd (by decide : 0 < 2) htwo
  have hc1 : c = 1 := by
    by_contra hne
    have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ c by omega)
    norm_num at hh
    omega
  subst c
  have hmain : 3^(B+1) = 2^(a+2)+1 := by
    rw [pow_succ, pow_add]
    norm_num at hbal ⊢
    omega
  let z := 3^(k+1)
  have hz3 : 3 ≤ z := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ k+1 by omega)
  have hsq : z^2 = 2^(a+2)+1 := by
    calc
      z^2 = 3^(B+1) := by dsimp [z]; rw [← pow_mul]; congr 1; omega
      _ = 2^(a+2)+1 := hmain
  have hprod : (z-1)*(z+1) = 2^(a+2) := by
    have hdiff : z-1+1 = z := by omega
    nlinarith only [hsq, congrArg (fun u : ℕ => u*(z+1)) hdiff]
  have hleft : z-1 ∣ 2^(a+2) := ⟨z+1,hprod.symm⟩
  have hright : z+1 ∣ 2^(a+2) := ⟨z-1,by rw [← hprod,Nat.mul_comm]⟩
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hleft
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hright
  have hz : z = 3 := by
    by_contra! hne
    have hi2 : 2 ≤ i := by
      by_contra! hlt
      interval_cases i <;> norm_num at hi <;> omega
    have hj2 : 2 ≤ j := by
      by_contra! hlt
      interval_cases j <;> norm_num at hj <;> omega
    have hd4l : 4 ∣ z-1 := hi ▸ pow_dvd_pow 2 hi2
    have hd4r : 4 ∣ z+1 := hj ▸ pow_dvd_pow 2 hj2
    omega
  have hke : k+1 = 1 := Nat.pow_right_injective (by decide : 2 ≤ 3) hz
  have hb1 : B = 1 := by omega
  rw [hb1] at hmain
  have hae : a+2 = 3 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    norm_num at hmain ⊢
    omega
  exact ⟨rfl,by omega,hb1⟩

end RepeatedThreeCollision

namespace RepeatedThree

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_primeFactors_pow_self)

theorem cofactor_eq_five {m : ℕ} (hm : 0 < m) (hc : m.Coprime 6)
    (h : 5*(∏ p ∈ m.primeFactors, (p^(m.factorization p)+1))=6*m) : m=5 := by
  have odd_m : Odd m := Nat.coprime_two_right.mp (hc.of_dvd_right (by decide : 2 ∣ 6))
  have one : m ≠ 1 := by rintro rfl; norm_num at h
  let q := m.minFac
  have hq : q ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime one,Nat.minFac_dvd m,hm.ne'⟩
  have even_factor (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p^(m.factorization p)+1 := by
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    have op : Odd p := Nat.coprime_two_right.mp ((hc.of_dvd_right (by decide : 2∣6)).of_dvd_left hd)
    have := Nat.odd_iff.mp (op.pow : Odd (p^(m.factorization p)))
    omega
  have only (p : ℕ) (hp : p ∈ m.primeFactors) : p=q := by
    by_contra ne
    have sub : ({p,q}:Finset ℕ) ⊆ m.primeFactors := by simp [Finset.insert_subset_iff,hp,hq]
    have div := Finset.prod_dvd_prod_of_subset _ _ (fun t => t^(m.factorization t)+1) sub
    rw [Finset.prod_pair ne] at div
    have both := (mul_dvd_mul (even_factor p hp) (even_factor q hq)).trans div
    have := Nat.odd_iff.mp odd_m
    omega
  have single : m.primeFactors={q} := by
    ext p
    constructor
    · exact fun hp => Finset.mem_singleton.mpr (only p hp)
    · intro hp
      exact Finset.mem_singleton.mp hp ▸ hq
  have value := prod_primeFactors_pow_self hm.ne'
  simp only [single,Finset.prod_singleton] at value h
  omega

end RepeatedThree

namespace RepeatedThreePairs

lemma even_seed_factorization {a : ℕ} (ha : a%2=0) : (2^a+1).factorization 3=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
    Nat.prime_three (by decide) (Nat.even_iff.mpr ha) (show 3∣1+2^a by rwa [add_comm])
  norm_num at h

lemma shared_abundance {a e d f m U : ℕ} (hU : 0 < U)
    (h1 : (2^a+1)*(3^e+1)*U = 2*2^a*3^e*m)
    (h2 : (2^d+1)*(3^f+1)*U = 2*2^d*3^f*m) :
    (2^a+1)*(3^e+1)*(2^d*3^f) = (2^d+1)*(3^f+1)*(2^a*3^e) := by
  apply Nat.eq_of_mul_eq_mul_left hU
  calc
    _ = ((2^a+1)*(3^e+1)*U)*(2^d*3^f) := by ring
    _ = ((2^d+1)*(3^f+1)*U)*(2^a*3^e) := by rw [h1,h2]; ring
    _ = _ := by ring

lemma consecutive_balance {x y z : ℕ} (hx : 0<x)
    (h : (x+1)*(y+1)*(2*x*z) = (2*x+1)*(z+1)*(x*y)) :
    (y+2*x+2)*z=(2*x+1)*y := by
  have he : x*(2*(x+1)*(y+1)*z) = x*((2*x+1)*(z+1)*y) := by
    calc
      _ = (x+1)*(y+1)*(2*x*z) := by ring
      _ = (2*x+1)*(z+1)*(x*y) := h
      _ = _ := by ring
  have hcancel := Nat.eq_of_mul_eq_mul_left hx he
  nlinarith only [hcancel]

theorem ordered_pair
    {a e d f A B : ℕ}
    (ha : a=A+e%2) (he : e=B+(2^a+1).factorization 3)
    (hd : d=A+f%2) (hf : f=B+(2^d+1).factorization 3)
    (hlt : a<d)
    (E : (2^a+1)*(3^e+1)*(2^d*3^f) = (2^d+1)*(3^f+1)*(2^a*3^e)) :
    a=1 ∧ e=2 ∧ d=2 ∧ f=1 := by
  have had : d=a+1 := by omega
  have hfo : f%2=1 := by omega
  let x := 2^a
  let y := 3^e
  let z := 3^f
  have hnorm : (y+2*x+2)*z=(2*x+1)*y := by
    apply consecutive_balance (Nat.two_pow_pos a)
    simpa only [had,pow_succ,Nat.mul_comm (2^a) 2] using E
  have hfe : f<e := by
    by_contra! hle
    have hyz : y≤z := Nat.pow_le_pow_right (by decide) hle
    have hz : 0<z := by dsimp [z]; positivity
    have hmono := Nat.mul_le_mul_left (2*x) hyz
    have hlin : y*z+(2*x)*z+2*z = (2*x)*y+y := by nlinarith only [hnorm]
    omega
  have hao : a%2=1 := by
    by_contra h
    have ha0 : a%2=0 := by omega
    have hv := even_seed_factorization ha0
    omega
  have hdz := even_seed_factorization (a:=d) (by omega)
  have hfB : f=B := by omega
  let c := (2^a+1).factorization 3
  let t := 3^c
  have hc : 0<c := by change 0<(2^a+1).factorization 3; omega
  have hdiv : t ∣ x+1 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by dsimp [x]; positivity)).mpr (le_refl c)
  have hY : y = t*z := by
    change 3^e=3^c*3^f
    rw [←pow_add]
    congr 1
    change e=(2^a+1).factorization 3+f
    omega
  have hZ : 0 < z := by dsimp [z]; positivity
  have heq : t*z+2*x+2=(2*x+1)*t := by
    apply Nat.eq_of_mul_eq_mul_left hZ
    rw [hY] at hnorm
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hnorm
  have ht : t-1+1=t := by have hp : 0<t := pow_pos (by decide) c; omega
  have hfinal : t*(z+1)=2*(x+1)*(t-1) := by
    have htm := congrArg (fun u : ℕ => 2*(x+1)*u) ht
    change 2*(x+1)*(t-1+1)=2*(x+1)*t at htm
    nlinarith only [heq,htm]
  have hBO : Odd B := Nat.odd_iff.mpr (by omega)
  have hfin := RepeatedThreeCollision.pow_collision (a:=a) (B:=B) (c:=c) hc hBO hdiv
      (show 3^c*(3^B+1)=2*(2^a+1)*(3^c-1) by simpa only [t,z,x,hfB] using hfinal)
  change (2^a+1).factorization 3=1 ∧ a=1 ∧ B=1 at hfin
  omega

end RepeatedThreePairs

namespace RepeatedThreePairs

/-- Possible collisions for a fixed cofactor, with the two exceptional pairs in order. -/
theorem cofactor_pairs {a e d f m : ℕ}
    (ha : 0 < a) (he : 0 < e) (hd : 0 < d) (hf : 0 < f) (hm : 0 < m) (hc : m.Coprime 6)
    (hn : Erdos1052.IsUnitaryPerfect (2^a*3^e*m))
    (ht : Erdos1052.IsUnitaryPerfect (2^d*3^f*m)) :
    (a=d ∧ e=f) ∨ (m=5 ∧ a=1 ∧ e=2 ∧ d=2 ∧ f=1) ∨
      (m=5 ∧ d=1 ∧ f=2 ∧ a=2 ∧ e=1) := by
  let U := ∏ p ∈ m.primeFactors, (p^(m.factorization p)+1)
  have hU : 0 < U := Finset.prod_pos fun p _ => Nat.succ_pos _
  have E1 := RepeatedThree.pair_balance ha he hm hc hn
  have E2 := RepeatedThree.pair_balance hd hf hm hc ht
  obtain ⟨va,ve⟩ := RepeatedThree.pair_valuations ha he hm hc hU E1
  obtain ⟨vd,vf⟩ := RepeatedThree.pair_valuations hd hf hm hc hU E2
  have recover (hy : Erdos1052.IsUnitaryPerfect (2^1*3^2*m)) : m=5 := by
    have Eq := RepeatedThree.pair_balance (by decide : 0<1) (by decide : 0<2) hm hc hy
    apply RepeatedThree.cofactor_eq_five hm hc
    norm_num at Eq
    omega
  have cross := shared_abundance hU E1 E2
  rcases lt_trichotomy a d with had|had|had
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := ordered_pair va ve vd vf had cross
    exact Or.inr (Or.inl ⟨recover hn,rfl,rfl,rfl,rfl⟩)
  · exact Or.inl ⟨had,by rw [had] at ve; omega⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := ordered_pair vd vf va ve had cross.symm
    exact Or.inr (Or.inr ⟨recover ht,rfl,rfl,rfl,rfl⟩)

theorem repeated_three_injective {a e d f m : ℕ}
    (ha : 0 < a) (he : 2≤e) (hd : 0 < d) (hf : 2≤f) (hm : 0 < m) (hc : m.Coprime 6)
    (hn : Erdos1052.IsUnitaryPerfect (2^a*3^e*m))
    (ht : Erdos1052.IsUnitaryPerfect (2^d*3^f*m)) : a=d ∧ e=f := by
  have h := cofactor_pairs ha (by omega) hd (by omega) hm hc hn ht
  omega

end RepeatedThreePairs

namespace RepeatedThree

lemma prime_free_remainder {p n t m : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : n=p^(n.factorization p)*t*m) : ¬p∣m := by
  rintro ⟨k,hk⟩
  apply Nat.pow_succ_factorization_not_dvd hn hp
  refine ⟨t*k,?_⟩
  calc n = p^(n.factorization p)*t*(p*k) := h.trans (by rw [hk])
       _ = p^(n.factorization p+1)*(t*k) := by rw [pow_succ]; ring

theorem strip_six {n : ℕ} (hn : 0 < n) (h6 : 6∣n) :
    let a := n.factorization 2
    let e := n.factorization 3
    let m := n/(2^a*3^e)
    0 < a ∧ 0 < e ∧ 0 < m ∧ m.Coprime 6 ∧ n=2^a*3^e*m := by
  let a := n.factorization 2
  let e := n.factorization 3
  let m := n/(2^a*3^e)
  change 0 < a ∧ 0 < e ∧ 0 < m ∧ m.Coprime 6 ∧ n=2^a*3^e*m
  have h2 := Nat.prime_two.factorization_pos_of_dvd hn.ne' ((by decide : 2∣6).trans h6)
  have h3 := Nat.prime_three.factorization_pos_of_dvd hn.ne' ((by decide : 3∣6).trans h6)
  have c : (2^a).Coprime (3^e) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have d := c.mul_dvd_of_dvd_of_dvd
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl a))
    ((Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl e))
  have eq : n=2^a*3^e*m := (Nat.mul_div_cancel' d).symm
  have hm : m≠0 := fun hz => hn.ne' (by simpa [hz] using eq)
  have c2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (prime_free_remainder Nat.prime_two hn.ne' eq)).symm
  have c3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (prime_free_remainder Nat.prime_three hn.ne' (show n=3^e*2^a*m by rwa [Nat.mul_comm (3^e) (2^a)]))).symm
  exact ⟨h2,h3,Nat.pos_of_ne_zero hm,c2.mul_right c3,eq⟩

theorem six_of_nine {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h9 : 9∣n) :
    6∣n ∧ 2 ≤ n.factorization 3 := by
  have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  exact ⟨(by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 ((by decide : 3∣9).trans h9),
    (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mp h9⟩

end RepeatedThree

namespace RepeatedThreePairs

/-- The candidates use valuations of the fixed cofactor and its two possible
exponents; evaluating the factorization of 2^a+1 is unnecessary. -/
theorem cofactor_exponents {a e m : ℕ} (ha : 0 < a) (he : 0 < e) (hm : 0 < m)
    (hc : m.Coprime 6) (hn : Erdos1052.IsUnitaryPerfect (2^a*3^e*m)) :
    let U := ∏ p ∈ m.primeFactors, (p^(m.factorization p)+1)
    (a=U.factorization 2 ∨ a=U.factorization 2+1) ∧
      e=U.factorization 3+(if a%2=0 then 0 else 1+a.factorization 3) := by
  obtain ⟨ha',he'⟩ := RepeatedThree.exponents_over_cofactor ha he hm hc hn
  refine ⟨by omega, ?_⟩
  rw [he']
  congr 1
  by_cases hpar : a%2=0
  · simpa only [if_pos hpar] using even_seed_factorization hpar
  · rw [if_neg hpar,Nat.factorization_def _ Nat.prime_three,Nat.factorization_def _ Nat.prime_three]
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have how := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3)
      (by decide) (by decide) (Nat.odd_iff.mpr (show a%2=1 by omega))
    simpa only [one_pow,show padicValNat 3 (2+1)=1 from padicValNat.self (by decide : 1<3)] using how

/-- Remove the full powers of two and three. -/
def cofactorSix (n : ℕ) : ℕ := n / (2^(n.factorization 2)*3^(n.factorization 3))

theorem values_of_pairs {a e d f m : ℕ}
    (ha : 0 < a) (he : 0 < e) (hd : 0 < d) (hf : 0 < f) (hm : 0 < m) (hc : m.Coprime 6)
    (hn : Erdos1052.IsUnitaryPerfect (2^a*3^e*m))
    (ht : Erdos1052.IsUnitaryPerfect (2^d*3^f*m)) :
    2^a*3^e*m=2^d*3^f*m ∨
    (2^a*3^e*m=60 ∧ 2^d*3^f*m=90) ∨ (2^a*3^e*m=90 ∧ 2^d*3^f*m=60) := by
  rcases cofactor_pairs ha he hd hf hm hc hn ht with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact Or.inl rfl
  · decide
  · decide

/-- For multiples of six the only collision is the pair 60, 90. -/
theorem canonical_collision {n t : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ht : Erdos1052.IsUnitaryPerfect t)
    (hn6 : 6∣n) (ht6 : 6∣t) (hsame : cofactorSix n=cofactorSix t) :
    n=t ∨ (n=60 ∧ t=90) ∨ (n=90 ∧ t=60) := by
  let m := cofactorSix n
  obtain ⟨ha,he,hm,hc,Hn⟩ := RepeatedThree.strip_six hn.2 hn6
  obtain ⟨hd,hf,_,_,Ht'⟩ := RepeatedThree.strip_six ht.2 ht6
  change n=2^(n.factorization 2)*3^(n.factorization 3)*m at Hn
  change t=2^(t.factorization 2)*3^(t.factorization 3)*cofactorSix t at Ht'
  have Ht : t=2^(t.factorization 2)*3^(t.factorization 3)*m := Ht'.trans (by rw [←hsame])
  have hnp : Erdos1052.IsUnitaryPerfect (2^(n.factorization 2)*3^(n.factorization 3)*m) := Hn ▸ hn
  have htp : Erdos1052.IsUnitaryPerfect (2^(t.factorization 2)*3^(t.factorization 3)*m) := Ht ▸ ht
  have H := values_of_pairs (m:=m) ha he hd hf hm hc hnp htp
  rcases H with heq|⟨h60,h90⟩|⟨h90,h60⟩
  · exact Or.inl (Hn.trans (heq.trans Ht.symm))
  · exact Or.inr (Or.inl ⟨Hn.trans h60,Ht.trans h90⟩)
  · exact Or.inr (Or.inr ⟨Hn.trans h90,Ht.trans h60⟩)

/-- The cofactor coprime to six determines a unitary perfect multiple of nine. -/
theorem cofactor_injective_on_multiples_of_nine {n t : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ht : Erdos1052.IsUnitaryPerfect t)
    (hn9 : 9∣n) (ht9 : 9∣t) (hsame : cofactorSix n=cofactorSix t) : n=t := by
  have H := canonical_collision hn ht (RepeatedThree.six_of_nine hn hn9).1
    (RepeatedThree.six_of_nine ht ht9).1 hsame
  omega

theorem exceptional_pair : Erdos1052.IsUnitaryPerfect 60 ∧ Erdos1052.IsUnitaryPerfect 90 ∧
    cofactorSix 60=5 ∧ cofactorSix 90=5 := by
  refine ⟨Erdos1052.isUnitaryPerfect_60,Erdos1052.isUnitaryPerfect_90,?_⟩
  decide +kernel

end RepeatedThreePairs
#print axioms RepeatedThreePairs.cofactor_exponents
#print axioms RepeatedThreePairs.exceptional_pair
#print axioms RepeatedThreePairs.canonical_collision
#print axioms RepeatedThreePairs.cofactor_injective_on_multiples_of_nine


#print axioms RepeatedThreePairs.cofactor_pairs
#print axioms RepeatedThreePairs.repeated_three_injective
